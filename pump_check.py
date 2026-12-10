"""
Слежение за резкими движениями монет на Bitunix.
Запускается по расписанию; один запуск работает ~4,5 минуты и опрашивает
биржу каждые 15 секунд. История и журнал сигналов хранятся в state.json.

Сигналы:
  РОСТ / ПАДЕНИЕ     цена резко изменилась за 5, 15 или 60 минут;
  РАННИЙ СИГНАЛ      всплеск оборота вместе с началом роста (окно 3 минуты);
  РАЗГОН             устойчивый рост за 30 минут на повышенном обороте;
  ПРОБОЙ ПОЛКИ       цена стояла в узком диапазоне и вышла выше него;
  НЕОБЫЧНОЕ ДВИЖЕНИЕ движение намного больше обычного именно для этой монеты.
Кроме того: итоги качества сигналов раз в сутки и список «горячих монет».
"""
import bisect
import csv
import io
import json
import math
import os
import time
from statistics import median

import requests

# ---------- Что присылать, а что только записывать ----------
# Виды сигналов из этого списка приходят в Telegram. Остальные работают "тихо":
# их результаты записываются и попадают в итоги суток, но сообщений нет.
SEND_KINDS = {"СТАРТ", "РАННИЙ", "ПРОБОЙ"}
# Другие виды: "РОСТ", "ПАДЕНИЕ", "РАЗГОН", "НЕОБЫЧНОЕ"
MAX_MSG_PER_HOUR = 15          # потолок сообщений в час (сверх этого - только запись)

# ---------- Быстрый сигнал СТАРТ (ловит начало движения) ----------
START_ENABLED = True
# (окно в минутах, минимальное движение %, во сколько раз оборот выше обычного)
START_WINDOWS = [(1, 1.0, 8.0), (5, 2.0, 5.0)]
START_Z = 6.0                  # движение сильнее обычного для монеты не меньше, чем в N раз
START_MIN_TURNOVER_USD = 200_000
START_DELTA_FLOOR_USD = 4_000  # нужный прирост оборота: доля суточного, но между границами
START_DELTA_SHARE = 0.012
START_DELTA_CAP_USD = 25_000
START_COOLDOWN_MIN = 45
VOL_ALPHA = 0.003              # скорость обновления "обычной" волатильности монеты
VOL_WARMUP_POLLS = 120         # опросов для начала работы (~30 минут)

# ---------- Основные сигналы ----------
WINDOWS = {5: 5.0, 15: 8.0, 60: 15.0}  # окно в минутах -> порог изменения, %
MIN_TURNOVER_USD = 500_000     # минимальный суточный оборот
ALERT_DOWN = True              # присылать ли и резкие падения
COOLDOWN_MIN = 60              # не повторять по монете чаще...
STEP_PCT = 10.0                # ...если цена не ушла дальше на столько процентов

# ---------- Ранний сигнал по обороту ----------
EARLY_ENABLED = True
EARLY_WINDOW_MIN = 3           # за какой срок сравниваем (минуты)
EARLY_VOL_RATIO = 5.0          # во сколько раз оборот выше обычного
EARLY_MIN_PCT = 1.5            # рост цены не меньше, %
EARLY_MIN_DELTA_USD = 50_000   # верхняя граница нужного прироста оборота, $
EARLY_MIN_DELTA_FLOOR_USD = 8_000   # нижняя граница (для мелких монет), $
EARLY_DELTA_SHARE = 0.04       # нужный прирост = эта доля суточного оборота
EARLY_MIN_TURNOVER_USD = 200_000
EARLY_COOLDOWN_MIN = 60

# ---------- Разгон (устойчивый рост на нарастающем обороте) ----------
SURGE_ENABLED = True
SURGE_WINDOW_MIN = 30
SURGE_MIN_PCT = 4.0            # рост за окно не меньше, %
SURGE_VOL_RATIO = 3.0          # оборот выше обычного не меньше, чем в N раз
SURGE_NEAR_HIGH_PCT = 1.0      # цена не дальше от максимума окна, чем на столько, %
SURGE_MIN_DELTA_USD = 200_000  # верхняя граница нужного прироста оборота, $
SURGE_MIN_DELTA_FLOOR_USD = 20_000
SURGE_DELTA_SHARE = 0.08
SURGE_MIN_TURNOVER_USD = 200_000
SURGE_COOLDOWN_MIN = 120
SURGE_STEP_PCT = 8.0

# ---------- Необычное движение именно для этой монеты ----------
ANOMALY_ENABLED = True
ANOMALY_MIN_PCT = 3.0          # движение за 15 минут не меньше, %
ANOMALY_MULT = 10.0            # и больше обычного для монеты не меньше, чем в N раз
ANOMALY_MIN_TURNOVER_USD = 200_000
ANOMALY_COOLDOWN_MIN = 90

# ---------- Пробой полки ----------
SHELF_ENABLED = True
SHELF_HOURS = 4
SHELF_MIN_HISTORY_H = 3
SHELF_MAX_RANGE_PCT = 3.0
SHELF_BREAK_PCT = 2.0
SHELF_VOL_RATIO = 3.0          # 0 - не проверять оборот
SHELF_MIN_TURNOVER_USD = 200_000
SHELF_COOLDOWN_MIN = 240

# ---------- Данные биржи Gate: открытый интерес, ставка, цена ----------
GATE_ENABLED = True
GATE_URL = "https://api.gateio.ws/api/v4/futures/usdt/tickers"

# ---------- Защита от дублей: одно событие - одно сообщение ----------
QUIET_MIN = 20                 # после любого сигнала по монете другие виды молчат столько минут...
QUIET_STEP_PCT = 8.0           # ...если цена не ушла дальше в ту же сторону на столько процентов

# ---------- Рекомендация "лонг или шорт и на сколько" (по собственной статистике бота) ----------
REC_ENABLED = True
REC_MIN_N = 30                 # сколько завершённых сигналов этого вида нужно для рекомендации
REC_MIN_T = 2.5                # насколько уверенным должно быть преимущество (t-статистика)
REC_COST_PCT = 0.4             # предполагаемые издержки сделки (комиссии + проскальзывание), %

# ---------- Журнал сигналов и сводка ----------
JOURNAL_ENABLED = True
DIGEST_HOUR_UTC = 18           # когда присылать итоги (18:00 по Гринвичу = 21:00 по Москве)

# ---------- «Горячие монеты» ----------
HOT_ENABLED = False
HOT_EVERY_MIN = 30
HOT_TOP = 7
HOT_MIN_PCT = 1.5
HOT_MIN_RATIO = 2.5
HOT_MIN_TURNOVER_USD = 200_000
HOT_MIN_COUNT = 2              # присылать, только если нашлось не меньше стольких монет

# ---------- Частота опроса и хранение истории ----------
POLL_SEC = 15
RUN_SEC = 265
FINE_MIN = 6                   # последние минуты хранятся подробно
KEEP_MIN = 75                  # до этого срока - реже (~раз в 4,5 мин)
KEEP_MAX_MIN = SHELF_HOURS * 60 + 20  # самое старое - ещё реже (~раз в 15 мин)
# --------------------------------------

URL = "https://fapi.bitunix.com/api/v1/futures/market/tickers"
STATE_FILE = "state.json"
LABELS = {
    "РОСТ": "РОСТ", "ПАДЕНИЕ": "ПАДЕНИЕ", "РАННИЙ": "РАННИЙ СИГНАЛ",
    "РАЗГОН": "РАЗГОН", "ПРОБОЙ": "ПРОБОЙ ПОЛКИ", "НЕОБЫЧНОЕ": "НЕОБЫЧНОЕ ДВИЖЕНИЕ",
    "СТАРТ": "СТАРТ",
}


# ======================= связь и хранилище =======================

def send(text):
    token, chat = os.environ["TG_TOKEN"], os.environ["TG_CHAT"]
    try:
        requests.post(
            f"https://api.telegram.org/bot{token}/sendMessage",
            json={"chat_id": chat, "text": text, "disable_web_page_preview": True},
            timeout=15,
        )
    except Exception as e:
        print("Ошибка отправки:", e)


def send_document(name, data, caption=""):
    token, chat = os.environ["TG_TOKEN"], os.environ["TG_CHAT"]
    try:
        r = requests.post(f"https://api.telegram.org/bot{token}/sendDocument",
                          data={"chat_id": chat, "caption": caption},
                          files={"document": (name, data)}, timeout=40)
        return r.ok
    except Exception as e:
        print("Ошибка отправки файла:", e)
        return False


def fetch():
    r = requests.get(URL, timeout=20)
    r.raise_for_status()
    return r.json()["data"]


def fetch_gate():
    """{символ: (открытый интерес в контрактах, ставка финансирования в долях, последняя цена)}"""
    if not GATE_ENABLED:
        return {}
    try:
        r = requests.get(GATE_URL, timeout=10)
        r.raise_for_status()
        out = {}
        for x in r.json():
            sym = str(x.get("contract", "")).replace("_", "")
            try:
                last = float(x["last"]) if x.get("last") else None
                out[sym] = (float(x["total_size"]), float(x.get("funding_rate") or 0), last)
            except (KeyError, TypeError, ValueError):
                continue
        return out
    except Exception as e:
        print("Gate недоступен:", e)
        return {}


STAT_DEFAULTS = {"n": 0, "w30": 0, "s30": 0.0, "mx": 0.0, "mn": 0.0, "pre": 0.0, "pn": 0}


def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            state = json.load(f)
    except Exception:
        state = {}
    state.setdefault("hist", {})
    state.setdefault("last", {})
    state.setdefault("journal", [])
    state.setdefault("stats", {"day": {}, "all": {}})
    state.setdefault("digest_day", "")
    state.setdefault("hot_ts", 0)
    state.setdefault("vol", {})
    state.setdefault("done", [])
    state.setdefault("rec", {})
    state.setdefault("sent_ts", [])
    for scope in state["stats"].values():
        for b in scope.values():
            for k, d in STAT_DEFAULTS.items():
                b.setdefault(k, d)
    return state


def save_state(state):
    state["hist"] = {k: v for k, v in state["hist"].items() if v}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, separators=(",", ":"))


# ======================= история цен =======================

def thin(entries, gap_sec):
    out, last = [], None
    for h in entries:
        if last is None or h[0] - last >= gap_sec:
            out.append(h)
            last = h[0]
    return out


def prune(hist, now):
    fine = [h for h in hist if h[0] >= now - FINE_MIN * 60]
    mid = [h for h in hist if now - KEEP_MIN * 60 <= h[0] < now - FINE_MIN * 60]
    old = [h for h in hist if now - KEEP_MAX_MIN * 60 <= h[0] < now - KEEP_MIN * 60]
    return thin(old, 14 * 60) + thin(mid, 270) + fine


def reference(hist, now, minutes):
    """Последняя запись не позже `minutes` минут назад, но не старше двух окон."""
    target = now - minutes * 60
    found = None
    for item in hist:
        if item[0] <= target:
            found = item
        else:
            break
    if found and now - found[0] > minutes * 60 * 2:
        return None
    return found


def typical_move(hist, now):
    """Обычное изменение цены этой монеты за 15 минут, % (медиана за последние часы)."""
    pts = [h for h in hist if h[0] <= now - 15 * 60]
    if len(pts) < 8:
        return None
    times = [h[0] for h in hist]
    vals = []
    for h in pts:
        j = bisect.bisect_right(times, h[0] - 900) - 1
        if j < 0:
            continue
        base = hist[j]
        if base[1] > 0 and h[0] - base[0] <= 1800:
            vals.append(abs(h[1] / base[1] - 1) * 100)
    if len(vals) < 6:
        return None
    return max(median(vals), 0.2)


def cooled_down(state, key, now, price, direction, cooldown_min, step_pct):
    prev = state["last"].get(key)
    if not prev:
        return True
    age_min = (now - prev[0]) / 60
    moved = (price / prev[1] - 1) * 100 * prev[2]
    return age_min >= cooldown_min or (prev[2] == direction and moved >= step_pct)


# ======================= дополнительные строки сообщений =======================

def extra_lines(hist, now, price, ctx, minutes, ref=None):
    oi, funding, glast = ctx
    lines = []
    ref = ref or reference(hist, now, minutes)
    if ref:
        age = (now - ref[0]) / 60
        if oi and len(ref) > 3 and ref[3]:
            lines.append(f"Открытый интерес (Gate) за {age:.0f} мин: {(oi / ref[3] - 1) * 100:+.1f}%")
        if glast and len(ref) > 4 and ref[4]:
            lines.append(f"Цена на Gate за {age:.0f} мин: {(glast / ref[4] - 1) * 100:+.1f}%")
    if funding is not None:
        lines.append(f"Ставка финансирования (Gate): {funding * 100:+.3f}%")
    ref15 = reference(hist, now, 15)
    if ref15 and ref15[1] > 0:
        ch = (price / ref15[1] - 1) * 100
        typ = typical_move(hist, now)
        if typ is not None and abs(ch) >= 1:
            lines.append(f"Движение в {abs(ch) / typ:.0f} раз больше обычного для монеты (обычно ±{typ:.1f}% за 15 мин)")
    return lines


# ======================= журнал сигналов =======================

CHECKPOINTS = (1, 2, 5, 10, 15, 30, 60)   # через сколько минут после сигнала фиксируем цену
DONE_LIMIT = 6000                          # сколько завершённых сигналов хранить для выгрузки


def log_signal(state, sym, kind, direction, now, price, pre=None, turnover=None, sent=False):
    if JOURNAL_ENABLED:
        state["journal"].append({"s": sym, "k": kind, "d": direction, "t": int(now), "p": price, "pre": pre,
                                 "to": turnover, "sent": 1 if sent else 0, "path": {},
                                 "mx": 0.0, "mn": 0.0, "r15": None, "r30": None, "r60": None})


def pre_move(state, sym, now, price, direction):
    """Сколько цена уже прошла в сторону сигнала за последние 5 минут (мера опоздания)."""
    ref = reference(state["hist"].get(sym) or [], now, 5)
    if ref and ref[1] > 0:
        return round((price / ref[1] - 1) * 100 * direction, 2)
    return None


def _add_stats(bucket, rec):
    b = bucket.setdefault(rec["k"], {})
    for k, d in STAT_DEFAULTS.items():
        b.setdefault(k, d)
    b["n"] += 1
    if rec.get("pre") is not None:
        b["pre"] += rec["pre"]
        b["pn"] += 1
    b["mx"] += rec["mx"]
    b["mn"] += rec["mn"]
    if rec.get("r30") is not None:
        b["s30"] += rec["r30"]
        b["w30"] += 1 if rec["r30"] > 0 else 0


def _add_rec(state, rec):
    """Накопление: для вида сигнала и направления - число, сумма, сумма квадратов, плюсы по каждому сроку."""
    b = state["rec"].setdefault(f"{rec['k']}|{rec['d']}", {})
    for m in CHECKPOINTS:
        v = (rec.get("path") or {}).get(str(m))
        if v is None:
            continue
        c = b.setdefault(str(m), [0, 0.0, 0.0, 0])
        c[0] += 1
        c[1] += v
        c[2] += v * v
        c[3] += 1 if v > 0 else 0


def rec_line(state, kind, direction):
    """Строка с рекомендацией. Только по накопленной статистике, не прогноз."""
    if not REC_ENABLED:
        return []
    b = state["rec"].get(f"{kind}|{direction}") or {}
    best, n_max = None, 0
    for m in CHECKPOINTS:
        c = b.get(str(m))
        if not c:
            continue
        n, s, ss, w = c
        n_max = max(n_max, n)
        if n < REC_MIN_N:
            continue
        mean = s / n
        var = max(ss / n - mean * mean, 1e-9) * n / (n - 1)
        t = mean / math.sqrt(var / n)
        for follow in (1, -1):          # 1 - торговать по сигналу, -1 - против сигнала
            edge = follow * mean - REC_COST_PCT
            if edge > 0 and follow * t >= REC_MIN_T and (best is None or edge > best[0]):
                best = (edge, follow, m, n, w / n if follow == 1 else 1 - w / n)
    if best:
        edge, follow, m, n, wins = best
        side = "ЛОНГ" if direction * follow > 0 else "ШОРТ"
        return [f"💡 По статистике бота ({n} сигналов этого вида): {side} на {m} мин; в среднем {edge:+.1f}% "
                f"после издержек ~{REC_COST_PCT}%, в плюс в {wins * 100:.0f}% случаев. Это не прогноз и не гарантия."]
    if n_max >= REC_MIN_N:
        return ["💡 По статистике бота у этого вида сигналов преимущества нет: лучше пропустить."]
    return [f"💡 Рекомендации пока нет: мало статистики ({n_max} из {REC_MIN_N} сигналов этого вида)."]


def update_journal(state, prices, now):
    keep = []
    for rec in state["journal"]:
        age = (now - rec["t"]) / 60
        p = prices.get(rec["s"])
        if p:
            mv = (p / rec["p"] - 1) * 100 * rec["d"]
            rec["mx"] = max(rec["mx"], mv)
            rec["mn"] = min(rec["mn"], mv)
            path = rec.setdefault("path", {})
            for m in CHECKPOINTS:
                if age >= m and str(m) not in path:
                    path[str(m)] = round(mv, 2)
            for m in (15, 30, 60):
                if age >= m and rec.get("r%d" % m) is None:
                    rec["r%d" % m] = round(mv, 2)
        if rec.get("r60") is not None or age > 180:
            for scope in ("day", "all"):
                _add_stats(state["stats"].setdefault(scope, {}), rec)
            _add_rec(state, rec)
            path = rec.get("path", {})
            state["done"].append([rec["t"], rec["s"], rec["k"], rec["d"], rec["p"], rec.get("pre"),
                                  rec.get("to"), rec.get("sent", 0), round(rec["mx"], 2), round(rec["mn"], 2)]
                                 + [path.get(str(m)) for m in CHECKPOINTS])
        else:
            keep.append(rec)
    state["journal"] = keep
    if len(state["done"]) > DONE_LIMIT:
        state["done"] = state["done"][-DONE_LIMIT:]


def export_csv(state):
    """Присылает файл со всеми завершёнными сигналами (для разбора вместе с Claude)."""
    rows = state["done"]
    if not rows:
        return
    buf = io.StringIO()
    w = csv.writer(buf, delimiter=";")
    w.writerow(["время_UTC", "монета", "вид", "направление", "цена", "уже_прошло_за_5мин_%", "оборот_сутки_$",
                "прислано", "лучший_ход_%", "худший_откат_%"] + [f"через_{m}мин_%" for m in CHECKPOINTS])
    for r in rows:
        w.writerow([time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(r[0])), r[1], r[2],
                    "вверх" if r[3] > 0 else "вниз"] + ["" if x is None else x for x in r[4:]])
    if send_document("signals.csv", buf.getvalue().encode("utf-8-sig"),
                     f"Сигналы за сутки: {len(rows)} шт. Проценты - в сторону сигнала."):
        state["done"] = []


def stats_text(bucket):
    lines = []
    for kind in LABELS:
        b = bucket.get(kind)
        if not b or not b["n"]:
            continue
        n = b["n"]
        w = f"{b['w30'] / n * 100:.0f}%"
        quiet = "" if kind in SEND_KINDS else " (тихо, без сообщений)"
        late = f"; к сигналу цена уже прошла {b['pre'] / b['pn']:+.1f}% за 5 мин" if b.get("pn") else ""
        lines.append(f"{LABELS[kind]}{quiet}: {n} сигн.; через 30 мин цена в сторону сигнала в {w} случаев "
                     f"(в среднем {b['s30'] / n:+.1f}%); за час лучший ход {b['mx'] / n:+.1f}%, худший откат {b['mn'] / n:+.1f}%{late}")
    return lines


def maybe_digest(state, now):
    if not JOURNAL_ENABLED:
        return
    g = time.gmtime(now)
    today = time.strftime("%Y-%m-%d", g)
    if not state["digest_day"]:
        # первый запуск: если время сводки сегодня уже прошло, ждём завтрашнего
        state["digest_day"] = today if g.tm_hour >= DIGEST_HOUR_UTC else "ждём"
        return
    if g.tm_hour < DIGEST_HOUR_UTC or state["digest_day"] == today:
        return
    state["digest_day"] = today
    day = stats_text(state["stats"].get("day", {}))
    text = ["📊 ИТОГИ СУТОК: как сработали сигналы"]
    text += day if day else ["Сигналов с оценкой за сутки не было."]
    allt = stats_text(state["stats"].get("all", {}))
    if allt:
        text += ["", "За всё время наблюдений:"] + allt
    text.append("")
    text.append("Точка отсчёта - цена в момент сигнала. Комиссии и проскальзывание не учтены.")
    send("\n".join(text))
    state["stats"]["day"] = {}
    export_csv(state)


# ======================= сигналы =======================

def announce(state, key, sym, kind, direction, now, price, lines, cooldown_min, step_pct):
    """Отправляет сообщение (или только записывает сигнал в журнал). Возвращает True всегда."""
    if not cooled_down(state, key, now, price, direction, cooldown_min, step_pct):
        return True
    pre = pre_move(state, sym, now, price, direction)
    h = state["hist"].get(sym) or []
    turnover = h[-1][2] if h and len(h[-1]) > 2 else None
    state["last"][key] = [int(now), price, direction]
    recent = [t for t in state["sent_ts"] if t > now - 3600]
    state["sent_ts"] = recent
    quiet_now = not cooled_down(state, "Q:" + sym, now, price, direction, QUIET_MIN, QUIET_STEP_PCT)
    if kind not in SEND_KINDS or quiet_now or len(recent) >= MAX_MSG_PER_HOUR:
        log_signal(state, sym, kind, direction, now, price, pre, turnover, sent=False)
        return True
    state["last"]["Q:" + sym] = [int(now), price, direction]
    state["sent_ts"].append(int(now))
    send("\n".join(lines + rec_line(state, kind, direction)))
    log_signal(state, sym, kind, direction, now, price, pre, turnover, sent=True)
    return True


def start_check(state, sym, now, price, turnover, hist, ctx):
    """Начало движения: резкий сдвиг цены, необычный именно для этой монеты, на всплеске оборота."""
    if not START_ENABLED or turnover < START_MIN_TURNOVER_USD:
        return False
    v = state["vol"].get(sym)
    if not v or v[1] < VOL_WARMUP_POLLS:
        return False
    for minutes, min_pct, min_ratio in START_WINDOWS:
        ref = reference(hist, now, minutes)
        if not ref or len(ref) < 3 or ref[1] <= 0:
            continue
        dt = now - ref[0]
        if dt > minutes * 60 * 1.6:
            continue
        change = (price / ref[1] - 1) * 100
        if abs(change) < min_pct or (change < 0 and not ALERT_DOWN):
            continue
        typical = v[0] * math.sqrt(4 * minutes) * 100 + 0.05
        z = abs(change) / typical
        if z < START_Z:
            continue
        delta = turnover - ref[2]
        expected = turnover / 86400 * dt
        need = min(START_DELTA_CAP_USD, max(START_DELTA_FLOOR_USD, START_DELTA_SHARE * turnover))
        if expected <= 0 or delta < need:
            continue
        ratio = (delta + expected) / expected
        if ratio < min_ratio:
            continue

        direction = 1 if change > 0 else -1
        span = f"{dt:.0f} сек" if minutes == 1 else f"{dt / 60:.0f} мин"
        lines = [
            ("🟢 СТАРТ РОСТА  " if direction > 0 else "🔴 СТАРТ ПАДЕНИЯ  ") + sym,
            f"Цена: {price} (была {ref[1]} {span} назад)",
            f"За {span}: {change:+.1f}%, в {z:.0f} раз сильнее обычного для монеты",
            f"Оборот за это время примерно в {ratio:.0f} раз выше обычного",
            f"Оборот за сутки: {turnover/1e6:.1f} млн $",
        ]
        lines += extra_lines(hist, now, price, ctx, minutes, ref)
        return announce(state, "T:" + sym, sym, "СТАРТ", direction, now, price, lines, START_COOLDOWN_MIN, STEP_PCT)
    return False


def normal_check(state, sym, now, price, turnover, hist, ctx):
    if turnover < MIN_TURNOVER_USD:
        return False
    hits = []
    for minutes, limit in WINDOWS.items():
        ref = reference(hist, now, minutes)
        if not ref or ref[1] <= 0:
            continue
        change = (price / ref[1] - 1) * 100
        if change >= limit or (ALERT_DOWN and change <= -limit):
            hits.append(((now - ref[0]) / 60, change))
    if not hits:
        return False

    direction = 1 if hits[0][1] > 0 else -1
    if not cooled_down(state, sym, now, price, direction, COOLDOWN_MIN, STEP_PCT):
        return True

    arrow = "🟢 РОСТ" if direction > 0 else "🔴 ПАДЕНИЕ"
    lines = [f"{arrow}  {sym}", f"Цена: {price}"]
    for age, change in hits:
        lines.append(f"За {age:.0f} мин: {change:+.1f}%")
    lines.append(f"Оборот за сутки: {turnover/1e6:.1f} млн $")
    lines += extra_lines(hist, now, price, ctx, 5)
    return announce(state, sym, sym, "РОСТ" if direction > 0 else "ПАДЕНИЕ", direction, now, price,
                    lines, COOLDOWN_MIN, STEP_PCT)


def shelf_check(state, sym, now, price, turnover, hist, ctx):
    if not SHELF_ENABLED or turnover < SHELF_MIN_TURNOVER_USD:
        return False
    window = [h for h in hist if now - SHELF_HOURS * 3600 <= h[0] <= now - EARLY_WINDOW_MIN * 60]
    if len(window) < 8 or now - window[0][0] < SHELF_MIN_HISTORY_H * 3600:
        return False
    hi = max(h[1] for h in window)
    lo = min(h[1] for h in window)
    if lo <= 0 or (hi / lo - 1) * 100 > SHELF_MAX_RANGE_PCT:
        return False
    breakout = (price / hi - 1) * 100
    if breakout < SHELF_BREAK_PCT:
        return False

    ratio = None
    ref = reference(hist, now, EARLY_WINDOW_MIN)
    if ref and len(ref) >= 3:
        expected = turnover / 86400 * (now - ref[0])
        if expected > 0:
            ratio = (turnover - ref[2] + expected) / expected
    if SHELF_VOL_RATIO > 0 and (ratio is None or ratio < SHELF_VOL_RATIO):
        return False

    key = "S:" + sym
    if not cooled_down(state, key, now, price, 1, SHELF_COOLDOWN_MIN, STEP_PCT):
        return True

    hours = (now - window[0][0]) / 3600
    lines = [
        f"🚀 ПРОБОЙ ПОЛКИ  {sym}",
        f"Цена: {price}",
        f"Полка: {lo} – {hi} за {hours:.1f} ч (ширина {(hi/lo-1)*100:.1f}%)",
        f"Выход выше верха: {breakout:+.1f}%",
    ]
    if ratio is not None:
        lines.append(f"Оборот сейчас примерно в {ratio:.0f} раз выше обычного")
    lines.append(f"Оборот за сутки: {turnover/1e6:.1f} млн $")
    lines += extra_lines(hist, now, price, ctx, 5)
    return announce(state, key, sym, "ПРОБОЙ", 1, now, price, lines, SHELF_COOLDOWN_MIN, STEP_PCT)


def surge_check(state, sym, now, price, turnover, hist, ctx):
    """Устойчивый рост за 30 минут на повышенном обороте, цена у максимума."""
    if not SURGE_ENABLED or turnover < SURGE_MIN_TURNOVER_USD:
        return False
    ref = reference(hist, now, SURGE_WINDOW_MIN)
    if not ref or len(ref) < 3 or ref[1] <= 0:
        return False
    change = (price / ref[1] - 1) * 100
    if change < SURGE_MIN_PCT:
        return False
    dt = now - ref[0]
    delta = turnover - ref[2]
    expected = turnover / 86400 * dt
    need = min(SURGE_MIN_DELTA_USD, max(SURGE_MIN_DELTA_FLOOR_USD, SURGE_DELTA_SHARE * turnover))
    if expected <= 0 or delta < need:
        return False
    ratio = (delta + expected) / expected
    if ratio < SURGE_VOL_RATIO:
        return False
    top = max(h[1] for h in hist if h[0] >= ref[0])
    if price < top * (1 - SURGE_NEAR_HIGH_PCT / 100):
        return False

    key = "G:" + sym
    if not cooled_down(state, key, now, price, 1, SURGE_COOLDOWN_MIN, SURGE_STEP_PCT):
        return True

    lines = [
        f"📈 РАЗГОН  {sym}",
        f"Цена: {price}",
        f"За {dt/60:.0f} мин: {change:+.1f}% (цена у максимума)",
        f"Оборот за этот период примерно в {ratio:.0f} раз выше обычного",
        f"Оборот за сутки: {turnover/1e6:.1f} млн $",
    ]
    lines += extra_lines(hist, now, price, ctx, SURGE_WINDOW_MIN, ref)
    return announce(state, key, sym, "РАЗГОН", 1, now, price, lines, SURGE_COOLDOWN_MIN, SURGE_STEP_PCT)


def anomaly_check(state, sym, now, price, turnover, hist, ctx):
    """Движение за 15 минут намного больше обычного для этой монеты."""
    if not ANOMALY_ENABLED or turnover < ANOMALY_MIN_TURNOVER_USD:
        return False
    ref = reference(hist, now, 15)
    if not ref or ref[1] <= 0:
        return False
    change = (price / ref[1] - 1) * 100
    if abs(change) < ANOMALY_MIN_PCT or (change < 0 and not ALERT_DOWN):
        return False
    typ = typical_move(hist, now)
    if typ is None or abs(change) / typ < ANOMALY_MULT:
        return False

    direction = 1 if change > 0 else -1
    key = "A:" + sym
    if not cooled_down(state, key, now, price, direction, ANOMALY_COOLDOWN_MIN, STEP_PCT):
        return True

    lines = [
        f"🟡 НЕОБЫЧНОЕ ДВИЖЕНИЕ  {sym}",
        f"Цена: {price}",
        f"За {(now - ref[0]) / 60:.0f} мин: {change:+.1f}% (обычно ±{typ:.1f}%)",
        f"Оборот за сутки: {turnover/1e6:.1f} млн $",
    ]
    lines += extra_lines(hist, now, price, ctx, 15, ref)
    return announce(state, key, sym, "НЕОБЫЧНОЕ", direction, now, price, lines, ANOMALY_COOLDOWN_MIN, STEP_PCT)


def early_check(state, sym, now, price, turnover, hist, ctx):
    if not EARLY_ENABLED or turnover < EARLY_MIN_TURNOVER_USD:
        return False
    ref = reference(hist, now, EARLY_WINDOW_MIN)
    if not ref or len(ref) < 3 or ref[1] <= 0:
        return False
    dt = now - ref[0]
    delta = turnover - ref[2]
    expected = turnover / 86400 * dt
    need = min(EARLY_MIN_DELTA_USD, max(EARLY_MIN_DELTA_FLOOR_USD, EARLY_DELTA_SHARE * turnover))
    if expected <= 0 or delta < need:
        return False
    ratio = (delta + expected) / expected
    change = (price / ref[1] - 1) * 100
    if ratio < EARLY_VOL_RATIO or change < EARLY_MIN_PCT:
        return False

    key = "E:" + sym
    if not cooled_down(state, key, now, price, 1, EARLY_COOLDOWN_MIN, STEP_PCT):
        return True

    lines = [
        f"⚡ РАННИЙ СИГНАЛ  {sym}",
        f"Цена: {price}",
        f"За {dt/60:.0f} мин: {change:+.1f}%",
        f"Оборот за этот период примерно в {ratio:.0f} раз выше обычного",
        f"Оборот за сутки: {turnover/1e6:.1f} млн $",
    ]
    lines += extra_lines(hist, now, price, ctx, EARLY_WINDOW_MIN, ref)
    return announce(state, key, sym, "РАННИЙ", 1, now, price, lines, EARLY_COOLDOWN_MIN, STEP_PCT)


def update_volatility(state, sym, now, price, hist):
    """Скользящая оценка обычного изменения цены монеты за 15 секунд."""
    if not hist or price <= 0:
        return
    prev = hist[-1]
    gap = now - prev[0]
    if prev[1] <= 0 or not 5 <= gap <= 120:
        return
    r = abs(price / prev[1] - 1) / math.sqrt(gap / POLL_SEC)
    v = state["vol"].get(sym)
    if v is None:
        state["vol"][sym] = [round(r, 8), 1]
        return
    if v[1] >= 20:
        r = min(r, 5 * v[0])          # сам рывок не должен раздувать "обычное"
    alpha = max(VOL_ALPHA, 1.0 / (v[1] + 1))
    state["vol"][sym] = [round(v[0] + alpha * (r - v[0]), 8), v[1] + 1]


def check(state, sym, now, price, turnover, g=None):
    oi, funding, glast = g if g else (None, None, None)
    hist = state["hist"].setdefault(sym, [])
    update_volatility(state, sym, now, price, hist)
    hist.append([int(now), price, int(turnover), oi, glast])
    hist = state["hist"][sym] = prune(hist, now)
    ctx = (oi, funding, glast)
    # все виды проверяются независимо; защита от дублей - в announce()
    for detector in (start_check, early_check, shelf_check, surge_check, anomaly_check, normal_check):
        detector(state, sym, now, price, turnover, hist, ctx)


# ======================= «горячие монеты» =======================

def hot_digest(state, now):
    if not HOT_ENABLED:
        return
    if not state["hot_ts"]:
        state["hot_ts"] = now
        return
    if now - state["hot_ts"] < HOT_EVERY_MIN * 60:
        return
    state["hot_ts"] = now
    rows = []
    for sym, hist in state["hist"].items():
        if not hist or len(hist[-1]) < 3:
            continue
        cur = hist[-1]
        if cur[2] < HOT_MIN_TURNOVER_USD:
            continue
        ref = reference(hist, now, 15)
        if not ref or len(ref) < 3 or ref[1] <= 0:
            continue
        expected = cur[2] / 86400 * (now - ref[0])
        if expected <= 0:
            continue
        ratio = (cur[2] - ref[2] + expected) / expected
        change = (cur[1] / ref[1] - 1) * 100
        if abs(change) >= HOT_MIN_PCT and ratio >= HOT_MIN_RATIO:
            rows.append((abs(change) * min(ratio, 50) ** 0.5, sym, change, ratio))
    if len(rows) < HOT_MIN_COUNT:
        return
    rows.sort(reverse=True)
    lines = ["🔥 ГОРЯЧИЕ МОНЕТЫ (за 15 минут)"]
    for _, sym, change, ratio in rows[:HOT_TOP]:
        lines.append(f"{sym}: {change:+.1f}%, оборот ×{ratio:.0f}")
    send("\n".join(lines))


# ======================= основной цикл =======================

def process(state, data, now, gate=None):
    gate = gate or {}
    prices = {}
    for x in data:
        sym = x.get("symbol", "")
        if not sym.endswith("USDT"):
            continue
        try:
            price = float(x.get("lastPrice") or x.get("last"))
            turnover = float(x.get("quoteVol") or 0)
        except (TypeError, ValueError):
            continue
        prices[sym] = price
        check(state, sym, now, price, turnover, gate.get(sym))
    for step in (update_journal, maybe_digest, hot_digest):
        try:
            if step is update_journal:
                step(state, prices, now)
            else:
                step(state, now)
        except Exception as e:
            print("Ошибка в служебном шаге", step.__name__, ":", repr(e))


def main():
    state = load_state()
    start = time.time()
    polls = ticks = 0
    try:
        while True:
            ticks += 1
            try:
                process(state, fetch(), time.time(), fetch_gate())
                polls += 1
            except Exception as e:
                print("Ошибка опроса:", e)
            next_tick = start + ticks * POLL_SEC
            if next_tick - start > RUN_SEC:
                break
            time.sleep(max(0.0, next_tick - time.time()))
    finally:
        save_state(state)
    print("Опросов за запуск:", polls)


if __name__ == "__main__":
    main()
