"""
Проверка рынка Bitunix. Запускается по расписанию и в течение ~4,5 минут
опрашивает биржу каждые 15 секунд. Историю цен и оборота хранит в state.json.

Три вида сигналов:
  РОСТ / ПАДЕНИЕ  - цена резко изменилась за 15 или 60 минут;
  РАННИЙ СИГНАЛ   - оборот резко вырос (в разы выше обычного) вместе с началом роста цены;
  ПРОБОЙ ПОЛКИ    - несколько часов цена стояла в узком диапазоне, затем вышла выше его верха.
"""
import json
import os
import time

import requests

# ---------- Основные сигналы ----------
WINDOWS = {5: 5.0, 15: 8.0, 60: 15.0}  # окно в минутах -> порог изменения в процентах
MIN_TURNOVER_USD = 500_000     # минимальный суточный оборот
ALERT_DOWN = True              # присылать ли и резкие падения
COOLDOWN_MIN = 60              # не повторять по монете чаще...
STEP_PCT = 10.0                # ...если цена не ушла дальше на столько процентов

# ---------- Ранний сигнал по обороту ----------
EARLY_ENABLED = True
EARLY_WINDOW_MIN = 3           # за какой срок сравниваем (минуты)
EARLY_VOL_RATIO = 5.0          # во сколько раз оборот выше обычного
EARLY_MIN_PCT = 1.5            # цена при этом выросла не меньше, чем на столько процентов
EARLY_MIN_DELTA_USD = 50_000   # верхняя граница нужного прироста оборота за период, $
EARLY_MIN_DELTA_FLOOR_USD = 8_000  # нижняя граница (для мелких монет), $
EARLY_DELTA_SHARE = 0.04       # нужный прирост = эта доля суточного оборота (между границами)
EARLY_MIN_TURNOVER_USD = 200_000
EARLY_COOLDOWN_MIN = 60

# ---------- Открытый интерес и ставка финансирования (с биржи Gate) ----------
GATE_ENABLED = True            # если Gate недоступен или монеты там нет, сообщения просто идут без этих строк
GATE_URL = "https://api.gateio.ws/api/v4/futures/usdt/tickers"

# ---------- Пробой полки ----------
SHELF_ENABLED = True
SHELF_HOURS = 4                # сколько часов цена должна стоять в узком диапазоне
SHELF_MIN_HISTORY_H = 3        # сколько часов истории нужно собрать, чтобы начать искать полки
SHELF_MAX_RANGE_PCT = 3.0      # максимальная ширина полки (от низа до верха), проценты
SHELF_BREAK_PCT = 2.0          # насколько выше верха полки должна выйти цена, проценты
SHELF_VOL_RATIO = 3.0          # во сколько раз оборот выше обычного при пробое (0 - не проверять)
SHELF_MIN_TURNOVER_USD = 200_000
SHELF_COOLDOWN_MIN = 240
# --------------------------------------

URL = "https://fapi.bitunix.com/api/v1/futures/market/tickers"
STATE_FILE = "state.json"
# ---------- Частота опроса и хранение истории ----------
POLL_SEC = 15                  # как часто опрашивать биржу внутри одного запуска
RUN_SEC = 265                  # сколько секунд работает один запуск
FINE_MIN = 6                   # последние минуты хранятся подробно (каждый опрос)
KEEP_MIN = 75                  # дальше до этого срока хранится реже (~раз в 4,5 мин)
KEEP_MAX_MIN = SHELF_HOURS * 60 + 20  # самое старое хранится ещё реже (~раз в 15 мин)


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


def fetch():
    r = requests.get(URL, timeout=20)
    r.raise_for_status()
    return r.json()["data"]


def fetch_gate():
    """Возвращает {символ: (открытый интерес в контрактах, ставка финансирования в долях)}."""
    if not GATE_ENABLED:
        return {}
    try:
        r = requests.get(GATE_URL, timeout=10)
        r.raise_for_status()
        out = {}
        for x in r.json():
            sym = str(x.get("contract", "")).replace("_", "")
            try:
                out[sym] = (float(x["total_size"]), float(x.get("funding_rate") or 0))
            except (KeyError, TypeError, ValueError):
                continue
        return out
    except Exception as e:
        print("Gate недоступен:", e)
        return {}


def extra_lines(hist, now, oi, funding, minutes, ref=None):
    """Строки про открытый интерес и ставку финансирования для сообщения."""
    lines = []
    ref = ref or reference(hist, now, minutes)
    if oi and ref and len(ref) >= 4 and ref[3]:
        lines.append(f"Открытый интерес (Gate) за {(now - ref[0]) / 60:.0f} мин: {(oi / ref[3] - 1) * 100:+.1f}%")
    if funding is not None:
        lines.append(f"Ставка финансирования (Gate): {funding * 100:+.3f}%")
    return lines


def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {"hist": {}, "last": {}}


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


def thin(entries, gap_sec):
    out, last = [], None
    for h in entries:
        if last is None or h[0] - last >= gap_sec:
            out.append(h)
            last = h[0]
    return out


def prune(hist, now):
    """Свежие записи хранит подробно, более старые прореживает."""
    fine = [h for h in hist if h[0] >= now - FINE_MIN * 60]
    mid = [h for h in hist if now - KEEP_MIN * 60 <= h[0] < now - FINE_MIN * 60]
    old = [h for h in hist if now - KEEP_MAX_MIN * 60 <= h[0] < now - KEEP_MIN * 60]
    return thin(old, 14 * 60) + thin(mid, 270) + fine


def cooled_down(state, key, now, price, direction, cooldown_min, step_pct):
    prev = state["last"].get(key)
    if not prev:
        return True
    age_min = (now - prev[0]) / 60
    moved = (price / prev[1] - 1) * 100 * prev[2]
    return age_min >= cooldown_min or (prev[2] == direction and moved >= step_pct)


def normal_check(state, sym, now, price, turnover, hist, oi, funding):
    """Возвращает True, если условие основного сигнала выполнено."""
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
    state["last"][sym] = [int(now), price, direction]

    arrow = "🟢 РОСТ" if direction > 0 else "🔴 ПАДЕНИЕ"
    lines = [f"{arrow}  {sym}", f"Цена: {price}"]
    for age, change in hits:
        lines.append(f"За {age:.0f} мин: {change:+.1f}%")
    lines.append(f"Оборот за сутки: {turnover/1e6:.1f} млн $")
    lines += extra_lines(hist, now, oi, funding, 5)
    send("\n".join(lines))
    return True


def early_check(state, sym, now, price, turnover, hist, oi, funding):
    """Резкий рост оборота вместе с началом роста цены."""
    if not EARLY_ENABLED or turnover < EARLY_MIN_TURNOVER_USD:
        return
    ref = reference(hist, now, EARLY_WINDOW_MIN)
    if not ref or len(ref) < 3 or ref[1] <= 0:
        return
    dt = now - ref[0]
    delta = turnover - ref[2]                 # прирост суточного оборота за период
    expected = turnover / 86400 * dt          # сколько в среднем набегает за такое время
    need = min(EARLY_MIN_DELTA_USD, max(EARLY_MIN_DELTA_FLOOR_USD, EARLY_DELTA_SHARE * turnover))
    if expected <= 0 or delta < need:
        return
    ratio = (delta + expected) / expected
    change = (price / ref[1] - 1) * 100
    if ratio < EARLY_VOL_RATIO or change < EARLY_MIN_PCT:
        return

    key = "E:" + sym
    if not cooled_down(state, key, now, price, 1, EARLY_COOLDOWN_MIN, STEP_PCT):
        return
    state["last"][key] = [int(now), price, 1]

    lines = [
        f"⚡ РАННИЙ СИГНАЛ  {sym}",
        f"Цена: {price}",
        f"За {dt/60:.0f} мин: {change:+.1f}%",
        f"Оборот за этот период примерно в {ratio:.0f} раз выше обычного",
        f"Оборот за сутки: {turnover/1e6:.1f} млн $",
    ]
    lines += extra_lines(hist, now, oi, funding, EARLY_WINDOW_MIN, ref)
    send("\n".join(lines))


def shelf_check(state, sym, now, price, turnover, hist, oi, funding):
    """Пробой полки. Возвращает True, если сообщение отправлено."""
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
        dt = now - ref[0]
        expected = turnover / 86400 * dt
        if expected > 0:
            ratio = (turnover - ref[2] + expected) / expected
    if SHELF_VOL_RATIO > 0 and (ratio is None or ratio < SHELF_VOL_RATIO):
        return False

    key = "S:" + sym
    if not cooled_down(state, key, now, price, 1, SHELF_COOLDOWN_MIN, STEP_PCT):
        return True
    state["last"][key] = [int(now), price, 1]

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
    lines += extra_lines(hist, now, oi, funding, 5)
    send("\n".join(lines))
    return True


def check(state, sym, now, price, turnover, oi=None, funding=None):
    hist = state["hist"].setdefault(sym, [])
    hist.append([int(now), price, int(turnover), oi])
    state["hist"][sym] = hist = prune(hist, now)

    if normal_check(state, sym, now, price, turnover, hist, oi, funding):
        return
    if shelf_check(state, sym, now, price, turnover, hist, oi, funding):
        return
    early_check(state, sym, now, price, turnover, hist, oi, funding)


def process(state, data, now, gate=None):
    gate = gate or {}
    for x in data:
        sym = x.get("symbol", "")
        if not sym.endswith("USDT"):
            continue
        try:
            price = float(x.get("lastPrice") or x.get("last"))
            turnover = float(x.get("quoteVol") or 0)
        except (TypeError, ValueError):
            continue
        oi, funding = gate.get(sym, (None, None))
        check(state, sym, now, price, turnover, oi, funding)


def save_state(state):
    state["hist"] = {k: v for k, v in state["hist"].items() if v}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, separators=(",", ":"))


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
