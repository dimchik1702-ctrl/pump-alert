"""
Разовая проверка рынка Bitunix. Запускается по расписанию,
историю цен и оборота хранит в файле state.json рядом со скриптом.

Два вида сигналов:
  РОСТ / ПАДЕНИЕ  - цена резко изменилась за 15 или 60 минут;
  РАННИЙ СИГНАЛ   - оборот резко вырос (в разы выше обычного) вместе с началом роста цены.
"""
import json
import os
import time

import requests

# ---------- Основные сигналы ----------
WINDOWS = {15: 8.0, 60: 15.0}  # окно в минутах -> порог изменения в процентах
MIN_TURNOVER_USD = 500_000     # минимальный суточный оборот
ALERT_DOWN = True              # присылать ли и резкие падения
COOLDOWN_MIN = 60              # не повторять по монете чаще...
STEP_PCT = 10.0                # ...если цена не ушла дальше на столько процентов

# ---------- Ранний сигнал по обороту ----------
EARLY_ENABLED = True
EARLY_WINDOW_MIN = 10          # за какой срок сравниваем
EARLY_VOL_RATIO = 5.0          # во сколько раз оборот выше обычного
EARLY_MIN_PCT = 1.5            # цена при этом выросла не меньше, чем на столько процентов
EARLY_MIN_DELTA_USD = 50_000   # минимальный прирост оборота за период (отсекает шум)
EARLY_MIN_TURNOVER_USD = 200_000
EARLY_COOLDOWN_MIN = 60
# --------------------------------------

URL = "https://fapi.bitunix.com/api/v1/futures/market/tickers"
STATE_FILE = "state.json"
KEEP_MIN = 75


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


def cooled_down(state, key, now, price, direction, cooldown_min, step_pct):
    prev = state["last"].get(key)
    if not prev:
        return True
    age_min = (now - prev[0]) / 60
    moved = (price / prev[1] - 1) * 100 * prev[2]
    return age_min >= cooldown_min or (prev[2] == direction and moved >= step_pct)


def normal_check(state, sym, now, price, turnover, hist):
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
    send("\n".join(lines))
    return True


def early_check(state, sym, now, price, turnover, hist):
    """Резкий рост оборота вместе с началом роста цены."""
    if not EARLY_ENABLED or turnover < EARLY_MIN_TURNOVER_USD:
        return
    ref = reference(hist, now, EARLY_WINDOW_MIN)
    if not ref or len(ref) < 3 or ref[1] <= 0:
        return
    dt = now - ref[0]
    delta = turnover - ref[2]                 # прирост суточного оборота за период
    expected = turnover / 86400 * dt          # сколько в среднем набегает за такое время
    if expected <= 0 or delta < EARLY_MIN_DELTA_USD:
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
    send("\n".join(lines))


def check(state, sym, now, price, turnover):
    hist = state["hist"].setdefault(sym, [])
    hist.append([int(now), price, int(turnover)])
    state["hist"][sym] = hist = [h for h in hist if h[0] >= now - KEEP_MIN * 60]

    if not normal_check(state, sym, now, price, turnover, hist):
        early_check(state, sym, now, price, turnover, hist)


def main():
    state = load_state()
    now = time.time()
    data = fetch()
    for x in data:
        sym = x.get("symbol", "")
        if not sym.endswith("USDT"):
            continue
        try:
            price = float(x.get("lastPrice") or x.get("last"))
            turnover = float(x.get("quoteVol") or 0)
        except (TypeError, ValueError):
            continue
        check(state, sym, now, price, turnover)
    state["hist"] = {k: v for k, v in state["hist"].items() if v}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, separators=(",", ":"))
    print("Проверено монет:", len(data))


if __name__ == "__main__":
    main()
