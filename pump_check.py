"""
Разовая проверка рынка Bitunix. Запускается по расписанию (GitHub Actions),
историю цен хранит в файле state.json рядом со скриптом.
"""
import json
import os
import time

import requests

# ---------- Настройки ----------
WINDOWS = {15: 8.0, 60: 15.0}  # окно в минутах -> порог изменения в процентах
MIN_TURNOVER_USD = 500_000     # минимальный суточный оборот
ALERT_DOWN = True              # присылать ли и резкие падения
COOLDOWN_MIN = 60              # не повторять по монете чаще...
STEP_PCT = 10.0                # ...если цена не ушла дальше на столько процентов
# -------------------------------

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


def check(state, sym, now, price, turnover):
    hist = state["hist"].setdefault(sym, [])
    hist.append([int(now), price])
    state["hist"][sym] = hist = [h for h in hist if h[0] >= now - KEEP_MIN * 60]

    if turnover < MIN_TURNOVER_USD:
        return

    hits = []
    for minutes, limit in WINDOWS.items():
        ref = reference(hist, now, minutes)
        if not ref or ref[1] <= 0:
            continue
        change = (price / ref[1] - 1) * 100
        if change >= limit or (ALERT_DOWN and change <= -limit):
            hits.append(((now - ref[0]) / 60, change))
    if not hits:
        return

    direction = 1 if hits[0][1] > 0 else -1
    prev = state["last"].get(sym)
    if prev:
        age_min = (now - prev[0]) / 60
        moved = (price / prev[1] - 1) * 100 * prev[2]
        if age_min < COOLDOWN_MIN and not (prev[2] == direction and moved >= STEP_PCT):
            return
    state["last"][sym] = [int(now), price, direction]

    arrow = "🟢 РОСТ" if direction > 0 else "🔴 ПАДЕНИЕ"
    lines = [f"{arrow}  {sym}", f"Цена: {price}"]
    for age, change in hits:
        lines.append(f"За {age:.0f} мин: {change:+.1f}%")
    lines.append(f"Оборот за сутки: {turnover/1e6:.1f} млн $")
    send("\n".join(lines))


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
    # забыть монеты, которых давно нет в данных
    state["hist"] = {k: v for k, v in state["hist"].items() if v}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, separators=(",", ":"))
    print("Проверено монет:", len(data))


if __name__ == "__main__":
    main()
