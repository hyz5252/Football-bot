"""Футбольный бот: берёт новости из RSS и публичных тг-каналов, постит с фото или видео.

Установка:  pip install requests beautifulsoup4 feedparser tzdata
Переменные окружения:
  BOT_TOKEN          токен от @BotFather
  CHANNEL_ID         например @my_football_channel
  ANTHROPIC_API_KEY  необязательно: перевод и пересказ на русском
Запуск:     python football_bot.py
"""
import base64
import difflib
import html
import json
import os
import random
import re
import time
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

import feedparser
import requests
from bs4 import BeautifulSoup

# Публичные каналы-источники: только имя, без @
TG_CHANNELS = ["myachPRO", "matchpremier", "zhfootballll", "myachrus", "GOAL24Main"]
RSS_FEEDS = [
    "https://www.championat.com/rss/news/football/",
    "https://www.sports.ru/rss/rubric.xml?s=208",
]
TZ = ZoneInfo("Europe/Kyiv")
NIGHT_FROM, NIGHT_TO = 23, 8   # ночью только главные новости
INTERVAL = 600      # проверка каждые 10 минут
PER_DAY = 5         # обычный день
PER_BIG_DAY = 12    # день больших матчей
BIG_DAYS = []       # даты вручную, например ["2027-06-05"]
EXTRA_URGENT = 3    # сверх лимита для главных новостей
URGENT = ["чемпион мира", "чемпионом мира", "выиграл лигу чемпионов", "золотой мяч",
          "завершил карьеру", "отправлен в отставку"]
GAP = 2 * 3600      # пауза между обычными постами
BIG_GAP = 30 * 60   # пауза в большой день
STATE = Path(__file__).with_name("state.json")

BOT_TOKEN = os.environ["BOT_TOKEN"]
CHANNEL_ID = os.environ["CHANNEL_ID"]
AI_KEY = os.getenv("ANTHROPIC_API_KEY")
UA = {"User-Agent": "Mozilla/5.0"}


def clean(text):
    return BeautifulSoup(text or "", "html.parser").get_text(" ", strip=True)


def from_telegram(channel):
    page = requests.get(f"https://t.me/s/{channel}", headers=UA, timeout=20).text
    for msg in BeautifulSoup(page, "html.parser").select(".tgme_widget_message"):
        body = msg.select_one(".tgme_widget_message_text")
        photo = msg.select_one(".tgme_widget_message_photo_wrap")
        video = msg.select_one("video[src]")
        found = re.search(r"url\('(.+?)'\)", photo.get("style", "")) if photo else None
        if not body or not (found or video):
            continue
        text = body.get_text("\n", strip=True)
        yield {
            "id": msg.get("data-post"),
            "title": text.split("\n")[0],
            "text": text,
            "photo": found.group(1) if found else None,
            "video": video["src"] if video else None,
            "link": f"https://t.me/{msg.get('data-post')}",
        }


def from_rss(url):
    raw = requests.get(url, headers=UA, timeout=20).content
    for e in reversed(feedparser.parse(raw).entries[:20]):
        media = list(e.get("enclosures", [])) + list(e.get("media_content", []))
        photo = next((m.get("href") or m.get("url") for m in media
                      if m.get("type", "image").startswith("image")), None)
        yield {
            "id": e.link,
            "title": clean(e.title),
            "text": clean(e.get("summary")),
            "photo": photo,
            "link": e.link,
        }


def og_image(url):
    page = requests.get(url, headers=UA, timeout=20).text
    tag = BeautifulSoup(page, "html.parser").find("meta", property="og:image")
    return tag.get("content") if tag else None


def rewrite(item):
    """Возвращает (заголовок, текст)."""
    if not AI_KEY:
        return item["title"], item["text"].removeprefix(item["title"]).strip()[:300]
    r = requests.post(
        "https://api.anthropic.com/v1/messages",
        headers={"x-api-key": AI_KEY, "anthropic-version": "2023-06-01"},
        json={
            "model": "claude-haiku-5-5",
            "max_tokens": 600,
            "messages": [{"role": "user", "content":
                "Ты ведёшь футбольный канал. Напиши свой пост по фактам из новости: "
                "живо, по-болельщицки, с новым заголовком и другим порядком мыслей. "
                "Не копируй фразы оригинала (имена и цифры сохраняй точно). "
                "Первая строка: заголовок, дальше 2-3 предложения. Без разметки, "
                "без упоминаний других каналов, ничего не выдумывай. "
                "Если это реклама, ставки, розыгрыш, опрос или не новость, "
                "ответь одним словом SKIP.\n\n"
                f"{item['title']}\n{item['text']}"}],
        },
        timeout=60,
    )
    r.raise_for_status()
    out = "".join(b.get("text", "") for b in r.json()["content"]).strip()
    title, _, body = out.partition("\n")
    return title, body.strip()


def has_watermark(image):
    """True, якщо на фото є водяний знак каналу або сторінки (перевіряє Claude)."""
    r = requests.post(
        "https://api.anthropic.com/v1/messages",
        headers={"x-api-key": AI_KEY, "anthropic-version": "2023-06-01"},
        json={
            "model": "claude-haiku-5-5",
            "max_tokens": 300,
            "messages": [{"role": "user", "content": [
                {"type": "image", "source": {
                    "type": "base64", "media_type": "image/jpeg",
                    "data": base64.b64encode(image).decode()}},
                {"type": "text", "text":
                    "Есть ли на картинке водяной знак, логотип, название или @ник "
                    "телеграм-канала, паблика или блога? Проверь углы и центр, "
                    "включая полупрозрачные надписи. Эмблемы клубов, реклама на "
                    "форме и стадионе не считаются. Ответь одним словом: YES или NO."},
            ]}],
        },
        timeout=60,
    )
    r.raise_for_status()
    out = "".join(b.get("text", "") for b in r.json()["content"])
    # все, крім чіткого NO, вважаємо водяним знаком
    return not out.strip().upper().startswith("NO")


def find_photo(title, body):
    """Шукає вільне фото на Wikimedia Commons. Тільки CC0 і суспільне надбання: підпис не потрібен."""
    r = requests.post(
        "https://api.anthropic.com/v1/messages",
        headers={"x-api-key": AI_KEY, "anthropic-version": "2023-06-01"},
        json={
            "model": "claude-haiku-5-5",
            "max_tokens": 300,
            "messages": [{"role": "user", "content":
                "Кто главный герой новости: футболист, тренер или клуб? Ответь только "
                "его именем по-английски, как в Википедии. Если такого нет, ответь "
                f"NONE.\n\n{title}\n{body}"}],
        },
        timeout=60,
    )
    r.raise_for_status()
    name = "".join(b.get("text", "") for b in r.json()["content"]).strip()
    if not name or name.upper() == "NONE":
        return None
    agent = {"User-Agent": "FootballNewsBot/1.0 (https://t.me/futlluck)"}
    r = requests.get(
        "https://commons.wikimedia.org/w/api.php",
        params={"action": "query", "format": "json", "generator": "search",
                "gsrsearch": f'"{name}" filetype:bitmap', "gsrnamespace": 6,
                "gsrlimit": 50, "prop": "imageinfo",
                "iiprop": "url|mime|extmetadata", "iiurlwidth": 1280},
        headers=agent, timeout=30,
    )
    r.raise_for_status()
    pages = r.json().get("query", {}).get("pages", {}).values()
    found = [p["imageinfo"][0] for p in pages if p.get("imageinfo")]
    found = [i for i in found if i.get("mime") == "image/jpeg"]
    checked = 0
    for info in random.sample(found, len(found)):
        meta = info.get("extmetadata", {})
        license_name = meta.get("LicenseShortName", {}).get("value", "")
        if not license_name.startswith(("CC0", "Public domain")):
            continue
        if checked == 3:  # не більше трьох перевірок на новину
            break
        checked += 1
        photo = requests.get(info["thumburl"], headers=agent, timeout=60)
        if not photo.ok or has_watermark(photo.content):
            continue
        return photo.content
    return None


# емодзі за темою: перевіряється заголовок, перший збіг перемагає
EMOJI = [
    ("🚑", r"\bтравм|\bповрежден"),
    ("🔁", r"\bтрансфер|\bперейд|\bперешел|\bперешёл|\bподписал|\bаренд"),
    ("🏆", r"\bкуб[ко]|\bчемпион|\bтрофе|золотой мяч|золотого мяча"),
]


def emoji_for(title):
    return next((e for e, words in EMOJI if re.search(words, title.lower())), "⚽")


def publish(item):
    from_tg = item["link"].startswith("https://t.me/")
    title, body = rewrite(item)
    if title.strip() == "SKIP":
        return False
    caption = (f"{emoji_for(title)} <b>{html.escape(title[:200])}</b>\n\n"
               f"{html.escape(body[:600])}\n\n"
               f'<a href="https://t.me/futlluck">Футбол Навсегда ⚽</a>')
    # відео з тг не беремо: водяний знак у ньому перевірити не можемо
    kind = "video" if item.get("video") and not from_tg else "photo"
    content = None
    if item.get(kind):
        media = requests.get(item[kind], headers=UA, timeout=120)
        media.raise_for_status()
        content = media.content
    if kind == "video" and len(content) > 50 * 1024 * 1024:
        print("Видео больше 50 МБ, пропущено:", item["link"])
        return False
    if from_tg and (content is None or has_watermark(content)):
        replacement = find_photo(title, body)
        if not replacement:
            print("Немає фото для заміни, пропущено:", item["link"])
            return False
        content = replacement
    name = "news.mp4" if kind == "video" else "news.jpg"
    method = "sendVideo" if kind == "video" else "sendPhoto"
    r = requests.post(f"https://api.telegram.org/bot{BOT_TOKEN}/{method}",
                      data={"chat_id": CHANNEL_ID, "caption": caption,
                            "parse_mode": "HTML"},
                      files={kind: (name, content)}, timeout=300)
    if not r.ok:
        raise RuntimeError(r.text)
    return True


def run_once():
    first = not STATE.exists()
    state = {"ids": [], "titles": []} if first else json.loads(STATE.read_text("utf-8"))
    # без ключа посты из тг не берём, чтобы не копировать их дословно
    sources = [(from_telegram, c) for c in TG_CHANNELS if AI_KEY] + [(from_rss, u) for u in RSS_FEEDS]
    sent = 0
    now = datetime.now(TZ)
    today = now.strftime("%Y-%m-%d")
    night = now.hour >= NIGHT_FROM or now.hour < NIGHT_TO
    if state.get("day") != today:
        state.update(day=today, count=0)
    big = today in BIG_DAYS
    limit = PER_BIG_DAY if big else PER_DAY
    gap = BIG_GAP if big else GAP
    for reader, source in sources:
        try:
            items = list(reader(source))
        except Exception as err:
            print("Источник недоступен:", source, err)
            continue
        for item in reversed(items):  # сначала свежие
            if item["id"] in state["ids"]:
                continue
            title = item["title"].lower()
            duplicate = any(difflib.SequenceMatcher(None, title, t).ratio() > 0.65
                            for t in state["titles"])
            if not first and not duplicate:
                urgent = any(w in item["text"].lower() or w in title for w in URGENT)
                cap = limit + (EXTRA_URGENT if urgent else 0)
                too_soon = time.time() - state.get("last", 0) < gap
                quiet = night and not (urgent or big)
                if sent or quiet or state["count"] >= cap or (too_soon and not urgent):
                    continue
                try:
                    if not item.get("video"):
                        item["photo"] = item["photo"] or og_image(item["link"])
                    if not (item["photo"] or item.get("video")):
                        state["ids"].append(item["id"])
                        continue
                    if publish(item):
                        sent += 1
                        state["count"] += 1
                        state["last"] = time.time()
                        # одразу зберігаємо, щоб після збою не було дубля
                        saved = dict(state, ids=state["ids"] + [item["id"]],
                                     titles=state["titles"] + [title])
                        STATE.write_text(json.dumps(saved, ensure_ascii=False), "utf-8")
                    time.sleep(5)
                except Exception as err:
                    print("Не отправлено:", item["link"],
                          str(err).replace(BOT_TOKEN, "***"))
                    continue
            state["ids"].append(item["id"])
            state["titles"].append(title)
    state.update(ids=state["ids"][-2000:], titles=state["titles"][-300:])
    STATE.write_text(json.dumps(state, ensure_ascii=False), "utf-8")
    print("Опубликовано:", sent)


if __name__ == "__main__":
    while True:
        run_once()
        if os.getenv("ONCE"):  # для GitHub Actions: один прохід і вихід
            break
        time.sleep(INTERVAL)
