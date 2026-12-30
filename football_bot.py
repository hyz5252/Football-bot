"""Футбольный бот: берёт новости из RSS и публичных тг-каналов, постит с фото.

Установка:  pip install requests beautifulsoup4 feedparser pillow tzdata
Переменные окружения:
  BOT_TOKEN          токен от @BotFather
  CHANNEL_ID         например @my_football_channel
  GEMINI_API_KEY     необязательно: пересказ и тг-каналы (бесплатный тариф Google)
Запуск:     python football_bot.py
Перевірка:  CHECK=1 python football_bot.py   (нічого не публікує)
"""
import base64
import calendar
import difflib
import html
import io
import json
import math
import os
import random
import re
import sys
import time
import unicodedata
from datetime import datetime, timedelta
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
    "https://www.sport-express.ru/services/materials/news/football/se/",
]
TZ = ZoneInfo("Europe/Kyiv")
NIGHT_FROM, NIGHT_TO = 24, 8   # пости до 00:00, далі лише головні новини
INTERVAL = 600      # проверка каждые 10 минут
PER_DAY = 5         # обычный день
PER_BIG_DAY = 12    # день больших матчей
BIG_DAYS = []       # даты вручную, например ["2027-06-05"]
EXTRA_URGENT = 3    # сверх лимита для главных новостей
MAX_FAILS = 3       # після стількох помилок новину пропускаємо
BODY_LIMIT = 700    # довжина тексту посту (підпис у Telegram до 1024 символів)
# важливі новини (регулярні вирази, шукаються в тексті малими літерами)
URGENT = re.compile("|".join([
    r"\b(?:чм|че|зм|лч|ле|лк|лн)\b",   # скорочення лише окремими словами
    r"\bлиг(?:а|и|е|у|ой|ою) (?:чемпионов|европы|наций|конференций)\b",
    r"\bчемпион(?:ат\w*|ы|а|у|ом|ов|е)? (?:мира|европы)\b",
    r"\bзолот(?:ой|ого|ому|ым|ом) мяч(?:а|у|ом|е)?\b",
    r"\bевро[- ]?20\d\d\b",
    r"\bзаверш\w+ карьеру\b",
    r"\b(?:отправ\w+ в отставку|уволен\w*)\b",
]))
MAX_AGE = 12 * 3600  # старіші новини вже не публікуємо
# смерть і трагедії: стриманий пост без веселих емодзі
TRAGEDY = re.compile(r"\bгибел|\bпогиб|\bсмерт|\bскончал|\bум(?:ер|ерла|ерли)\b|"
                     r"соболезнован|\bтрагед|\bтраур|\bпохорон|без вести|поиск\w* (?:пропавш|вратар|футболист)")
# "«Клуб» — «Клуб»: ..." це поточні події матчу: до публікації вони застарівають
# (голи по ходу гри бот бере напряму з ESPN)
MATCH_PREFIX = re.compile(r"^«[^»]+» [—–-] «[^»]+»:\s*")
RESULT_WORDS = re.compile(r"результат|обыграл|победил|разгромил|вничью|итог|заверш", re.IGNORECASE)
GAP = 2 * 3600      # пауза между обычными постами
BIG_GAP = 30 * 60   # пауза в большой день
STATE = Path(__file__).with_name("state.json")

BOT_TOKEN = os.environ["BOT_TOKEN"]
CHANNEL_ID = os.environ["CHANNEL_ID"]
AI_KEY = os.getenv("GEMINI_API_KEY")
AI_MODEL = "gemini-3.5-flash-lite"
UA = {"User-Agent": "Mozilla/5.0"}


def clean(text):
    return BeautifulSoup(text or "", "html.parser").get_text(" ", strip=True)


def headline(text):
    """Перший рядок, у якому є літери (а не самі емодзі)."""
    return next((line for line in text.split("\n") if re.search(r"[^\W\d_]", line)),
                text.split("\n")[0])


def normalize(title):
    """Заголовок без емодзі та розділових знаків, для пошуку дублів."""
    return " ".join(re.sub(r"[^\w\s]", " ", title.lower()).split())


def is_live_update(title):
    return bool(MATCH_PREFIX.match(title)) and not RESULT_WORDS.search(title)


def is_duplicate(title, old):
    """Та сама новина? Різні клуби, числа чи події означають, що ні."""
    title, old = title.lower(), old.lower()
    for pattern in (r"«([^»]+)»", r"\d+"):
        a, b = set(re.findall(pattern, title)), set(re.findall(pattern, old))
        if a and b and not (a <= b or b <= a):
            return False
    a, b = (normalize(MATCH_PREFIX.sub("", t)) for t in (title, old))
    return bool(a) and difflib.SequenceMatcher(None, a, b).ratio() > 0.65


def from_telegram(channel):
    r = requests.get(f"https://t.me/s/{channel}", headers=UA, timeout=20)
    r.raise_for_status()
    for msg in BeautifulSoup(r.text, "html.parser").select(".tgme_widget_message"):
        # текст самого посту, а не цитати, на яку він відповідає
        body = (msg.select_one(".tgme_widget_message_text.js-message_text")
                or msg.select_one(".tgme_widget_message_text:not(.js-message_reply_text)"))
        photo = msg.select_one(".tgme_widget_message_photo_wrap")
        video = msg.select_one("video[src]")
        found = re.search(r"url\('(.+?)'\)", photo.get("style", "")) if photo else None
        if not body or not (found or video):
            continue
        # новий рядок тільки там, де є <br>: жирний текст і емодзі не рвуть речення
        for br in body.find_all("br"):
            br.replace_with("\n")
        lines = (line.strip() for line in body.get_text().split("\n"))
        text = "\n".join(line for line in lines if line)
        if not text:
            continue
        stamp = msg.select_one("time[datetime]")
        yield {
            "date": datetime.fromisoformat(stamp["datetime"]).timestamp() if stamp else None,
            "id": msg.get("data-post"),
            "title": headline(text),
            "text": text,
            "photo": found.group(1) if found else None,
            "video": video["src"] if video else None,
            "link": f"https://t.me/{msg.get('data-post')}",
        }


def from_rss(url):
    r = requests.get(url, headers=UA, timeout=20)
    r.raise_for_status()
    for e in reversed(feedparser.parse(r.content).entries[:20]):
        if not e.get("link") or not e.get("title"):
            continue
        media = list(e.get("enclosures", [])) + list(e.get("media_content", []))
        photo = next((m.get("href") or m.get("url") for m in media
                      if m.get("type", "image").startswith("image")), None)
        stamp = e.get("published_parsed")
        yield {
            "date": calendar.timegm(stamp) if stamp else None,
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


def ask_ai(prompt, image=None):
    """Запит до Gemini: текст і, за потреби, картинка."""
    parts = [{"text": prompt}]
    if image:
        mime = ("image/png" if image.startswith(b"\x89PNG")
                else "image/webp" if image[8:12] == b"WEBP" else "image/jpeg")
        parts.append({"inline_data": {"mime_type": mime,
                                      "data": base64.b64encode(image).decode()}})
    time.sleep(5)  # щоб не впертися в ліміт безкоштовного тарифу
    r = requests.post(
        "https://generativelanguage.googleapis.com/v1beta/models/"
        f"{AI_MODEL}:generateContent",
        headers={"x-goog-api-key": AI_KEY},
        json={"contents": [{"parts": parts}]},
        timeout=60,
    )
    r.raise_for_status()
    data = r.json()
    try:
        candidate = data["candidates"][0]
        if candidate.get("finishReason") == "SAFETY":
            raise RuntimeError("Gemini заблокував відповідь фільтром безпеки")
        out = candidate["content"]["parts"]
    except (KeyError, IndexError, TypeError):
        raise RuntimeError(f"Gemini не повернув відповідь: {str(data)[:300]}")
    return "".join(p.get("text", "") for p in out if not p.get("thought")).strip()


def rewrite(item):
    """Возвращает (заголовок, текст)."""
    if not AI_KEY:
        return item["title"], item["text"].removeprefix(item["title"]).strip()
    out = ask_ai(
                "Ты ведёшь футбольный канал. Напиши свой пост по фактам из новости: "
                "живо, по-болельщицки, с новым заголовком и другим порядком мыслей. "
                "Не копируй фразы оригинала (имена и цифры сохраняй точно). "
                "Первая строка: эмодзи и заголовок. Дальше ровно 2 коротких абзаца по "
                "1-2 предложения, между абзацами пустая строка. Каждый абзац начинай "
                "с одного эмодзи по смыслу, внутри и в конце абзацев эмодзи не ставь. "
                "Эмодзи разные, не повторяй их. "
                "Весь текст до 600 знаков. Без разметки, "
                "без упоминаний других каналов, ничего не выдумывай. "
                "Клубы, имена, должности и счёт бери только из новости. Не добавляй "
                "из своих знаний, кто где играет или кого тренирует: они устарели. "
                "Если это реклама, ставки, розыгрыш, опрос, не новость или "
                "промежуточный счёт незаконченного матча, "
                "ответь одним словом SKIP. "
                "О смерти или трагедии пиши сдержанно, уважительно и без эмодзи.\n\n"
                f"{item['title']}\n{item['text']}")
    out = out.replace("**", "").strip()
    if re.match(r"\W*SKIP\b", out, re.IGNORECASE):
        return "SKIP", ""
    if not out:
        raise RuntimeError("Gemini повернув порожній текст")
    if not is_faithful(f"{item['title']}\n{item['text']}", out):
        print("ШІ додав факти, яких немає в новині, пропущено:", item["link"])
        return "SKIP", ""
    title, _, body = out.partition("\n")
    return title.strip("# "), body.strip()


def is_faithful(source, post):
    """Друга перевірка: чи не вигадав ШІ клуб, ім'я або рахунок."""
    out = ask_ai(
                "Сравни пост с новостью. Есть ли в посте клубы, имена, должности, "
                "цифры, счёт или события, которых нет в новости или которые ей "
                "противоречат? Эмодзи и эмоции не считаются. "
                "Ответь одним словом: YES или NO.\n\n"
                f"НОВОСТЬ:\n{source}\n\nПОСТ:\n{post}")
    return out.strip(" *.\"'\n").upper().startswith("NO")


def has_watermark(image):
    """True, якщо на фото є водяний знак каналу або сторінки (перевіряє Gemini)."""
    out = ask_ai(
                    "Есть ли на картинке водяной знак, логотип, название или @ник "
                    "телеграм-канала, паблика или блога? Проверь углы и центр, "
                    "включая полупрозрачные надписи. Эмблемы клубов, реклама на "
                    "форме и стадионе не считаются. Ответь одним словом: YES или NO.",
        image)
    # все, крім чіткого NO, вважаємо водяним знаком
    return not out.strip(" *.\"'\n").upper().startswith("NO")


def find_photo(title, body):
    """Шукає вільне фото на Wikimedia Commons. Тільки CC0 і суспільне надбання: підпис не потрібен."""
    name = ask_ai(
                "Кто главный герой новости: футболист, тренер или клуб? Ответь только "
                "его именем по-английски, как в Википедии. Если такого нет, ответь "
                f"NONE.\n\n{title}\n{body}")
    name = name.strip(" .*\"'\n")
    if not name or name.upper().startswith("NONE"):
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


# Емодзі за темами: (слова для пошуку, варіанти). Конкретніші теми стоять вище.
THEMES = [(words, icons.split()) for words, icons in [
    (r"\bничь|не выявили победител|разошлись миром", "🤝 😐 ⚖️"),
    (r"\bтравм|\bповрежден|\bперелом|\bоперац|\bлазарет|\bвыбыл", "🚑 🩹 🤕 🏥"),
    (r"\bзаверш\w+ (?:свою )?карьер", "👋 🥹 🫡 🕊️"),
    (r"\bувол|\bотставк|покин\w+ пост", "🚪 📉 ⛔ 🧳"),
    (r"\bкарточк|\bдисквалиф|\bудал[её]н|\bоштраф|\bштраф(?:а|ом|ы)?\b", "🟥 🟨 ⚖️ 🚫"),
    (r"золот\w+ (?:мяч|бутс)|\bнаград|\bлучш(?:ий|им) (?:игрок|футболист)", "👑 🥇 ✨ 🏅"),
    (r"\bтрансфер|\bпереход|\bперейд|\bпереш[её]л|\bподписа|\bаренд", "🔁 ✈️ 🛫 💼 🆕"),
    (r"\bконтракт|\bсоглашени|\bпродл", "✍️ 📝 🖊️ 🤝"),
    (r"\bмиллион|\bмлн\b|\bмиллиард|\bзарплат|\bстоимост", "💰 💸 💶 🤑"),
    (r"\bрекорд|\bисторическ|\bвпервые", "📈 🚀 💥 🌟"),
    (r"\bвратар|\bголкипер|\bсейв", "🧤 🛡️ 🧱"),
    (r"\bгол(?:а|у|ы|ов|ом|ами)?\b|\bзабил|\bзабив|\bдубл[ья]|\bхет-?трик|\bбомбардир|\bпенальти", "⚽ 🥅 🎯 👟"),
    (r"\bдерби|\bкласико|\bпротивостоян", "⚔️ 🌶️ 🧨"),
    (r"\bпоражени|\bпроигр|\bуступил|\bвылет|\bпровал", "💔 😔 🥶 😤"),
    (r"\bпобед|\bобыграл|\bразгром|\bвыигр", "💪 🎉 🙌 😎"),
    (r"\bлиг\w+ чемпионов|\bлч\b", "⭐ 🌟 💫"),
    (r"\bсборн|\bчм\b|чемпионат\w* мира", "🌍 🌎 🌏"),
    (r"\bкуб(?:ок|ка|ке|ку|ком|ки|ков)\b|\bчемпион|\bтрофе|\bтитул|\bфинал", "🏆 🥇 👑 🏅"),
    (r"\bтренер|\bнаставник|\bтактик", "🧠 📋 👔 🎓"),
    (r"\bдебют|\bмолод|\bюн(?:ый|ого|ому)|\bвоспитанник", "🌱 🐣 ✨"),
    (r"\bзаяв|\bсказал|\bрассказал|\bпризнал|\bсчитает|\bинтервью|\bвысказал", "🗣️ 💬 🎙️ 📢"),
    (r"\bболельщик|\bфанат|\bстадион|\bтрибун", "📣 🏟️ 🥁"),
    (r"\bматч|\bтур[ае]?\b|\bсыгра", "🏟️ 📅 ⏱️"),
]]
DEFAULT_EMOJI = "⚽ 🔥 📌 ⚡ 👀 📰 ✨ 🎯 💥 🔎 🧐 📊".split()


def pick_emoji(text, used):
    """Емодзі за змістом тексту, по можливості без повторів у межах посту."""
    lower = text.lower()
    groups = [icons for words, icons in THEMES if re.search(words, lower)]
    for icons in groups + [DEFAULT_EMOJI]:
        free = [e for e in icons if e not in used]
        if free:
            choice = random.choice(free)
            used.add(choice)
            return choice
    return ""


def is_emoji(char):
    code = ord(char)
    return code >= 0x1F000 or 0x2300 <= code <= 0x2BFF or char in "‼⁉"


def cut(text, limit):
    """Обрізає по кінцю речення або слова, а не посеред слова."""
    if len(text) <= limit:
        return text
    head = text[:limit]
    end = max(head.rfind(c) for c in ".!?…")
    if end >= limit // 2:
        return head[:end + 1]
    return head[:limit - 1].rsplit(" ", 1)[0].rstrip(" ,;:—-") + "…"


def strip_emoji(text):
    """Прибирає емодзі на початку рядка."""
    while text and (is_emoji(text[0]) or text[0] in "\ufe0f\u200d "):
        text = text[1:]
    return text


def strip_all_emoji(text):
    kept = "".join(c for c in text if not (is_emoji(c) or c in "\ufe0f\u200d"))
    return " ".join(kept.split())


def paragraphs(body):
    """Ділить текст на абзаци; суцільний текст розбиває по реченнях."""
    parts = [line.strip() for line in body.split("\n") if line.strip()]
    if len(parts) == 1:
        parts[0] = cut(parts[0], BODY_LIMIT)  # спершу скорочуємо, потім ділимо
        # крапка після однієї великої літери (К. Роналду) речення не закінчує
        sentences = re.split(
            r'(?<=[.!?…])(?<!\b[A-ZА-ЯЁ]\.)\s+(?=[A-ZА-ЯЁ0-9«"“])', parts[0])
        count = min(2, len(sentences))
        size, extra = divmod(len(sentences), count)
        parts, start = [], 0
        for i in range(count):
            end = start + size + (i < extra)
            parts.append(" ".join(sentences[start:end]))
            start = end
    if len(parts) > 2:  # не більше двох абзаців: зайві об'єднуємо
        half = (len(parts) + 1) // 2
        parts = [" ".join([group[0]] + [strip_emoji(part) for part in group[1:]])
                 for group in (parts[:half], parts[half:])]
    result, left = [], BODY_LIMIT
    for part in parts:
        if left < 80:
            break
        part = cut(part, left)
        result.append(part)
        left -= len(part)
    return result


# вигляд посту обирається випадково, щоб стрічка не була під один шаблон:
#   "абзаци"   два абзаци, кожен починається з емодзі
#   "суцільний" один блок без поділу (тільки для коротких текстів)
#   "спокійний" два абзаци, одне емодзі в самому кінці
LAYOUTS = ["абзаци", "суцільний", "спокійний"]
SOLID_LIMIT = 350   # довший текст суцільним блоком читати важко


def build_caption(title, body, layout=None):
    """Підпис: заголовок, абзаци з емодзі, посилання на канал."""
    title = cut(title.strip(), 200)
    parts = paragraphs(body)
    # емодзі, які вже поставив ШІ, повторно не беремо
    used = {e for _, icons in THEMES for e in icons if e in title + body}
    used |= {e for e in DEFAULT_EMOJI if e in title + body}
    icon = ""
    if not (title and is_emoji(title[0])):
        icon = pick_emoji(title, used) + " "
    if TRAGEDY.search(f"{title} {body}".lower()):
        calm = [strip_all_emoji(x) for x in [title] + parts]
        blocks = [f"🕊️ <b>{html.escape(calm[0])}</b>"] + [html.escape(x) for x in calm[1:]]
        blocks.append('<a href="https://t.me/futlluck">Футбол Навсегда ⚽</a>')
        return "\n\n".join(blocks)
    blocks = [f"{icon}<b>{html.escape(title)}</b>"]
    if not layout:
        short = sum(map(len, parts)) <= SOLID_LIMIT
        layout = random.choice([x for x in LAYOUTS if short or x != "суцільний"])
    if parts and layout == "суцільний":
        parts = [" ".join([parts[0]] + [strip_emoji(part) for part in parts[1:]])]
    if layout == "спокійний":
        parts = [strip_emoji(part) for part in parts]
        if parts and not any(map(is_emoji, parts[-1])):
            parts[-1] += " " + pick_emoji(parts[-1], used)
    else:
        parts = [part if any(map(is_emoji, part)) else f"{pick_emoji(part, used)} {part}"
                 for part in parts]
    blocks += [html.escape(part) for part in parts]
    blocks.append('<a href="https://t.me/futlluck">Футбол Навсегда ⚽</a>')
    return "\n\n".join(blocks)


def emblem(size):
    """Емблема каналу (кубок із зірками в колі), без тексту."""
    from PIL import Image, ImageDraw

    lilac, light = (191, 162, 255, 255), (227, 216, 255, 255)
    violet, dark = (105, 85, 217, 255), (55, 40, 160, 255)
    glow = Image.radial_gradient("L").resize((1024, 1024))
    back = Image.composite(Image.new("RGBA", (1024, 1024), (34, 20, 96, 255)),
                           Image.new("RGBA", (1024, 1024), (104, 52, 196, 255)), glow)
    d = ImageDraw.Draw(back)

    def curve(a, b, c, e, n=40):
        return [tuple((1 - t) ** 3 * a[i] + 3 * (1 - t) ** 2 * t * b[i]
                      + 3 * (1 - t) * t ** 2 * c[i] + t ** 3 * e[i] for i in (0, 1))
                for t in (k / n for k in range(n + 1))]

    def star(x, y, r):
        points = []
        for k in range(10):
            radius = r if k % 2 == 0 else r * 0.4
            angle = math.radians(36 * k - 90)
            points.append((x + radius * math.cos(angle), y + radius * math.sin(angle)))
        return points

    d.ellipse((35, 35, 989, 989), outline=lilac, width=15)
    left = (curve((310, 297), (200, 285), (205, 390), (240, 440))
            + curve((240, 440), (275, 500), (320, 535), (395, 545)))
    for handle in (left, [(1024 - x, y) for x, y in left]):
        d.line(handle, fill=lilac, width=38, joint="curve")
    side = curve((303, 250), (310, 470), (370, 600), (512, 630))
    d.polygon(side + [(1024 - x, y) for x, y in reversed(side)], fill=lilac)
    d.polygon([(475, 620), (549, 620), (540, 710), (582, 746), (442, 746), (484, 710)],
              fill=lilac)
    d.ellipse((457, 625, 567, 665), fill=violet)
    d.rounded_rectangle((285, 225, 740, 270), 18, fill=light)
    d.rounded_rectangle((387, 745, 637, 795), 14, fill=light)
    d.rounded_rectangle((357, 790, 667, 860), 14, fill=violet)
    d.polygon(star(512, 405, 95), fill=dark)
    for x, y, r in ((362, 160, 34), (512, 135, 54), (662, 160, 34)):
        d.polygon(star(x, y, r), fill=lilac)

    mask = Image.new("L", (1024, 1024), 0)
    ImageDraw.Draw(mask).ellipse((35, 35, 989, 989), fill=255)
    back.putalpha(mask)
    return back.resize((size, size), Image.LANCZOS)


def add_watermark(photo):
    """Емблема в правому нижньому куті. Якщо не вийшло, фото без змін."""
    try:
        from PIL import Image
        img = Image.open(io.BytesIO(photo)).convert("RGBA")
        size = max(48, min(img.size) // 6)
        pad = size // 5
        img.alpha_composite(emblem(size), (img.width - size - pad, img.height - size - pad))
        out = io.BytesIO()
        img.convert("RGB").save(out, "JPEG", quality=93)
        return out.getvalue()
    except Exception as err:
        print("Водяний знак не додано:", err)
        return photo


def prepare_telegram_photo(content):
    """Готує JPEG до ліміту Telegram: не більше 10 МБ та  JPEG RGB."""
    from PIL import Image
    try:
        image = Image.open(io.BytesIO(content))
        image.load()
        image = image.convert("RGB")
        # Зменшуємо великі зображення, зберігаючи пропорції.
        image.thumbnail((2560, 2560), Image.Resampling.LANCZOS)
        for quality in (90, 82, 74, 65, 55):
            out = io.BytesIO()
            image.save(out, "JPEG", quality=quality, optimize=True)
            data = out.getvalue()
            if len(data) <= 9_500_000:
                return data
        raise RuntimeError("Не вдалося стиснути фото до ліміту Telegram")
    except Exception as err:
        raise RuntimeError(f"Помилка підготовки фото: {err}") from err


def publish(item):
    from_tg = item["link"].startswith("https://t.me/")
    title, body = rewrite(item)
    if title == "SKIP":
        return False
    caption = build_caption(title, body)
    # Telegram рахує ліміт підпису в UTF-16, а не в Python-символах.
    while len(caption.encode("utf-16-le")) // 2 > 1024 and body:
        body = cut(body, max(0, len(body) - 25))
        caption = build_caption(title, body)
    if len(caption.encode("utf-16-le")) // 2 > 1024:
        raise RuntimeError("Підпис перевищує ліміт Telegram 1024 UTF-16")
    # відео з тг не беремо: водяний знак у ньому перевірити не можемо
    kind = "video" if item.get("video") and not from_tg else "photo"
    content = None
    if item.get(kind):
        media = requests.get(item[kind], headers=UA, timeout=120)
        if media.ok:  # якщо фото не відкрилось, нижче шукаємо заміну
            content = media.content
    if kind == "video" and content and len(content) > 50 * 1024 * 1024:
        print("Видео больше 50 МБ, пропущено:", item["link"])
        return False
    if kind == "photo" and AI_KEY and (content is None or has_watermark(content)):
        replacement = find_photo(title, body)
        if not replacement:
            print("Немає фото для заміни, пропущено:", item["link"])
            return False
        content = replacement
    if not content:
        print("Немає файлу, пропущено:", item["link"])
        return False
    if kind == "photo":
        content = add_watermark(content)
        content = prepare_telegram_photo(content)
    name = "news.mp4" if kind == "video" else "news.jpg"
    method = "sendVideo" if kind == "video" else "sendPhoto"
    r = requests.post(f"https://api.telegram.org/bot{BOT_TOKEN}/{method}",
                      data={"chat_id": CHANNEL_ID, "caption": caption,
                            "parse_mode": "HTML"},
                      files={kind: (name, content)}, timeout=300)
    if not r.ok:
        # Авторизація/права не виправляться повтором; 429 і 5xx можна повторити.
        temporary = r.status_code == 429 or r.status_code >= 500
        exc = requests.HTTPError if temporary else RuntimeError
        raise exc(f"Telegram HTTP {r.status_code}: {r.text[:1000]}")
    try:
        payload = r.json()
    except ValueError as err:
        raise requests.RequestException("Telegram повернув не-JSON відповідь") from err
    if not payload.get("ok"):
        code = payload.get("error_code", r.status_code)
        message = payload.get("description", "невідома помилка Telegram")
        if code == 429 or code >= 500:
            raise requests.HTTPError(f"Telegram {code}: {message}")
        raise RuntimeError(f"Telegram {code}: {message}")
    return True


# власні рубрики: матчі дня та опитування "хто переможе" (розклад ESPN, без ключа)
LEAGUES = [("uefa.champions", "Лига чемпионов"), ("eng.1", "АПЛ"), ("esp.1", "Ла Лига"),
           ("ita.1", "Серия А"), ("ger.1", "Бундеслига"), ("fra.1", "Лига 1"),
           ("uefa.europa", "Лига Европы")]
LEAGUE_ICONS = {"Лига чемпионов": "⭐", "АПЛ": "🏴󠁧󠁢󠁥󠁮󠁧󠁿", "Ла Лига": "🇪🇸",
                "Серия А": "🇮🇹", "Бундеслига": "🇩🇪", "Лига 1": "🇫🇷",
                "Лига Европы": "🟠"}
# запасні опитування на дні без матчів
POLLS = [("🌟 Кто сейчас лучший в мире?", ["🇫🇷 Мбаппе", "🇳🇴 Холанд", "🇪🇸 Ямаль", "🤔 Другой"]),
         ("🔥 Какая лига самая интересная?", ["🏴󠁧󠁢󠁥󠁮󠁧󠁿 АПЛ", "🇪🇸 Ла Лига", "🇮🇹 Серия А", "🇩🇪 Бундеслига"]),
         ("🏆 Что важнее для игрока?", ["⭐ Лига чемпионов", "🌍 Чемпионат мира", "👑 Золотой мяч"])]


def todays_matches(now):
    """Матчі, що ще не почалися сьогодні за Києвом, і чи відповіли всі джерела."""
    dates = f"{now - timedelta(days=1):%Y%m%d}-{now:%Y%m%d}"
    found, complete = [], True
    for slug, league in LEAGUES:
        try:
            r = requests.get("https://site.api.espn.com/apis/site/v2/sports/soccer/"
                             f"{slug}/scoreboard", params={"dates": dates},
                             headers=UA, timeout=20)
            r.raise_for_status()
            for event in r.json().get("events", []):
                start = datetime.fromisoformat(
                    event["date"].replace("Z", "+00:00")).astimezone(TZ)
                if (event["status"]["type"]["state"] != "pre" or start <= now
                        or start.date() != now.date()):
                    continue
                teams = {c["homeAway"]: c["team"]["displayName"]
                         for c in event["competitions"][0]["competitors"]}
                found.append((league, start, club(teams["home"]), club(teams["away"])))
        except Exception as err:
            complete = False
            print("Розклад недоступний:", slug, err)
    return found, complete


def send(method, files=None, **data):
    r = requests.post(f"https://api.telegram.org/bot{BOT_TOKEN}/{method}",
                      data={"chat_id": CHANNEL_ID, **data}, files=files, timeout=60)
    if not r.ok:
        exc = requests.HTTPError if r.status_code == 429 or r.status_code >= 500 else RuntimeError
        raise exc(f"Telegram HTTP {r.status_code}: {r.text[:1000]}")
    try:
        payload = r.json()
    except ValueError as err:
        raise requests.RequestException("Telegram повернув не-JSON відповідь") from err
    if not payload.get("ok"):
        code = payload.get("error_code", r.status_code)
        message = payload.get("description", "невідома помилка Telegram")
        if code == 429 or code >= 500:
            raise requests.HTTPError(f"Telegram {code}: {message}")
        raise RuntimeError(f"Telegram {code}: {message}")
    return payload.get("result")


def matches_image(matches, now):
    """Об'ємна фіолетова таблиця матчів з водяним знаком каналу (JPEG)."""
    from PIL import Image, ImageDraw, ImageFilter, ImageFont

    def font(size, bold=False):
        name = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
        return ImageFont.truetype(name, size)

    lilac, light, violet = (191, 162, 255), (227, 216, 255), (105, 85, 217)
    width = 1080
    leagues = len({m[0] for m in matches})
    rows = leagues * 66 + len(matches) * 92
    height = max(1080, 450 + rows)

    # фон: світлий центр, темні краї
    glow = Image.radial_gradient("L").resize((width, height))
    img = Image.composite(Image.new("RGBA", (width, height), (24, 14, 76, 255)),
                          Image.new("RGBA", (width, height), (108, 52, 200, 255)), glow)

    def block(box, radius, top, bottom, depth=10):
        """Об'ємна плашка: тінь, товщина, градієнт і відблиск зверху."""
        x1, y1, x2, y2 = box
        shadow = Image.new("RGBA", img.size, (0, 0, 0, 0))
        ImageDraw.Draw(shadow).rounded_rectangle(
            (x1 + 6, y1 + depth + 8, x2 + 6, y2 + depth + 8), radius, fill=(8, 0, 30, 150))
        img.alpha_composite(shadow.filter(ImageFilter.GaussianBlur(10)))
        side = tuple(c // 2 for c in bottom)
        ImageDraw.Draw(img).rounded_rectangle((x1, y1 + depth, x2, y2 + depth), radius, fill=side)
        w, h = x2 - x1, y2 - y1
        ramp = Image.linear_gradient("L").resize((w, h))
        face = Image.composite(Image.new("RGBA", (w, h), bottom + (255,)),
                               Image.new("RGBA", (w, h), top + (255,)), ramp)
        mask = Image.new("L", (w, h), 0)
        ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), radius, fill=255)
        img.paste(face, (x1, y1), mask)
        ImageDraw.Draw(img).line((x1 + radius, y1 + 2, x2 - radius, y1 + 2), fill=light, width=2)

    def text3d(xy, text, size, fill=(255, 255, 255), anchor="mm", depth=5):
        d = ImageDraw.Draw(img)
        for i in range(depth, 0, -1):
            d.text((xy[0] + i, xy[1] + i), text, font=font(size, True),
                   fill=(40, 18, 105), anchor=anchor)
        d.text(xy, text, font=font(size, True), fill=fill, anchor=anchor)

    # кубок угорі
    d = ImageDraw.Draw(img)
    for dx, color in ((7, violet), (0, lilac)):
        d.arc((452 + dx, 62 + dx, 522 + dx, 136 + dx), 90, 270, fill=color, width=12)
        d.arc((558 + dx, 62 + dx, 628 + dx, 136 + dx), 270, 90, fill=color, width=12)
        d.pieslice((482 + dx, -10 + dx, 598 + dx, 170 + dx), 0, 180, fill=color)
        d.rectangle((530 + dx, 165 + dx, 550 + dx, 195 + dx), fill=color)
    block((472, 62, 608, 82), 8, light, lilac, 5)
    block((494, 192, 586, 214), 6, light, violet, 7)
    d = ImageDraw.Draw(img)
    d.text((540, 120), "★", font=font(52), fill=(55, 40, 160), anchor="mm")
    for x, y, size in ((470, 38, 30), (540, 30, 46), (610, 38, 30)):
        d.text((x, y), "★", font=font(size), fill=lilac, anchor="mm")

    text3d((540, 285), "МАТЧИ ДНЯ", 76, depth=7)
    d = ImageDraw.Draw(img)
    d.text((540, 350), f"{now:%d.%m.%Y}  •  время киевское", font=font(30),
           fill=light, anchor="mm")

    y, last = 385 + (height - 480 - rows) // 2, None
    for league, start, home, away in matches:
        if league != last:
            text3d((50, y + 30), league.upper(), 34, light, "lm", 3)
            y, last = y + 66, league
        block((40, y, width - 46, y + 74), 20, (100, 72, 190), (62, 40, 145))
        block((56, y + 10, 196, y + 62), 14, light, lilac, 5)
        d = ImageDraw.Draw(img)
        d.text((126, y + 36), f"{start:%H:%M}", font=font(32, True),
               fill=(40, 22, 110), anchor="mm")
        teams, size = f"{home} — {away}", 34
        while size > 18 and font(size, True).getlength(teams) > 770:
            size -= 2
        d.text((230, y + 37), teams, font=font(size, True), fill="white", anchor="lm")
        y += 92

    mark = emblem(620)
    mark.putalpha(mark.getchannel("A").point(lambda v: v // 8))
    img.alpha_composite(mark, ((width - 620) // 2, (height - 620) // 2))
    text3d((540, height - 45), "Футбол Навсегда  •  t.me/futlluck", 32, depth=3)
    out = io.BytesIO()
    img.convert("RGB").save(out, "JPEG", quality=93)
    return out.getvalue()


def extras(state, now):
    """Раз на день: добірка матчів (з 10:00) та опитування (з 12:00)."""
    today = f"{now:%Y-%m-%d}"
    need_digest = state.get("digest") != today and 10 <= now.hour < 22
    need_poll = state.get("poll") != today and 12 <= now.hour < 22
    if not (need_digest or need_poll):
        return
    matches, complete = todays_matches(now)
    if not matches and not complete:
        return  # спробуємо при наступному запуску
    if need_digest:
        if matches:
            footer = '👉 <a href="https://t.me/futlluck">Футбол Навсегда ⚽</a>'
            lines, last = ["📅 <b>Матчи дня</b> (время киевское)"], None
            for league, start, home, away in matches[:12]:
                if league != last:
                    lines.append(f"\n{LEAGUE_ICONS.get(league, '⚽')} <b>{league}</b>")
                    last = league
                lines.append(f"⏰ {start:%H:%M}  {html.escape(home)} — {html.escape(away)}")
            lines.append("\n" + footer)
            leagues = dict.fromkeys(m[0] for m in matches[:12])
            short = "\n".join(f"{LEAGUE_ICONS.get(name, '⚽')} {name}" for name in leagues)
            text, photo = "\n".join(lines), None
            try:
                photo = matches_image(matches[:12], now)
            except Exception as err:  # без картинки відправимо текстом
                print("Таблицю не намальовано:", err)
            if photo:
                send("sendPhoto", files={"photo": ("matches.jpg", photo)},
                     caption=f"📅 <b>Матчи дня</b>\n\n{short}\n\n"
                             f"🔥 Выбирай свой матч и не пропусти! 👀\n\n{footer}",
                     parse_mode="HTML")
            else:
                send("sendMessage", text=text, parse_mode="HTML")
        state["digest"] = today
    if need_poll:
        if matches:
            _, _, home, away = matches[0]
            question = f"⚽ Кто победит: {home} — {away}?"
            options = [f"🏠 {home}", "🤝 Ничья", f"✈️ {away}"]
        else:
            question, options = POLLS[now.toordinal() % len(POLLS)]
        send("sendPoll", question=question,
             options=json.dumps([{"text": o} for o in options], ensure_ascii=False))
        state["poll"] = today
    save_state(state)


# Голи по ходу матчу: тільки дані ESPN, без ШІ, тому вигадати рахунок чи автора нікому.
# Пости про матчі цих команд (щоб канал не засипало). Додавайте або прибирайте рядки.
TOP_TEAMS = {
    "Real Madrid": "Реал Мадрид", "Barcelona": "Барселона", "Atlético Madrid": "Атлетико",
    "Manchester City": "Манчестер Сити", "Manchester United": "Манчестер Юнайтед",
    "Liverpool": "Ливерпуль", "Arsenal": "Арсенал", "Chelsea": "Челси",
    "Tottenham Hotspur": "Тоттенхэм", "Bayern Munich": "Бавария",
    "Borussia Dortmund": "Боруссия Дортмунд", "Paris Saint-Germain": "ПСЖ",
    "Juventus": "Ювентус", "Internazionale": "Интер", "AC Milan": "Милан", "Napoli": "Наполи",
}
# інші клуби: лише назви російською
OTHER_CLUBS = {
    "AFC Bournemouth": "Борнмут", "Aston Villa": "Астон Вилла", "Brentford": "Брентфорд",
    "Brighton & Hove Albion": "Брайтон", "Coventry City": "Ковентри",
    "Crystal Palace": "Кристал Пэлас", "Everton": "Эвертон", "Fulham": "Фулхэм",
    "Hull City": "Халл Сити", "Ipswich Town": "Ипсвич", "Leeds United": "Лидс",
    "Newcastle United": "Ньюкасл", "Nottingham Forest": "Ноттингем Форест",
    "Sunderland": "Сандерленд", "Athletic Club": "Атлетик Бильбао", "Real Betis": "Бетис",
    "Real Sociedad": "Реал Сосьедад", "Villarreal": "Вильярреал", "Valencia": "Валенсия",
    "Sevilla": "Севилья", "Celta Vigo": "Сельта", "Osasuna": "Осасуна", "Getafe": "Хетафе",
    "Rayo Vallecano": "Райо Вальекано", "Alavés": "Алавес", "Espanyol": "Эспаньол",
    "Elche": "Эльче", "Levante": "Леванте", "Racing Santander": "Расинг",
    "Deportivo La Coruña": "Депортиво", "Málaga": "Малага", "Mallorca": "Мальорка",
    "Girona": "Жирона", "AS Roma": "Рома", "Lazio": "Лацио", "Atalanta": "Аталанта",
    "Fiorentina": "Фиорентина", "Bologna": "Болонья", "Torino": "Торино", "Udinese": "Удинезе",
    "Genoa": "Дженоа", "Como": "Комо", "Parma": "Парма", "Cagliari": "Кальяри",
    "Lecce": "Лечче", "Sassuolo": "Сассуоло", "Venezia": "Венеция", "Frosinone": "Фрозиноне",
    "Monza": "Монца", "Bayer Leverkusen": "Байер", "RB Leipzig": "РБ Лейпциг",
    "Eintracht Frankfurt": "Айнтрахт", "VfB Stuttgart": "Штутгарт",
    "VfL Wolfsburg": "Вольфсбург", "Borussia Mönchengladbach": "Боруссия Мёнхенгладбах",
    "SC Freiburg": "Фрайбург", "Werder Bremen": "Вердер", "TSG Hoffenheim": "Хоффенхайм",
    "Mainz": "Майнц", "FC Augsburg": "Аугсбург", "1. FC Union Berlin": "Унион Берлин",
    "1. FC Cologne": "Кёльн", "Hamburg SV": "Гамбург", "Schalke 04": "Шальке",
    "Marseille": "Марсель", "Lyon": "Лион", "AS Monaco": "Монако", "Lille": "Лилль",
    "Nice": "Ницца", "Lens": "Ланс", "Rennes": "Ренн", "Strasbourg": "Страсбур",
    "Benfica": "Бенфика", "FC Porto": "Порту", "Sporting CP": "Спортинг",
    "Ajax Amsterdam": "Аякс", "PSV Eindhoven": "ПСВ", "Feyenoord Rotterdam": "Фейеноорд",
    "Club Brugge": "Брюгге", "Celtic": "Селтик", "Rangers": "Рейнджерс",
    "Galatasaray": "Галатасарай", "Fenerbahce": "Фенербахче", "Shakhtar Donetsk": "Шахтёр",
    "Dynamo Kyiv": "Динамо Киев",
}


def club(name):
    return TOP_TEAMS.get(name) or OTHER_CLUBS.get(name) or name


def wiki_name(name):
    """Ім'я футболіста з російської Вікіпедії або None."""
    r = requests.get("https://en.wikipedia.org/w/api.php",
                     params={"action": "query", "format": "json", "titles": name,
                             "redirects": 1, "prop": "langlinks|description", "lllang": "ru"},
                     headers={"User-Agent": "FootballNewsBot/1.0 (https://t.me/futlluck)"},
                     timeout=20)
    r.raise_for_status()
    for page in r.json().get("query", {}).get("pages", {}).values():
        # опис захищає від тезки, який не є футболістом
        if "football" in page.get("description", "").lower() and page.get("langlinks"):
            title = re.sub(r"\s*\(.*\)", "", page["langlinks"][0]["*"])
            last, comma, first = title.partition(", ")
            return f"{first} {last}" if comma else title
    return None


def russian_name(state, name):
    """Вікіпедія, потім Gemini, інакше лишаємо як є."""
    cache = state.setdefault("names", {})
    if name in cache:
        return cache[name]
    result = None
    try:
        result = wiki_name(name)
        if not result and AI_KEY:
            out = ask_ai("Напиши имя футболиста по-русски, как принято в спортивных СМИ. "
                         f"Ответь только именем.\n\n{name}").strip(" .*\"\n")
            if re.fullmatch(r"[А-ЯЁа-яё' \-]{2,40}", out):
                result = out
    except Exception as err:
        print("Ім'я не перекладено:", name, err)
    if result:
        cache[name] = result
    return result or name


RECHECK = 90  # секунд: перед постом рахунок перевіряється ще раз (скасування після VAR)


def parse_match(league, event):
    comp = event["competitions"][0]
    sides = {c["homeAway"]: c for c in comp["competitors"]}
    status = event["status"]["type"]
    goals = []
    for d in comp.get("details", []):
        if not d.get("scoringPlay") or d.get("shootout"):
            continue
        players = d.get("athletesInvolved") or [{}]
        note = " (автогол)" if d.get("ownGoal") else " (пенальти)" if d.get("penaltyKick") else ""
        goals.append((d.get("clock", {}).get("displayValue", ""),
                      players[0].get("displayName", ""), note))
    return {
        "id": event["id"],
        "league": league,
        "teams": [sides[x]["team"]["displayName"] for x in ("home", "away")],
        "score": [int(sides[x]["score"]) for x in ("home", "away")],
        "live": status["state"] == "in",
        "finished": status["state"] == "post" and bool(status.get("completed")),
        "goals": goals,
    }


def top_matches(now):
    """Матчі топ-команд за вчора й сьогодні: {id: матч}."""
    found = {}
    dates = f"{now - timedelta(days=1):%Y%m%d}-{now:%Y%m%d}"
    for slug, league in LEAGUES:
        try:
            r = requests.get("https://site.api.espn.com/apis/site/v2/sports/soccer/"
                             f"{slug}/scoreboard", params={"dates": dates},
                             headers=UA, timeout=20)
            r.raise_for_status()
            for event in r.json().get("events", []):
                match = parse_match(league, event)
                if any(team in TOP_TEAMS for team in match["teams"]):
                    found[match["id"]] = match
        except Exception as err:
            print("Рахунок недоступний:", slug, err)
    return found


def complete(match):
    """Перевіряє наявність мінімально узгоджених даних про голи.

    Автори/хвилини можуть бути відсутні в ESPN, тому вони не блокують
    фінальний результат або оновлення рахунку.
    """
    return len(match.get("score", [])) == 2 and all(
        isinstance(value, int) and value >= 0 for value in match["score"])


def match_event(match, seen):
    """Що нового в матчі: гол/зміна рахунку, скасування або фінал."""
    score = match["score"]
    if not complete(match):
        return None
    if match["live"]:
        before = seen["score"] if seen else [0, 0]
        if score == before:
            return None
        # Будь-яка зміна рахунку публікується з актуальним рахунком.
        # Падіння хоча б одного показника означає скасування/корекцію.
        return "cancel" if any(a < b for a, b in zip(score, before)) else "goal"
    if match["finished"] and seen and not seen.get("final"):
        return "final"
    return None


def match_text(match, kind, names):
    head = {"goal": "⚽ <b>Гол!</b>", "cancel": "❌ <b>Гол отменён</b>",
            "final": "🏁 <b>Матч окончен</b>"}[kind]
    home, away = (html.escape(club(t)) for t in match["teams"])
    blocks = [head, f"<b>{home} {match['score'][0]}:{match['score'][1]} {away}</b>"]
    if match["goals"]:
        details = [f"{minute + ' ' if minute else ''}{html.escape(names.get(name, name) if name else 'Автор не вказаний')}{note}"
                   for minute, name, note in match["goals"]]
        blocks.append("\n".join(details))
    if kind != "final":
        blocks.append(f"⏱ Матч ещё идёт • {match['league']}")
    blocks.append('<a href="https://t.me/futlluck">Футбол Навсегда ⚽</a>')
    return "\n\n".join(blocks)


def live_scores(state, now):
    """Голи, скасовані голи та підсумки матчів топ-команд."""
    seen = state.setdefault("goals", {})
    matches = top_matches(now)
    news = []
    for match in matches.values():
        kind = match_event(match, seen.get(match["id"]))
        if kind:
            news.append((kind, match))
        elif match["live"] and match["score"] == [0, 0]:
            seen.setdefault(match["id"], {"score": [0, 0], "final": False})
    if not news:
        return
    time.sleep(RECHECK)
    again = top_matches(now)
    for kind, match in news:
        fresh = again.get(match["id"])
        if not fresh or fresh["score"] != match["score"]:
            continue  # рахунок змінився, розберемося наступного разу
        if kind == "final" and not fresh["finished"]:
            continue
        names = {name: russian_name(state, name) for _, name, _ in fresh["goals"] if name}
        send("sendMessage", text=match_text(fresh, kind, names), parse_mode="HTML",
             link_preview_options=json.dumps({"is_disabled": True}))
        seen[match["id"]] = {"score": fresh["score"], "final": kind == "final"}
        save_state(state)


def save_state(state):
    """Атомарний запис стану з резервною копією попередньої версії."""
    tmp = STATE.with_suffix(".tmp")
    backup = STATE.with_suffix(".bak")
    payload = json.dumps(state, ensure_ascii=False)
    tmp.write_text(payload, "utf-8")
    previous = None
    if STATE.exists():
        try:
            previous = STATE.read_text("utf-8")
            json.loads(previous)
        except (OSError, ValueError, UnicodeError):
            previous = None
    tmp.replace(STATE)
    # На першому збереженні резервуємо щойно записаний валідний стан.
    backup.write_text(previous if previous is not None else payload, "utf-8")


def load_state():
    """Читає стан; за пошкодження основного файлу відновлює .bak."""
    if not STATE.exists():
        return {"ids": [], "titles": []}
    try:
        data = json.loads(STATE.read_text("utf-8"))
        if not isinstance(data, dict):
            raise ValueError("корінь state.json не є об'єктом")
    except (OSError, ValueError, UnicodeError) as err:
        backup = STATE.with_suffix(".bak")
        try:
            data = json.loads(backup.read_text("utf-8"))
            if not isinstance(data, dict):
                raise ValueError("резервний файл має неправильний формат")
            print("Увага: state.json пошкоджений, відновлено state.bak:", err)
            return data
        except (OSError, ValueError, UnicodeError):
            print("Увага: стан пошкоджений, починаємо з порожнього:", err)
            return {"ids": [], "titles": []}
    data.setdefault("ids", [])
    data.setdefault("titles", [])
    return data


def run_once():
    first = not STATE.exists()
    state = load_state()
    # без ключа посты из тг не берём, чтобы не копировать их дословно
    sources = [(from_telegram, c) for c in TG_CHANNELS if AI_KEY] + [(from_rss, u) for u in RSS_FEEDS]
    sent = failed = 0
    fails = state.setdefault("fails", {})
    now = datetime.now(TZ)
    today = now.strftime("%Y-%m-%d")
    night = now.hour >= NIGHT_FROM or now.hour < NIGHT_TO
    if state.get("day") != today:
        state.update(day=today, count=0)
    big = today in BIG_DAYS
    limit = PER_BIG_DAY if big else PER_DAY
    gap = BIG_GAP if big else GAP
    if not first:
        try:
            live_scores(state, now)
        except Exception as err:
            print("Голи не відправлено:", str(err).replace(BOT_TOKEN, "***"))
    for reader, source in sources:
        try:
            items = list(reader(source))
        except Exception as err:
            print("Источник недоступен:", source, err)
            continue
        for item in reversed(items):  # сначала свежие
            if item["id"] in state["ids"]:
                continue
            title = item["title"]
            old = item.get("date") and time.time() - item["date"] > MAX_AGE
            if old or is_live_update(title):
                state["ids"].append(item["id"])
                continue
            duplicate = any(is_duplicate(title, t) for t in state["titles"])
            skipped = False
            if not first and not duplicate:
                urgent = bool(URGENT.search(f'{title}\n{item["text"].lower()}'))
                cap = limit + (EXTRA_URGENT if urgent else 0)
                too_soon = time.time() - state.get("last", 0) < gap
                quiet = night and not (urgent or big)
                if sent or failed >= MAX_FAILS or quiet or state["count"] >= cap or (too_soon and not urgent):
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
                        save_state(saved)
                    else:
                        skipped = True  # реклама тощо: не заважає схожим новинам
                    time.sleep(5)
                except Exception as err:
                    print("Не отправлено:", item["link"],
                          str(err).replace(BOT_TOKEN, "***"))
                    failed += 1
                    # мережа чи ліміт запитів: спробуємо пізніше, без обмеження
                    if isinstance(err, requests.RequestException):
                        continue
                    fails[item["id"]] = fails.get(item["id"], 0) + 1
                    if fails[item["id"]] < MAX_FAILS:
                        continue
            fails.pop(item["id"], None)
            state["ids"].append(item["id"])
            if not skipped:
                state["titles"].append(title)
    try:
        extras(state, now)
    except Exception as err:
        print("Рубрика не відправлена:", str(err).replace(BOT_TOKEN, "***"))
    state.update(ids=state["ids"][-2000:], titles=state["titles"][-300:],
                 fails=dict(list(fails.items())[-200:]),
                 goals=dict(list(state.get("goals", {}).items())[-100:]),
                 names=dict(list(state.get("names", {}).items())[-1000:]))
    save_state(state)
    print("Опубликовано:", sent)


def check():
    """Перевіряє всі джерела й ключі. Нічого не публікує і не міняє state.json."""
    bad = []

    def step(name, func):
        try:
            print("✅", name, "-", func(), flush=True)
        except Exception as err:
            bad.append(name)
            print("❌", name, "-", str(err).replace(BOT_TOKEN, "***")[:300], flush=True)

    def source(reader, arg):
        items = list(reader(arg))
        if not items:
            raise RuntimeError("новин не знайдено")
        last = items[-1]
        if not last["photo"] and not last.get("video"):
            last["photo"] = og_image(last["link"])
        photo = "є" if last["photo"] or last.get("video") else "НЕМАЄ"
        dated = "є" if last["date"] else "НЕМАЄ"
        return f"{len(items)} новин; фото {photo}; дата {dated}; {last['title'][:80]}"

    def schedule():
        found, complete = todays_matches(datetime.now(TZ))
        if not complete:
            raise RuntimeError("не всі ліги відповіли")
        return f"матчів сьогодні попереду: {len(found)}"

    def scores():
        matches = top_matches(datetime.now(TZ))
        played = [m for m in matches.values() if sum(m["score"])]
        broken = [m["teams"] for m in played if not complete(m)]
        if broken:
            raise RuntimeError(f"голи не сходяться з рахунком: {broken[:3]}")
        for m in played[-2:]:
            names = {name: russian_name({}, name) for _, name, _ in m["goals"]}
            print(match_text(m, "final", names))
        return f"матчів топ-клубів: {len(matches)}, з голами: {len(played)}"

    def wikipedia():
        name = wiki_name("John McGinn")
        if not name:
            raise RuntimeError("ім'я не знайдено")
        return name

    def commons():
        r = requests.get("https://commons.wikimedia.org/w/api.php",
                         params={"action": "query", "format": "json", "list": "search",
                                 "srsearch": "Mohamed Salah", "srnamespace": 6},
                         headers={"User-Agent": "FootballNewsBot/1.0 (https://t.me/futlluck)"},
                         timeout=30)
        r.raise_for_status()
        return f"знайдено файлів: {len(r.json()['query']['search'])}"

    def sample_post():
        item = list(from_rss(RSS_FEEDS[0]))[-1]
        title, body = rewrite(item)
        if title == "SKIP":
            return f"ШІ пропустив новину: {item['title'][:80]}"
        print(f"--- ОРИГІНАЛ: {item['title']}\n{item['text']}\n--- ПОСТ:")
        print(build_caption(title, body))
        return "пост складено (порівняйте з оригіналом)"

    def watermark():
        item = [i for i in from_rss(RSS_FEEDS[0]) if i["photo"]][-1]
        image = requests.get(item["photo"], headers=UA, timeout=60)
        image.raise_for_status()
        found = has_watermark(image.content)
        return f"чужий водяний знак: {'є' if found else 'немає'} ({item['photo']})"

    def telegram():
        api = f"https://api.telegram.org/bot{BOT_TOKEN}"
        me = requests.get(f"{api}/getMe", timeout=20).json()
        if not me.get("ok"):
            raise RuntimeError(f"BOT_TOKEN: {me.get('description')}")
        member = requests.get(f"{api}/getChatMember", timeout=20,
                              params={"chat_id": CHANNEL_ID,
                                      "user_id": me["result"]["id"]}).json()
        rights = member.get("result", {})
        if not (rights.get("status") == "administrator" and rights.get("can_post_messages")):
            raise RuntimeError(f"бот не може постити: {member.get('description') or rights}")
        return f"@{me['result']['username']} може постити"

    def pictures():
        now = datetime.now(TZ)
        table = matches_image([("АПЛ", now, "Арсенал", "Челси")], now)
        if add_watermark(table) == table:
            raise RuntimeError("водяний знак не додається")
        return "таблиця матчів і емблема малюються"

    step("Telegram: бот і права", telegram)
    for channel in TG_CHANNELS:
        step(f"Канал {channel}", lambda c=channel: source(from_telegram, c))
    for url in RSS_FEEDS:
        step(f"RSS {url.split('/')[2]}", lambda u=url: source(from_rss, u))
    step("ESPN: розклад", schedule)
    step("ESPN: рахунки й автори голів", scores)
    step("Вікіпедія: імена", wikipedia)
    step("Wikimedia: фото", commons)
    step("Картинки", pictures)
    if AI_KEY:
        step("Gemini: пробний пост", sample_post)
        step("Gemini: водяні знаки", watermark)
    else:
        bad.append("GEMINI_API_KEY")
        print("❌ GEMINI_API_KEY не задано: тг-канали не читаються")
    print("УСЕ ПРАЦЮЄ" if not bad else f"ПРОБЛЕМИ: {', '.join(bad)}")
    return not bad


if __name__ == "__main__":
    if os.getenv("CHECK"):
        sys.exit(0 if check() else 1)
    elif os.getenv("ONCE"):  # для GitHub Actions: один прохід і вихід
        run_once()
    else:
        while True:
            try:
                run_once()
            except Exception as err:  # один збій не має зупиняти бота
                print("Збій:", str(err).replace(BOT_TOKEN, "***"))
            time.sleep(INTERVAL)
