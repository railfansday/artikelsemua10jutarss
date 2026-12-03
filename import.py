import os
import re
import html
import hashlib
import json
import math
import time
import sqlite3
import threading
import feedparser
import requests
import random
import shutil
import glob
from collections import Counter, defaultdict
from urllib.parse import urljoin, urlparse, urlunparse
from xml.sax.saxutils import escape as xml_escape
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime, parsedate_to_datetime

# --- KONFIGURASI PATH & DOMAIN OTOMATIS ---
DB_PATH = "database.sqlite"
RSS_FILE = "rss_list.txt"
KEYWORDS_FILE = "keywords.txt"
OUTPUT_DIR = "."
ARTIKEL_DIR = "artikel"
ITEMS_PER_PAGE = 200
MAX_DB_ARTICLES = 10000
DEFAULT_BATCH_SIZE = int(os.environ.get("BATCH_SIZE", "500"))
MAX_RUNTIME_MINUTES = int(os.environ.get("MAX_RUNTIME_MINUTES", "320"))
SCRAPE_RESERVE_MINUTES = int(os.environ.get("SCRAPE_RESERVE_MINUTES", "20"))
MIN_PUBLISH_DATE = os.environ.get("MIN_PUBLISH_DATE", "2026-11-01").strip()
MAX_ARTICLE_AGE_HOURS = float(os.environ.get("MAX_ARTICLE_AGE_HOURS", str(5 / 60)))
DEFAULT_PLACEHOLDER_IMG = "https://via.placeholder.com/350x180/2563eb/ffffff?text=Global+News+Desk"

DB_LOCK = threading.Lock()

SITE_URL = os.environ.get("SITE_URL", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("FIREBASE_PROJECT_ID", "").strip()
GH_REPO = os.environ.get("GITHUB_REPOSITORY", "")
GL_PROJECT_URL = os.environ.get("CI_PROJECT_URL", "")
GL_PAGES_URL = os.environ.get("CI_PAGES_URL", "")
GL_NS = os.environ.get("CI_PROJECT_NAMESPACE", "")
GL_PROJ = os.environ.get("CI_PROJECT_NAME", "")

if SITE_URL:
    BASE_URL = SITE_URL.rstrip("/")
elif FIREBASE_PROJECT_ID:
    BASE_URL = f"https://{FIREBASE_PROJECT_ID}.web.app"
elif "/" in GH_REPO:
    gh_owner, gh_name = GH_REPO.split("/", 1)
    if gh_name.lower() == f"{gh_owner.lower()}.github.io":
        BASE_URL = f"https://{gh_name.lower()}"
    else:
        BASE_URL = f"https://{gh_owner.lower()}.github.io/{gh_name}"
elif GL_PAGES_URL:
    BASE_URL = GL_PAGES_URL.rstrip("/")
elif GL_NS and GL_PROJ:
    BASE_URL = f"https://{GL_NS.lower()}.gitlab.io/{GL_PROJ}"
else:
    BASE_URL = "https://artikelsemua45.web.app"

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36'
}

EN_SYNONYMS = {
    r'\bannounced\b': ['unveiled', 'revealed', 'declared', 'confirmed'],
    r'\bannounces\b': ['unveils', 'reveals', 'introduces', 'confirms'],
    r'\bsaid\b': ['stated', 'noted', 'remarked', 'mentioned'],
    r'\bsays\b': ['states', 'notes', 'indicates', 'claims'],
    r'\bnew\b': ['latest', 'upcoming', 'newly introduced', 'fresh'],
    r'\bbig\b': ['major', 'significant', 'massive', 'substantial'],
    r'\bissue\b': ['problem', 'concern', 'glitch', 'matter'],
    r'\bissues\b': ['problems', 'concerns', 'complications', 'challenges'],
    r'\busers\b': ['customers', 'consumers', 'owners', 'people'],
    r'\bcompany\b': ['firm', 'tech giant', 'organization', 'manufacturer'],
    r'\blaunched\b': ['rolled out', 'introduced', 'released', 'debuted'],
    r'\blaunches\b': ['rolls out', 'introduces', 'releases', 'debuts'],
    r'\bplan\b': ['strategy', 'initiative', 'proposal', 'blueprint'],
    r'\bplans\b': ['aims', 'intends', 'prepares', 'looks'],
    r'\bshowed\b': ['demonstrated', 'indicated', 'highlighted', 'revealed'],
    r'\bshows\b': ['demonstrates', 'indicates', 'highlights', 'reveals'],
    r'\bupdate\b': ['upgrade', 'revision', 'enhancement', 'patch'],
    r'\bimportant\b': ['crucial', 'key', 'notable', 'vital'],
    r'\bquickly\b': ['rapidly', 'swiftly', 'promptly'],
    r'\bcurrently\b': ['presently', 'at the moment', 'right now']
}

CATEGORY_RULES = {
    "AI & Tech": ["ai", "openai", "claude", "gemini", "llm", "chatgpt", "robot", "software", "cloud", "google", "microsoft", "meta", "anthropic"],
    "Hardware & Chips": ["nvidia", "amd", "intel", "chip", "gpu", "cpu", "semiconductor", "tsmc", "processor", "laptop", "gaming"],
    "EV & Auto": ["ev", "electric", "tesla", "byd", "car", "suv", "vehicle", "battery", "autonomous", "waymo", "cybertruck", "motor"],
    "Gadgets": ["apple", "iphone", "android", "samsung", "pixel", "phone", "smartphone", "camera", "watch", "ipad", "macbook"],
    "Business & Policy": ["trump", "senate", "law", "investigation", "china", "tariff", "billion", "million", "ceo", "stock", "market", "sec", "trade"]
}

STOP_WORDS = {
    'the', 'and', 'for', 'with', 'that', 'this', 'from', 'its', 'are', 'was',
    'latest', 'update', 'report', 'news', 'breaking', 'new', 'how', 'why',
    'what', 'when', 'who', 'will', 'can', 'has', 'have', 'had', 'not', 'but',
    'out', 'about', 'into', 'over', 'after', 'more', 'your', 'you', 'all'
}

ADSTERRA_CODE = """
<div style="text-align:center; margin:20px 0;">
    <script type="text/javascript">
        atOptions = {
            'key' : 'f9e40eb3b3cd05f1038aac7b36b33ad2',
            'format' : 'iframe',
            'height' : 90,
            'width' : 728,
            'params' : {}
        };
    </script>
    <script type="text/javascript" src="https://upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"></script>
</div>
"""

def create_slug(title, artikel_id):
    clean = re.sub(r'[^a-zA-Z0-9\s-]', '', str(title)).lower()
    slug = re.sub(r'[\s-]+', '-', clean).strip('-')
    if not slug:
        slug = "news-article"
    return f"{slug[:65]}-{artikel_id}.html"

def get_article_rel_url(title, artikel_id):
    return f"{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"

def get_article_abs_url(title, artikel_id):
    return f"{BASE_URL}/{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"

def get_category_filename(category_name):
    slug = re.sub(r'[^a-z0-9]+', '-', str(category_name).lower()).strip('-')
    return f"category-{slug or 'general'}.html"

def apply_synonym_spin(text):
    for pattern, replacements in EN_SYNONYMS.items():
        if re.search(pattern, text, flags=re.IGNORECASE):
            if random.random() < 0.6:
                rep = random.choice(replacements)
                def replace_match(match):
                    word = match.group(0)
                    if word.istitle():
                        return rep.capitalize()
                    elif word.isupper():
                        return rep.upper()
                    return rep
                text = re.sub(pattern, replace_match, text, count=1, flags=re.IGNORECASE)
    return text

def paraphrase_title(title):
    if not title or title == 'Tanpa Judul':
        return title
    spun_title = apply_synonym_spin(title.strip())
    prefixes = ["Latest Update: ", "Tech Report: ", "Industry News: ", "Breaking: "]
    if random.random() < 0.30 and not any(spun_title.startswith(p) for p in prefixes):
        spun_title = random.choice(prefixes) + spun_title
    return spun_title

def local_paraphrase(text_html):
    if not text_html:
        return text_html
    try:
        soup = BeautifulSoup(text_html, 'html.parser')
        paragraphs = soup.find_all('p')
        transition_phrases = [
            "According to recent reports, ",
            "Sources indicate that ",
            "In a recent development, ",
            "Industry observers note that ",
            "It has been revealed that ",
            "Recent findings suggest that "
        ]
        new_paragraphs = []
        for p in paragraphs:
            text = p.get_text().strip()
            if not text:
                continue
            text = apply_synonym_spin(text)
            sentences = [s.strip() for s in re.split(r'(?<=[.!?])\s+', text) if s.strip()]
            if sentences and len(sentences) > 1 and random.random() < 0.55:
                first_sent = sentences[0]
                if not first_sent.startswith(tuple(transition_phrases)):
                    if len(first_sent) > 1 and not first_sent[:2].isupper():
                        first_sent = first_sent[0].lower() + first_sent[1:]
                    sentences[0] = random.choice(transition_phrases) + first_sent
            modified_text = ' '.join(sentences)
            if not modified_text.endswith(('.', '!', '?')):
                modified_text += '.'
            new_paragraphs.append(f"<p>{modified_text}</p>")
        return "\n".join(new_paragraphs) if new_paragraphs else text_html
    except Exception:
        return text_html

def detect_category(title):
    title_lower = str(title).lower()
    for category, keywords in CATEGORY_RULES.items():
        if any(re.search(r'\b' + re.escape(kw) + r'\b', title_lower) for kw in keywords):
            return category
    return "General"

def detect_sentiment(title):
    title_lower = str(title).lower()
    positive_words = ['surge', 'jump', 'gain', 'growth', 'boost', 'success', 'win', 'positive', 'rise']
    warning_words = ['risk', 'threat', 'attack', 'crash', 'drop', 'warning', 'decline', 'vulnerability', 'lawsuit', 'issue']
    if any(w in title_lower for w in positive_words):
        return "📈 Bullish"
    elif any(w in title_lower for w in warning_words):
        return "⚠️ Warning"
    return "⚖️ Neutral"

def extract_source_domain(url):
    try:
        netloc = urlparse(str(url)).netloc.lower()
        netloc = re.sub(r'^www\.', '', netloc)
        parts = netloc.split('.')
        if len(parts) >= 2:
            name = parts[-2]
            special_names = {
                'theverge': 'The Verge', 'techcrunch': 'TechCrunch',
                'arstechnica': 'Ars Technica', 'engadget': 'Engadget',
                'wired': 'WIRED', 'cnbc': 'CNBC', 'bbc': 'BBC News',
                'cnn': 'CNN', 'nytimes': 'NY Times', 'reuters': 'Reuters',
                'bloomberg': 'Bloomberg', 'huggingface': 'Hugging Face',
                'spring': 'PsyBlog', 'delish': 'Delish'
            }
            return special_names.get(name, name.capitalize())
        return netloc or "News Source"
    except Exception:
        return "News Source"

def calculate_read_time(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        for script in soup(["script", "style"]):
            script.decompose()
        plain = soup.get_text(" ", strip=True)
        words = plain.split()
        word_count = len(words)
        sentence_count = max(1, len(re.findall(r'[.!?]+', plain)))
        minutes = max(1, round(word_count / 200))
        return minutes, word_count, sentence_count
    except Exception:
        return 1, 150, 8

def get_depth_tier(word_count):
    if word_count < 150:
        return "⚡ Quick Read"
    elif word_count < 500:
        return "📖 Standard"
    return "📚 Deep Dive"

def generate_tldr(html_content):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        paragraphs = body_div.find_all('p') if body_div else soup.find_all('p')
        valid_sents = []
        for p in paragraphs:
            txt = p.get_text().strip()
            if len(txt) > 50 and "read original article" not in txt.lower():
                sents = [s.strip() for s in re.split(r'(?<=[.!?])\s+', txt) if len(s.strip()) > 35]
                if sents:
                    valid_sents.append(sents[0])
            if len(valid_sents) >= 3:
                break
        if len(valid_sents) < 2:
            return ""
        bullets = "".join([f"<li style='margin-bottom:6px;'>{s}</li>" for s in valid_sents[:3]])
        return f"""
        <div class="tldr-box" style="background: rgba(37, 99, 235, 0.08); border-left: 4px solid #2563eb; padding: 14px 18px; border-radius: 8px; margin: 18px 0;">
            <div style="font-weight: 700; margin-bottom: 8px; color: #2563eb; font-size: 14px;">💡 Key Takeaways</div>
            <ul style="margin: 0; padding-left: 18px; font-size: 14px; line-height: 1.6;">{bullets}</ul>
        </div>
        """
    except Exception:
        return ""

def generate_table_of_contents(html_content, artikel_id, is_standalone=False):
    try:
        soup = BeautifulSoup(html_content, 'html.parser')
        body_div = soup.find('div', class_='article-body')
        if not body_div:
            return html_content
        paragraphs = [p for p in body_div.find_all('p') if "read original article" not in p.get_text().lower()]
        if len(paragraphs) < 5:
            return html_content
        mid_idx = len(paragraphs) // 2
        paragraphs[0]['id'] = f"sec-start-{artikel_id}"
        paragraphs[mid_idx]['id'] = f"sec-mid-{artikel_id}"
        paragraphs[-1]['id'] = f"sec-end-{artikel_id}"
        onclick_attr = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-start-{artikel_id}\')"'
        onclick_mid = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-mid-{artikel_id}\')"'
        onclick_end = "" if is_standalone else f'onclick="jumpToSection(event, \'sec-end-{artikel_id}\')"'
        toc_html = f"""
        <div style="display:flex; flex-wrap:wrap; align-items:center; gap:8px; margin:12px 0 18px 0; padding:10px 14px; border:1px solid var(--border, #e2e8f0); border-radius:8px; font-size:13px;">
            <strong style="color:var(--text-muted, #64748b);">📑 Quick Jump:</strong>
            <a href="#sec-start-{artikel_id}" {onclick_attr} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">1. Overview</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-mid-{artikel_id}" {onclick_mid} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">2. Key Details</a>
            <span style="color:var(--text-muted, #64748b);">•</span>
            <a href="#sec-end-{artikel_id}" {onclick_end} style="color:var(--primary, #2563eb); text-decoration:none; font-weight:600;">3. Closing Notes</a>
        </div>
        """
        return toc_html + str(soup)
    except Exception:
        return html_content

def extract_trending_topics(chunk, top_n=10):
    word_counts = Counter()
    for row in chunk:
        words = re.findall(r'\b[A-Za-z]{4,}\b', str(row[1]))
        for w in words:
            wl = w.lower()
            if wl not in STOP_WORDS:
                word_counts[w.capitalize()] += 1
    top_words = [word for word, count in word_counts.most_common(top_n) if count >= 2]
    if not top_words:
        return ""
    tags_html = "".join([
        f'<button class="trend-tag" onclick="searchTopic(\'{w.lower()}\')">🔥 #{w}</button>'
        for w in top_words
    ])
    return f"""
    <div class="trending-bar">
        <span style="font-size:12px; font-weight:700; color:var(--text-muted); margin-right:4px;">POPULAR TAGS:</span>
        {tags_html}
    </div>
    """

def generate_breaking_ticker(chunk, limit=6):
    latest = sorted(chunk, key=lambda x: x[0], reverse=True)[:limit]
    if not latest:
        return ""
    links = "".join([
        f'<a class="ticker-item" href="{get_article_rel_url(row[1], row[0])}" style="text-decoration:none;">⚡ #{row[0]} {row[1]}</a>'
        for row in latest
    ])
    return f"""
    <div class="ticker-wrap">
        <div class="ticker-label">BREAKING</div>
        <div class="ticker-scroll">
            <div class="ticker-track">{links}{links}</div>
        </div>
    </div>
    """

def build_related_index(rows):
    row_titles = {}
    row_words = {}
    inverted = defaultdict(list)
    for row in rows:
        r_id, r_judul = row[0], row[1]
        words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(r_judul).lower()) if w not in STOP_WORDS}
        row_titles[r_id] = r_judul
        row_words[r_id] = words
        for w in words:
            inverted[w].append(r_id)
    return row_titles, row_words, inverted

def get_related_articles_links(current_id, current_title, all_rows, limit=4, is_inside_subdir=True, related_index=None):
    if related_index is None:
        related_index = build_related_index(all_rows)
    row_titles, row_words, inverted = related_index
    current_words = row_words.get(current_id)
    if current_words is None:
        current_words = {w for w in re.findall(r'\b[a-z]{3,}\b', str(current_title).lower()) if w not in STOP_WORDS}
    overlap_counts = Counter()
    for w in current_words:
        for cand_id in inverted.get(w, ()):
            if cand_id != current_id:
                overlap_counts[cand_id] += 1
    if overlap_counts:
        top_ids = [cid for cid, _ in sorted(overlap_counts.items(), key=lambda x: (x[1], x[0]), reverse=True)[:limit]]
    else:
        top_ids = [r[0] for r in all_rows if r[0] != current_id][:limit]
    if not top_ids:
        return ""
    items_html = ""
    for r_id in top_ids:
        r_judul = row_titles.get(r_id, "")
        slug_href = create_slug(r_judul, r_id) if is_inside_subdir else get_article_rel_url(r_judul, r_id)
        items_html += f"""
        <a href="{slug_href}" style="display:block; width:100%; box-sizing:border-box; text-align:left; text-decoration:none; background:transparent; border:1px solid var(--border, #e2e8f0); padding:10px 14px; border-radius:8px; margin-bottom:8px; color:var(--text-main, #1e293b); font-size:14px; font-weight:600; transition:0.2s;">
            📰 #{r_id}. {r_judul}
        </a>
        """
    return f"""
    <div style="margin-top: 28px; padding-top: 18px; border-top: 1px dashed var(--border, #e2e8f0);">
        <h3 style="font-size: 16px; margin: 0 0 12px 0; color: var(--text-main, #1e293b);">🔗 Related Articles</h3>
        {items_html}
    </div>
    """

def generate_news_schema(chunk, page_url):
    item_list = []
    for idx, item in enumerate(chunk[:20], 1):
        artikel_id, judul, _, gambar, tanggal_publish, _, _ = item
        entry = {
            "@type": "ListItem",
            "position": idx,
            "item": {
                "@type": "NewsArticle",
                "headline": judul[:110],
                "url": get_article_abs_url(judul, artikel_id),
                "datePublished": tanggal_publish or datetime.now().isoformat(),
                "dateModified": tanggal_publish or datetime.now().isoformat(),
                "author": {"@type": "Person", "name": "Global News Desk Editor"},
                "publisher": {
                    "@type": "NewsMediaOrganization",
                    "name": "Global News Desk",
                    "logo": {"@type": "ImageObject", "url": f"{BASE_URL}/favicon.ico"}
                },
                "image": validate_image_url(gambar)
            }
        }
        item_list.append(entry)
    breadcrumb = {
        "@context": "https://schema.org",
        "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "Home", "item": f"{BASE_URL}/"},
            {"@type": "ListItem", "position": 2, "name": "Catalog", "item": page_url}
        ]
    }
    itemListSchema = {
        "@context": "https://schema.org",
        "@type": "ItemList",
        "itemListElement": item_list
    }
    return f'<script type="application/ld+json">{json.dumps(itemListSchema, ensure_ascii=False)}</script>\n<script type="application/ld+json">{json.dumps(breadcrumb, ensure_ascii=False)}</script>'

def generate_json_api_export(rows):
    api_dir = os.path.join(OUTPUT_DIR, "api")
    os.makedirs(api_dir, exist_ok=True)
    api_data = []
    for row in rows:
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = row
        soup = BeautifulSoup(konten, 'html.parser')
        plain_text = soup.get_text(" ", strip=True)
        api_data.append({
            "id": artikel_id,
            "title": judul,
            "url": get_article_abs_url(judul, artikel_id),
            "source_link": link,
            "image": validate_image_url(gambar),
            "category": detect_category(judul),
            "sentiment": detect_sentiment(judul),
            "source": extract_source_domain(link),
            "published": tanggal_publish,
            "snippet": plain_text[:200]
        })
    with open(os.path.join(api_dir, "articles.json"), "w", encoding="utf-8") as f:
        json.dump(api_data, f, indent=2, ensure_ascii=False)

def generate_rss_feeds_per_category(rows):
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    now_rfc = format_datetime(datetime.now())
    latest_rows = sorted(rows, key=lambda x: x[0], reverse=True)[:30]
    items_xml = []
    for row in latest_rows:
        artikel_id, judul, konten, _, _, _, _ = row
        soup = BeautifulSoup(konten, 'html.parser')
        desc = soup.get_text(" ", strip=True)[:280]
        safe_title = judul.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        safe_desc = desc.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        item_url = get_article_abs_url(judul, artikel_id)
        items_xml.append(f"""
        <item>
            <title>{safe_title}</title>
            <link>{item_url}</link>
            <guid>{item_url}</guid>
            <description>{safe_desc}...</description>
        </item>""")

    main_rss = f"""<?xml version="1.0" encoding="UTF-8" ?>
<rss version="2.0">
<channel>
    <title>Portal Berita Interaktif - Latest News Feed</title>
    <link>{BASE_URL}/</link>
    <description>Daily curated technology, automotive, and business news.</description>
    <lastBuildDate>{now_rfc}</lastBuildDate>
    {''.join(items_xml)}
</channel>
</rss>"""
    with open(os.path.join(OUTPUT_DIR, "feed.xml"), "w", encoding="utf-8") as f:
        f.write(main_rss)

def init_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("PRAGMA journal_mode=WAL;")
    cursor.execute("PRAGMA synchronous=NORMAL;")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS artikel (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            link TEXT UNIQUE,
            judul TEXT,
            konten TEXT,
            gambar TEXT,
            tanggal_publish TEXT,
            tanggal_update TEXT
        )
    """)
    cursor.execute(f"DELETE FROM artikel WHERE id NOT IN (SELECT id FROM artikel ORDER BY id DESC LIMIT {MAX_DB_ARTICLES})")
    conn.commit()
    cursor.execute("PRAGMA table_info(artikel)")
    columns = [col[1] for col in cursor.fetchall()]
    if 'gambar' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN gambar TEXT")
    if 'tanggal_publish' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_publish TEXT")
    if 'tanggal_update' not in columns:
        cursor.execute("ALTER TABLE artikel ADD COLUMN tanggal_update TEXT")
    conn.commit()
    conn.close()

def enforce_sqlite_size_limit(db_path=DB_PATH, max_mb=45):
    if not os.path.exists(db_path):
        return 0
    max_bytes = int(max_mb) * 1024 * 1024
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")
        conn.execute("PRAGMA journal_mode=DELETE;")
        conn.execute("VACUUM;")
        conn.close()
        while os.path.exists(db_path) and os.path.getsize(db_path) > max_bytes:
            conn = sqlite3.connect(db_path, timeout=30)
            cur = conn.cursor()
            cur.execute("SELECT COUNT(*) FROM artikel")
            total = int(cur.fetchone()[0])
            if total <= 200:
                conn.close()
                break
            delete_count = max(100, total // 6)
            cur.execute("DELETE FROM artikel WHERE id IN (SELECT id FROM artikel ORDER BY id ASC LIMIT ?)", (delete_count,))
            conn.commit()
            conn.execute("VACUUM;")
            conn.close()
        return os.path.getsize(db_path) if os.path.exists(db_path) else 0
    except Exception:
        return 0

def export_backend_reports(total_baru, total_duplikat):
    try:
        backup_path = os.path.join(OUTPUT_DIR, "database_backup.sqlite")
        if os.path.exists(backup_path):
            os.remove(backup_path)
        db_bytes = enforce_sqlite_size_limit(DB_PATH, max_mb=45)
        report = {
            "lastBuild": datetime.now().isoformat(),
            "totalNewArticles": total_baru,
            "totalDuplicates": total_duplikat,
            "totalDatabaseArticles": count_database_articles(DB_PATH),
            "databaseSizeMB": round(db_bytes / (1024 * 1024), 2) if db_bytes else 0,
            "status": "Success"
        }
        with open(os.path.join(OUTPUT_DIR, "scrape_report.json"), "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
    except Exception:
        pass

def fetch_feed_safely(feed_url, timeout=12):
    try:
        resp = requests.get(feed_url, headers=HEADERS, timeout=timeout)
        if resp.status_code != 200 or not resp.content:
            return None
        return feedparser.parse(resp.content)
    except Exception:
        return None

def extract_full_content(url):
    try:
        response = requests.get(url, headers=HEADERS, timeout=10)
        if response.status_code != 200:
            return None, None, None
        soup = BeautifulSoup(response.text, 'html.parser')
        image_url = None
        og_image = soup.find('meta', property='og:image') or soup.find('meta', attrs={'name': 'og:image'})
        if og_image and og_image.get('content'):
            image_url = og_image['content']
        image_url = validate_image_url(image_url)
        tanggal = None
        for meta_prop in ['article:published_time', 'article:modified_time', 'datePublished', 'date']:
            meta = soup.find('meta', property=meta_prop) or soup.find('meta', attrs={'name': meta_prop})
            if meta and meta.get('content'):
                tanggal = meta['content']
                break
        for element in soup(["script", "style", "nav", "footer", "header", "aside"]):
            element.decompose()
        content_container = soup.find('article') or soup.find('div', class_=re.compile('content|post|article|body|entry', re.I))
        paragraphs = []
        if content_container:
            paragraphs = content_container.find_all(['p', 'h2', 'h3', 'li'])
        if not paragraphs:
            paragraphs = soup.find_all('p')
        full_text = []
        for p in paragraphs:
            text = p.get_text().strip()
            if len(text) > 30 and not any(x in text.lower() for x in ['cookie', 'privacy policy', 'subscribe', 'all rights reserved', 'terms of use', 'sign up', 'log in', 'copyright']):
                if p.name in ['h2', 'h3']:
                    full_text.append(f"<{p.name} style='margin-top:16px; margin-bottom:8px;'>{text}</{p.name}>")
                elif p.name == 'li':
                    full_text.append(f"<li>{text}</li>")
                else:
                    full_text.append(f"<p>{text}</p>")
        if not full_text:
            return None, image_url, tanggal
        cleaned_html = sanitize_html_content("\n".join(full_text))
        return cleaned_html, image_url, tanggal
    except Exception:
        return None, None, None

def load_keywords(file_path=KEYWORDS_FILE):
    if not os.path.exists(file_path):
        return [], None
    seen = set()
    keywords = []
    with open(file_path, "r", encoding="utf-8-sig") as f:
        for line in f:
            kw = line.strip()
            if not kw or kw.startswith("#"):
                continue
            kl = kw.lower()
            if kl not in seen:
                seen.add(kl)
                keywords.append(kw)
    if not keywords:
        return [], None
    sorted_kws = sorted(keywords, key=lambda x: len(x), reverse=True)
    pattern = re.compile(r'\b(?:' + '|'.join(re.escape(k) for k in sorted_kws) + r')\b', re.IGNORECASE)
    kw_map = {k.lower(): k for k in keywords}
    return (keywords, (pattern, kw_map)), len(keywords)

def match_keyword(title, content_text, kw_bundle):
    if not kw_bundle:
        return None
    pattern, kw_map = kw_bundle
    m = pattern.search(str(title or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    m = pattern.search(str(content_text or ""))
    if m:
        return kw_map.get(m.group(0).lower(), m.group(0))
    return None

def is_published_since(date_str=None, entry=None, min_date_str=MIN_PUBLISH_DATE, max_age_hours=MAX_ARTICLE_AGE_HOURS, require_date=False):
    cutoff_utc = None
    if max_age_hours and max_age_hours > 0:
        cutoff_utc = datetime.now(timezone.utc) - timedelta(hours=float(max_age_hours))
    elif min_date_str:
        try:
            cutoff_utc = datetime.fromisoformat(min_date_str[:10]).replace(tzinfo=timezone.utc)
        except Exception:
            return True
    else:
        return True
    candidates = []
    if date_str:
        candidates.append(str(date_str).strip())
    if entry is not None:
        for key in ("published_parsed", "updated_parsed"):
            tp = entry.get(key)
            if tp:
                try:
                    return datetime(*tp[:6], tzinfo=timezone.utc) >= cutoff_utc
                except Exception:
                    pass
        for key in ("published", "updated"):
            val = entry.get(key)
            if val:
                candidates.append(str(val).strip())
    for raw in candidates:
        for parser in (lambda s: datetime.fromisoformat(s.replace("Z", "+00:00")), parsedate_to_datetime):
            try:
                dt = parser(raw)
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=timezone.utc)
                else:
                    dt = dt.astimezone(timezone.utc)
                return dt >= cutoff_utc
            except Exception:
                pass
    return False if require_date else True

def process_single_feed(feed_url, kw_bundle=None, shared_titles=None, shared_hashes=None, shared_links=None, scrape_deadline=None):
    feed_url = feed_url.strip()
    if not feed_url or feed_url.startswith("#"):
        return 0, 0
    baru = 0
    duplikat = 0
    try:
        feed = fetch_feed_safely(feed_url)
        if not feed or not getattr(feed, "entries", None):
            return 0, 0
        for entry in feed.entries[:15]:
            if scrape_deadline and time.monotonic() >= scrape_deadline:
                break
            raw_link = entry.get('link', '')
            link = strip_tracking_params(raw_link)
            raw_judul = normalize_article_title(entry.get('title', 'No Title'))
            if not link or not is_valid_http_url(link):
                continue
            if shared_links is not None:
                with DB_LOCK:
                    exists = link in shared_links
            else:
                with DB_LOCK:
                    conn = sqlite3.connect(DB_PATH, timeout=30)
                    cursor = conn.cursor()
                    cursor.execute("SELECT id FROM artikel WHERE link = ?", (link,))
                    exists = cursor.fetchone() is not None
                    conn.close()
            if exists:
                duplikat += 1
                continue
            if not is_published_since(None, entry, require_date=False):
                continue
            full_text_html, image_url, tanggal = extract_full_content(link)
            if not full_text_html:
                continue
            if not is_published_since(tanggal, entry, require_date=True):
                continue
            if is_thin_content(full_text_html, min_words=350):
                continue
            image_url = validate_image_url(image_url)
            matched_kw = None
            if kw_bundle:
                plain_body_check = BeautifulSoup(full_text_html, 'html.parser').get_text(" ", strip=True)
                matched_kw = match_keyword(raw_judul, plain_body_check, kw_bundle)
                if not matched_kw:
                    continue
            judul = normalize_article_title(paraphrase_title(raw_judul))
            if matched_kw and matched_kw.lower() not in judul.lower():
                judul = normalize_article_title(f"{matched_kw.title()}: {judul}")
            content_hash = compute_content_hash(full_text_html)
            with DB_LOCK:
                if shared_hashes is not None and is_duplicate_content_hash(content_hash, shared_hashes):
                    duplikat += 1
                    continue
                if shared_titles is not None and is_duplicate_by_title_similarity(judul, shared_titles):
                    duplikat += 1
                    continue
            print(f"[*] Paraphrasing (EN) [KW: {matched_kw or 'ALL'}]: {judul[:45]}...")
            full_text_html = sanitize_html_content(local_paraphrase(full_text_html))
            if not tanggal:
                published_parsed = entry.get('published_parsed')
                if published_parsed:
                    tanggal = datetime(*published_parsed[:6]).isoformat()
                else:
                    tanggal = datetime.now().isoformat()
            tanggal_update = datetime.now().isoformat()
            img_tag = f'<div style="text-align:center; margin-bottom:20px;"><img src="{image_url}" alt="{judul}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy"></div>' if image_url else ""
            konten_lengkap = f"""
            {img_tag}
            {ADSTERRA_CODE}
            <div class="article-body" style="line-height: 1.8;">
                {full_text_html}
                <p style="margin-top: 25px;">
                    <a href="{link}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                        &rarr; Read original article
                    </a>
                </p>
            </div>
            {ADSTERRA_CODE}
            """
            with DB_LOCK:
                conn = sqlite3.connect(DB_PATH, timeout=30)
                cursor = conn.cursor()
                try:
                    cursor.execute(
                        "INSERT INTO artikel (link, judul, konten, gambar, tanggal_publish, tanggal_update) VALUES (?, ?, ?, ?, ?, ?)",
                        (link, judul, konten_lengkap, image_url, tanggal, tanggal_update)
                    )
                    conn.commit()
                    baru += 1
                    if shared_links is not None: shared_links.add(link)
                    if shared_titles is not None: shared_titles.append(judul)
                    if shared_hashes is not None and content_hash: shared_hashes.add(content_hash)
                except sqlite3.IntegrityError:
                    duplikat += 1
                except Exception:
                    pass
                finally:
                    conn.close()
    except Exception:
        pass
    return baru, duplikat

def generate_standalone_article_pages(rows, related_index=None):
    artikel_path_dir = os.path.join(OUTPUT_DIR, ARTIKEL_DIR)
    os.makedirs(artikel_path_dir, exist_ok=True)
    generated_urls = []
    if related_index is None:
        related_index = build_related_index(rows)
    for idx_row, item in enumerate(rows):
        artikel_id, judul, konten, gambar, tanggal_publish, tanggal_update, link = item
        slug_filename = create_slug(judul, artikel_id)
        file_path = os.path.join(artikel_path_dir, slug_filename)
        abs_url = get_article_abs_url(judul, artikel_id)
        generated_urls.append(abs_url)
        safe_title = str(judul).replace('"', '&quot;')
        soup_desc = BeautifulSoup(konten, 'html.parser')
        clean_desc = re.sub(r'\s+', ' ', soup_desc.get_text(" ", strip=True))[:155].replace('"', '&quot;')
        img_thumb = validate_image_url(gambar)
        category = detect_category(judul)
        sentiment = detect_sentiment(judul)
        source_name = extract_source_domain(link)
        read_mins, word_count, sentence_count = calculate_read_time(konten)
        tldr_box = generate_tldr(konten)
        konten_with_toc = generate_table_of_contents(konten, artikel_id, is_standalone=True)
        related_box = get_related_articles_links(artikel_id, judul, rows, limit=4, is_inside_subdir=True, related_index=related_index)
        try:
            tgl_pub = datetime.fromisoformat(tanggal_publish.replace('Z', '+00:00')).strftime('%d %b %Y') if tanggal_publish else '-'
        except Exception:
            tgl_pub = tanggal_publish[:10] if tanggal_publish else '-'
        html_single = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <meta name="description" content="{clean_desc}">
    <link rel="canonical" href="{abs_url}">
    <style>
        body {{ font-family: 'Segoe UI', sans-serif; background: #f8fafc; color: #1e293b; margin: 0; padding: 20px; line-height: 1.8; }}
        .article-wrapper {{ max-width: 840px; margin: 0 auto; background: #fff; padding: 32px; border-radius: 12px; }}
        h1 {{ font-size: 28px; }} h2 {{ font-size: 22px; }} img {{ max-width: 100%; height: auto; border-radius: 8px; }}
    </style>
</head>
<body>
    <div class="article-wrapper">
        <a href="../index.html">&larr; Back to Portal Home</a>
        <h1>{judul}</h1>
        <div style="font-size:13px; color:#64748b; margin-bottom:20px;">🌐 {source_name} &bull; 📅 {tgl_pub} &bull; ⏱️ {read_mins} min read</div>
        {tldr_box}
        {konten_with_toc}
        {related_box}
    </div>
</body>
</html>"""
        with open(file_path, "w", encoding="utf-8") as f:
            f.write(html_single)
    return generated_urls

def generate_category_pages(rows):
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    grouped = defaultdict(list)
    for row in rows:
        grouped[detect_category(row[1])].append(row)
    category_urls = []
    for category, cat_rows in grouped.items():
        filename = get_category_filename(category)
        filepath = os.path.join(OUTPUT_DIR, filename)
        category_urls.append(f"{BASE_URL}/{filename}")
        cards_html = "".join([f'<li><a href="{get_article_rel_url(row[1], row[0])}">{row[1]}</a></li>' for row in cat_rows[:200]])
        html_cat = f"""<!DOCTYPE html>
<html><head><title>{category} - Portal Berita</title></head>
<body style="font-family:sans-serif; padding:20px;">
    <a href="index.html">&larr; Back to Home</a>
    <h1>📂 {category}</h1>
    <ul>{cards_html}</ul>
</body></html>"""
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(html_cat)
    return category_urls

def generate_404_page():
    filepath = os.path.join(OUTPUT_DIR, "404.html")
    html_404 = f"""<!DOCTYPE html><html><body><h1>404 Not Found</h1><a href="{BASE_URL}/index.html">Back to Home</a></body></html>"""
    with open(filepath, "w", encoding="utf-8") as f:
        f.write(html_404)
    return filepath

def generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls=None):
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    articles = cursor.fetchall()
    conn.close()
    today = datetime.now().strftime('%Y-%m-%d')
    sitemap_path = os.path.join(OUTPUT_DIR, "sitemap.xml")
    xml_parts = ['<?xml version="1.0" encoding="UTF-8"?>', '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">']
    xml_parts.append(f'  <url><loc>{BASE_URL}/</loc><lastmod>{today}</lastmod></url>')
    for art_url in single_article_urls:
        xml_parts.append(f'  <url><loc>{art_url}</loc><lastmod>{today}</lastmod></url>')
    xml_parts.append('</urlset>')
    with open(sitemap_path, "w", encoding="utf-8") as f:
        f.write("\n".join(xml_parts))
    robots_path = os.path.join(OUTPUT_DIR, "robots.txt")
    robots_content = f"User-agent: *\nAllow: /\nSitemap: {BASE_URL}/sitemap.xml\n"
    with open(robots_path, "w", encoding="utf-8") as f:
        f.write(robots_content)
    generate_rss_feeds_per_category(articles)
    generate_json_api_export(articles)
    export_backend_reports(total_baru, total_duplikat)

def export_paginated_files():
    if not os.path.exists(DB_PATH):
        return 0, [], []
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    rows = cursor.fetchall()
    conn.close()
    if not rows:
        return 0, [], []
    related_index = build_related_index(rows)
    single_article_urls = generate_standalone_article_pages(rows, related_index=related_index)
    category_urls = generate_category_pages(rows)
    generate_404_page()
    total_articles = len(rows)
    total_pages = max(1, math.ceil(total_articles / ITEMS_PER_PAGE))
    for page_idx in range(total_pages):
        page_num = page_idx + 1
        filename = "index.html" if page_num == 1 else f"page{page_num}.html"
        chunk = rows[page_idx * ITEMS_PER_PAGE : (page_idx + 1) * ITEMS_PER_PAGE]
        html_parts = [f"""<!DOCTYPE html>
<html lang="en"><head><title>Portal Berita - Page {page_num}</title>
<style>body {{font-family:sans-serif; padding:20px;}} .card {{border:1px solid #ccc; margin-bottom:10px; padding:10px;}}</style>
</head><body><h1>Portal Berita Interaktif</h1><div>"""]
        for item in chunk:
            html_parts.append(f'<div class="card"><a href="{get_article_rel_url(item[1], item[0])}"><h3>{item[1]}</h3></a></div>')
        html_parts.append("</div></body></html>")
        with open(os.path.join(OUTPUT_DIR, filename), "w", encoding="utf-8") as f:
            f.write("\n".join(html_parts))
    return total_pages, single_article_urls, category_urls

# --- CHECKPOINTING ---
CHECKPOINT_FILE = "rss_checkpoint.json"
def load_checkpoint():
    if os.path.exists(CHECKPOINT_FILE):
        try:
            with open(CHECKPOINT_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {"last_index": 0, "updated_at": None}

def save_checkpoint(last_index, total_feeds):
    data = {"last_index": last_index, "total_feeds": total_feeds, "updated_at": datetime.now().isoformat()}
    with open(CHECKPOINT_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)

def get_rss_batch(rss_urls, batch_size=300):
    total = len(rss_urls)
    if total == 0:
        return [], 0, 0
    cp = load_checkpoint()
    start_idx = int(cp.get("last_index", 0))
    if start_idx >= total:
        start_idx = 0
    end_idx = min(start_idx + batch_size, total)
    return rss_urls[start_idx:end_idx], start_idx, end_idx

# ✅ FUNGSI DIPERBARUI UNTUK GABUNGKAN 21 FILE RSS
def clean_and_dedupe_rss_file(file_path=RSS_FILE):
    rss_files = glob.glob("rss_list*.txt")
    if not rss_files:
        print("[WARN] Tidak ada file rss_list*.txt yang ditemukan!")
        return 0
    seen = set()
    cleaned = []
    for f_path in rss_files:
        if f_path == file_path and len(rss_files) > 1:
            continue
        with open(f_path, "r", encoding="utf-8") as f:
            for line in f:
                url = line.strip()
                if not url or url.startswith("#"):
                    continue
                if url not in seen:
                    seen.add(url)
                    cleaned.append(url)
    with open(file_path, "w", encoding="utf-8") as f:
        f.write("\n".join(cleaned) + ("\n" if cleaned else ""))
    return len(cleaned)

def normalize_article_title(title):
    if not title: return "Untitled Article"
    cleaned = re.sub(r'[\r\n\t]+', ' ', str(title))
    return re.sub(r'\s{2,}', ' ', cleaned).strip()[:220]

def is_duplicate_by_title_similarity(title, existing_titles, threshold=0.85):
    norm_a = set(re.findall(r'\b[a-z0-9]{3,}\b', str(title).lower()))
    if not norm_a: return False
    for ex in existing_titles:
        norm_b = set(re.findall(r'\b[a-z0-9]{3,}\b', str(ex).lower()))
        if not norm_b: continue
        jaccard = len(norm_a & norm_b) / len(norm_a | norm_b)
        if jaccard >= threshold: return True
    return False

def strip_tracking_params(url):
    if not url: return ""
    cleaned = re.sub(r'([?&])(utm_[a-zA-Z0-9_-]+|fbclid|gclid|ref|igshid)=[^&]*', r'\1', str(url))
    return re.sub(r'[?&]+$', '', cleaned).replace('?&', '?')

def validate_image_url(img_url):
    if not img_url or not isinstance(img_url, str): return DEFAULT_PLACEHOLDER_IMG
    img_url = img_url.strip()
    if img_url.startswith("https://") or img_url.startswith("http://"): return img_url
    return DEFAULT_PLACEHOLDER_IMG

def compute_content_hash(text_html):
    plain = BeautifulSoup(str(text_html or ""), "html.parser").get_text(" ", strip=True).lower()
    return hashlib.sha256(re.sub(r'\s+', ' ', plain).strip().encode("utf-8")).hexdigest()

def is_duplicate_content_hash(chash, hash_set):
    return chash in hash_set

def is_valid_http_url(url):
    return bool(url and (url.startswith("http://") or url.startswith("https://")))

def is_thin_content(html_str, min_words=350):
    plain = BeautifulSoup(html_str, "html.parser").get_text(" ", strip=True)
    return len(plain.split()) < min_words

def sanitize_html_content(raw_html):
    if not raw_html: return ""
    soup = BeautifulSoup(raw_html, "html.parser")
    for bad in soup(["script", "style", "iframe", "object", "embed", "form"]):
        bad.decompose()
    for tag in soup.find_all(True):
        for attr in list(tag.attrs):
            if attr.lower().startswith("on"):
                del tag.attrs[attr]
    return str(soup)

def count_database_articles(db_path=DB_PATH):
    if not os.path.exists(db_path): return 0
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM artikel")
        cnt = cur.fetchone()[0]
        conn.close()
        return int(cnt)
    except Exception: return 0

# --- EKSEKUSI UTAMA ---
if __name__ == "__main__":
    print("="*50)
    print("MULAI PROSES SCRAPING BERITA")
    print("="*50)
    
    # 1. Inisialisasi Database
    init_db()
    
    # 2. Gabungkan file RSS (rss_list_1.txt s/d rss_list_21.txt)
    total_rss_unik = clean_and_dedupe_rss_file()
    print(f"[*] Berhasil menggabungkan file RSS. Total URL unik siap proses: {total_rss_unik}")
    
    # 3. Baca file master hasil gabungan
    rss_urls = []
    if os.path.exists(RSS_FILE):
        with open(RSS_FILE, "r", encoding="utf-8") as f:
            rss_urls = [line.strip() for line in f if line.strip() and not line.startswith("#")]
    
    if not rss_urls:
        print("[!] Tidak ada RSS URL yang ditemukan. Menghentikan proses.")
        exit(0)

    # 4. Reset checkpoint jika jumlah RSS berubah (Mencegah selesai 1 detik)
    cp = load_checkpoint()
    if total_rss_unik > 0 and cp.get("total_feeds") != total_rss_unik:
        print("[*] Jumlah RSS berubah. Mereset checkpoint ke 0.")
        save_checkpoint(0, total_rss_unik)
        
    batch_urls, start_idx, end_idx = get_rss_batch(rss_urls, DEFAULT_BATCH_SIZE)
    print(f"[*] Memproses antrean RSS {start_idx} s/d {end_idx} dari total {total_rss_unik}")
    
    # 5. Mulai Scraping dengan Batas Waktu
    start_time = time.monotonic()
    max_runtime_seconds = MAX_RUNTIME_MINUTES * 60
    scrape_deadline = start_time + max_runtime_seconds
    
    total_baru = 0
    total_duplikat = 0
    
    for i, feed_url in enumerate(batch_urls):
        if time.monotonic() > scrape_deadline:
            print("[!] Batas waktu tercapai. Menghentikan scraping dengan aman.")
            break
            
        print(f"[{start_idx + i + 1}/{len(rss_urls)}] Memproses feed: {feed_url}")
        baru, duplikat = process_single_feed(feed_url, scrape_deadline=scrape_deadline)
        total_baru += baru
        total_duplikat += duplikat
        save_checkpoint(start_idx + i + 1, total_rss_unik)

    print("="*50)
    print(f"SELESAI: {total_baru} artikel baru, {total_duplikat} duplikat.")
    
    # 6. Generate File Statis HTML
    print("[*] Membuat file HTML, Sitemap, dan RSS...")
    total_pages, single_urls, category_urls = export_paginated_files()
    generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_urls, category_urls)
    
    print("[*] Semua proses selesai. Siap di-push ke GitHub.")
