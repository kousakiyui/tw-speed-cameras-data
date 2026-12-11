#!/usr/bin/env python3
"""
台灣各縣市「移動式／非固定式測速照相」公告 PDF 自動爬蟲、Markdown 總表與 App JSON 產生器。

功能：
1. 多來源自動爬取：
   - 新北市交通警察大隊「警政公告」（每頁 60 筆，預設翻查前 15 頁 = 900 則跨縣市轉載公文）
   - 新北市交通警察大隊「科技執法宣導專區」（新北市移動式科學儀器執法設備設置地點）
   - 臺北市交通警察大隊「電子公告欄」（預設翻查前 15 頁）
   - 臺北市交通警察大隊「移動式測速照相地點專頁」（臺北市最新移動式測速一覽表）
   若原預設公告欄網址因官網改版回傳 404，會自動從官網首頁偵測最新對應網址。
2. 依正則篩選包含移動式／非固定式測速照相執法地點之公告，並排除純「固定式」公告。
3. 下載內頁所有 PDF 附件，讀取前兩頁自動辨識「發文機關」、「公文發布日期（YYYYMMDD）」
   與「發文字號」，透過 SHA-256 雜湊與發文字號雙重去重後依機關分類存檔。
4. 使用 pdfplumber（優先 lines 格線策略，無格線則退回預設策略）解析表格，支援跨頁表頭延續、
   關鍵字欄位映射為統一 6 欄，依公文日期由新到舊優先去重後，同步輸出：
   - ./mobile_speed_camera_pdfs/all_mobile_speed_cameras.md（Markdown 總表）
   - ./mobile_speed_camera_pdfs/all_mobile_speed_cameras.json（供 App 直接抓取之結構化 JSON）
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import os
import random
import re
import time
import warnings
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import parse_qs, unquote, urljoin, urlparse

import pdfplumber
import requests
import urllib3
from bs4 import BeautifulSoup

# 關閉 SSL 憑證驗證警告與 macOS LibreSSL 相容性警告
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
warnings.filterwarnings("ignore", category=urllib3.exceptions.InsecureRequestWarning)
if hasattr(urllib3.exceptions, "NotOpenSSLWarning"):
    warnings.filterwarnings("ignore", category=urllib3.exceptions.NotOpenSSLWarning)

# =========================
# 全域設定
# =========================
BASE_DIR = Path(__file__).resolve().parent
OUTPUT_DIR = BASE_DIR / "mobile_speed_camera_pdfs"
OUTPUT_MD_PATH = OUTPUT_DIR / "all_mobile_speed_cameras.md"
OUTPUT_JSON_PATH = OUTPUT_DIR / "all_mobile_speed_cameras.json"
OUTPUT_FIXED_JSON_PATH = OUTPUT_DIR / "all_fixed_speed_cameras.json"
OUTPUT_TECH_JSON_PATH = OUTPUT_DIR / "all_tech_enforcement_cameras.json"
OUTPUT_NOISE_JSON_PATH = OUTPUT_DIR / "all_noise_cameras.json"
NOISE_MANUAL_PATH = BASE_DIR / "noise_cameras_manual.json"
OUTPUT_ALL_MD_PATH = OUTPUT_DIR / "all_speed_cameras.md"
OUTPUT_ALL_JSON_PATH = OUTPUT_DIR / "all_speed_cameras.json"
METADATA_PATH = OUTPUT_DIR / "_pdf_metadata.json"

NPA_DATASET_API_URL = "https://data.gov.tw/api/v2/rest/dataset/7320"
NPA_FALLBACK_CSV_URL = (
    "https://opdadm.moi.gov.tw/api/v1/no-auth/resource/api/dataset/"
    "EA5E6FCD-B82D-43B7-A5CF-E9893253187E/resource/"
    "63C8A4CE-6A7D-49F8-8D3F-CE4F791941C6/download"
)
MOTC_TECH_CAMERA_API_URL = (
    "https://digiroad.transportdata.tw/api/v1/Digiroad/Facility/TrafficEnforcementCamera"
)

DEFAULT_NTPC_PAGES = 15       # 每頁 60 筆，15 頁 = 900 則跨縣市公告
DEFAULT_TAIPEI_PAGES = 15     # 每頁 20 筆，自動於尾頁停止
REQUEST_TIMEOUT = 25
SLEEP_RANGE = (0.5, 0.8)
TZ_TAIPEI = timezone(timedelta(hours=8))

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

# 目標來源設定（含官網改版時之自動備援偵測）
NTPC_PRIMARY_URL = "https://www.traffic.police.ntpc.gov.tw/lp-1431-26.html"
NTPC_HOME_URL = "https://www.traffic.police.ntpc.gov.tw/"
NTPC_FALLBACK_URL = "https://www.traffic.police.ntpc.gov.tw/lp-1084-27.html"
NTPC_TECH_BOARD_URL = "https://www.traffic.police.ntpc.gov.tw/lp-3313-27.html"

TAIPEI_PRIMARY_URL = (
    "https://td.police.gov.taipei/News.aspx?n=19D8A24A22325413&sms=9D72E82EC16F3E64"
)
TAIPEI_HOME_URL = "https://td.police.gov.taipei/"
TAIPEI_FALLBACK_URL = (
    "https://td.police.gov.taipei/News.aspx?n=4270B9AFF0B3E3B9&sms=397C5BEF370A5CBC"
)
TAIPEI_DIRECT_MOBILE_URL = "https://td.police.gov.taipei/cp.aspx?n=B9ECC8F49C36FDEC"

# 標題篩選正則（依規格）
TITLE_PATTERN = re.compile(
    r"(移動式|非固定式|科學儀器|固定式).*(測速|測照|執法).*(地點|路段|一覽表|公告)"
)

# 統一輸出的 6 個欄位
UNIFIED_COLUMNS = [
    "行政區/分局",
    "設置地點/路段",
    "取締方向",
    "速限(km/h)",
    "執法項目/備註",
    "公文日期",
]

# 欄位關鍵字映射表（順序具優先權）
COLUMN_KEYWORDS: Dict[str, List[str]] = {
    "行政區/分局": [
        "行政區", "分局", "轄區", "鄉鎮市區", "鄉鎮", "市區", "區別", "地區",
        "單位", "組別", "隊別", "縣市", "區",
    ],
    "設置地點/路段": [
        "設置地點", "取締地點", "執法地點", "測照地點", "地點", "路段", "路口",
        "位置", "處所", "路名", "設置處所", "執法路段", "取締路段", "名稱",
    ],
    "取締方向": [
        "取締方向", "測照方向", "行駛方向", "行車方向", "執法方向", "方向", "向別", "行向",
    ],
    "速限(km/h)": [
        "速限", "限速", "速率", "時速", "km/h", "公里",
    ],
    "執法項目/備註": [
        "執法項目", "取締項目", "違規項目", "偵測項目", "科技執法項目",
        "設備種類", "設備類型", "測照方式", "執法方式", "項目", "備註", "說明", "附註",
    ],
}

# 辨識台灣各縣市警察局的正規表示式
AGENCY_PATTERNS = [
    re.compile(r"(內政部警政署國道公路警察局(?:第[一二三四五六七八九十\d]+公路警察大隊)?)"),
    re.compile(r"(內政部警政署(?:鐵路|航空|保安|港務)警察(?:局|總隊))"),
    re.compile(r"([臺台](?:北|中|南)市政府警察局|新北市政府警察局|桃園市政府警察局|高雄市政府警察局)"),
    re.compile(r"((?:基隆|新竹|嘉義)市警察局)"),
    re.compile(r"((?:新竹|苗栗|彰化|南投|雲林|嘉義|屏東|宜蘭|花蓮|[臺台]東|澎湖|金門|連江)縣(?:政府)?警察局)"),
]

COUNTY_TO_AGENCY = {
    "臺北市": "臺北市政府警察局",
    "新北市": "新北市政府警察局",
    "桃園市": "桃園市政府警察局",
    "臺中市": "臺中市政府警察局",
    "臺南市": "臺南市政府警察局",
    "高雄市": "高雄市政府警察局",
    "基隆市": "基隆市警察局",
    "新竹市": "新竹市警察局",
    "嘉義市": "嘉義市警察局",
    "新竹縣": "新竹縣政府警察局",
    "苗栗縣": "苗栗縣警察局",
    "彰化縣": "彰化縣警察局",
    "南投縣": "南投縣政府警察局",
    "雲林縣": "雲林縣警察局",
    "嘉義縣": "嘉義縣警察局",
    "屏東縣": "屏東縣政府警察局",
    "宜蘭縣": "宜蘭縣政府警察局",
    "花蓮縣": "花蓮縣警察局",
    "臺東縣": "臺東縣警察局",
    "澎湖縣": "澎湖縣政府警察局",
    "金門縣": "金門縣警察局",
    "連江縣": "連江縣警察局",
}

ROC_DATE_RE = re.compile(r"(?:中華民國\s*)?(\d{2,3})\s*年\s*(\d{1,2})\s*月\s*(\d{1,2})\s*日")
COMPACT_ROC_DATE_RE = re.compile(r"(?<!\d)(1[01]\d)(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])(?!\d)")
DOC_NUMBER_PATTERNS = [
    re.compile(r"發文字號[：:]\s*([^\s\n，,。;；]{4,35}號)"),
    re.compile(r"([\u4e00-\u9fff]{2,10}字第\s*\d{6,14}\s*號)"),
]


@dataclass
class Announcement:
    source: str
    title: str
    url: str


@dataclass
class PdfRecordMeta:
    file_path: str
    agency: str
    doc_date: str
    doc_number: str
    sha256: str
    source: str
    announcement_title: str
    attachment_name: str
    download_url: str


# =========================
# HTTP 工具
# =========================
def polite_sleep() -> None:
    time.sleep(random.uniform(*SLEEP_RANGE))


def create_session() -> requests.Session:
    session = requests.Session()
    session.headers.update(HEADERS)
    return session


def fetch_html(session: requests.Session, url: str) -> Optional[requests.Response]:
    try:
        resp = session.get(url, verify=False, timeout=REQUEST_TIMEOUT)
        polite_sleep()
        if resp.status_code == 200:
            resp.encoding = resp.apparent_encoding or "utf-8"
            return resp
        print(f"  [WARN] HTTP {resp.status_code}: {url}")
        return resp
    except requests.RequestException as exc:
        print(f"  [ERROR] 無法連線 {url}: {exc}")
        return None


def resolve_board_url(
    session: requests.Session,
    primary_url: str,
    home_url: str,
    link_keyword: str,
    fallback_url: str,
) -> str:
    """優先嘗試規格指定網址，若回傳 404 則自動自官網首頁偵測目前有效的公告欄網址。"""
    resp = fetch_html(session, primary_url)
    if resp is not None and resp.status_code == 200:
        return primary_url

    print(f"  [INFO] 原公告網址回傳非 200，嘗試自首頁自動偵測「{link_keyword}」最新網址...")
    home_resp = fetch_html(session, home_url)
    if home_resp is not None and home_resp.status_code == 200:
        soup = BeautifulSoup(home_resp.text, "html.parser")
        for a in soup.find_all("a", href=True):
            txt = a.get_text(" ", strip=True)
            if txt == link_keyword or link_keyword in txt:
                href = a["href"].strip()
                if href.startswith("#") or href.lower().startswith("javascript"):
                    continue
                resolved = urljoin(home_resp.url, href)
                if "lp-" in resolved or "News.aspx" in resolved:
                    print(f"  [INFO] 偵測到最新網址：{resolved}")
                    return resolved

    print(f"  [INFO] 使用備援最新網址：{fallback_url}")
    return fallback_url


# =========================
# 標題篩選邏輯
# =========================
def is_target_announcement(title: str) -> bool:
    """
    篩選標題符合正則：
      (移動式|非固定式|科學儀器|固定式).*(測速|測照|執法).*(地點|路段|一覽表|公告)
    且排除純「固定式」公告（標題含「固定式」但未含「移動式」或「非固定式」）。
    """
    normalized = re.sub(r"\s+", "", title)
    if not TITLE_PATTERN.search(normalized):
        return False

    has_mobile = ("移動式" in normalized) or ("非固定式" in normalized)
    has_fixed = "固定式" in normalized
    if has_fixed and not has_mobile:
        return False
    return True


# =========================
# 爬蟲：新北市 & 臺北市（含直連專頁）
# =========================
def scrape_ntpc_announcements(session: requests.Session, max_pages: int) -> List[Announcement]:
    print(f"\n[1/5] 爬取新北市政府警察局交通警察大隊（警政公告，前 {max_pages} 頁 × 60 筆）...")
    board_url = resolve_board_url(
        session, NTPC_PRIMARY_URL, NTPC_HOME_URL, "警政公告", NTPC_FALLBACK_URL
    )
    m = re.search(r"(lp-\d+-\d+)(?:-\d+-\d+)?\.html", board_url)
    base_prefix = m.group(1) if m else "lp-1084-27"
    base_origin = f"{urlparse(board_url).scheme}://{urlparse(board_url).netloc}/"

    announcements: List[Announcement] = []
    seen_urls: Set[str] = set()

    for page in range(1, max_pages + 1):
        page_url = urljoin(base_origin, f"{base_prefix}-{page}-60.html")
        print(f"  -> 掃描第 {page} 頁: {page_url}")
        resp = fetch_html(session, page_url)
        if resp is None or resp.status_code != 200:
            break

        soup = BeautifulSoup(resp.text, "html.parser")
        page_new_items = 0
        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            if "cp-" not in href:
                continue
            title = a.get_text(" ", strip=True)
            if not title or title == "...詳全文":
                title = (a.get("title") or "").strip()
            if not title:
                continue

            full_url = urljoin(resp.url, href)
            if full_url in seen_urls:
                continue
            seen_urls.add(full_url)
            page_new_items += 1

            if is_target_announcement(title):
                print(f"     [MATCH] {title}")
                announcements.append(Announcement("新北市交通大隊-警政公告", title, full_url))

        if page_new_items == 0:
            break

    return announcements


def scrape_ntpc_tech_board(session: requests.Session) -> List[Announcement]:
    """爬取新北市交通警察大隊「科技執法宣導專區」之移動式科學儀器執法地點公告。"""
    print("\n[2/5] 爬取新北市政府警察局交通警察大隊（科技執法宣導專區－移動式專項）...")
    announcements: List[Announcement] = []
    resp = fetch_html(session, NTPC_TECH_BOARD_URL)
    if resp is None or resp.status_code != 200:
        return announcements

    soup = BeautifulSoup(resp.text, "html.parser")
    seen: Set[str] = set()
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if "cp-3313-" not in href:
            continue
        title = a.get_text(" ", strip=True) or (a.get("title") or "").strip()
        if not title or title == "...詳全文":
            continue
        full_url = urljoin(resp.url, href)
        if full_url in seen:
            continue
        seen.add(full_url)
        if is_target_announcement(title):
            print(f"     [MATCH] {title}")
            announcements.append(Announcement("新北市交通大隊-科技執法專區", f"新北市{title}", full_url))

    return announcements


def scrape_taipei_announcements(session: requests.Session, max_pages: int) -> List[Announcement]:
    print(f"\n[3/5] 爬取臺北市政府警察局交通警察大隊（電子公告欄＋移動式測速專頁）...")
    announcements: List[Announcement] = []

    # 3a. 臺北市移動式測速照相地點直連專頁
    announcements.append(
        Announcement(
            source="臺北市交通大隊-移動式測速專頁",
            title="臺北市政府警察局移動式測速照相執法地點一覽表",
            url=TAIPEI_DIRECT_MOBILE_URL,
        )
    )
    print(f"     [DIRECT] 臺北市移動式測速照相地點專頁: {TAIPEI_DIRECT_MOBILE_URL}")

    # 3b. 臺北市電子公告欄（跨縣市公文轉載）
    board_url = resolve_board_url(
        session, TAIPEI_PRIMARY_URL, TAIPEI_HOME_URL, "電子公告欄", TAIPEI_FALLBACK_URL
    )
    parsed = urlparse(board_url)
    qs = parse_qs(parsed.query)
    node_n = qs.get("n", [""])[0]

    seen_urls: Set[str] = set()
    for page in range(1, max_pages + 1):
        sep = "&" if "?" in board_url else "?"
        page_url = f"{board_url}{sep}page={page}&PageSize=20"
        print(f"  -> 掃描第 {page} 頁: {page_url}")
        resp = fetch_html(session, page_url)
        if resp is None or resp.status_code != 200:
            break

        soup = BeautifulSoup(resp.text, "html.parser")
        page_new_items = 0
        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            if "News_Content.aspx" not in href:
                continue
            if node_n and f"n={node_n}" not in href:
                continue

            title = a.get_text(" ", strip=True) or (a.get("title") or "").strip()
            if not title:
                continue

            full_url = urljoin(resp.url, href)
            if full_url in seen_urls:
                continue
            seen_urls.add(full_url)
            page_new_items += 1

            if is_target_announcement(title):
                print(f"     [MATCH] {title}")
                announcements.append(Announcement("臺北市交通大隊-電子公告欄", title, full_url))

        if page_new_items == 0:
            break

    return announcements


def extract_pdf_links(session: requests.Session, ann: Announcement) -> List[Tuple[str, str]]:
    """從公告內頁擷取所有 PDF 附件連結，回傳 [(附件名稱, 下載URL), ...]。"""
    resp = fetch_html(session, ann.url)
    if resp is None or resp.status_code != 200:
        return []

    soup = BeautifulSoup(resp.text, "html.parser")
    results: List[Tuple[str, str]] = []
    seen: Set[str] = set()

    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if not href or href.startswith("#") or href.lower().startswith("javascript"):
            continue
        text = a.get_text(" ", strip=True)
        title = (a.get("title") or "").strip()
        combined = f"{href} {text} {title}".lower()

        is_pdf_link = (
            ".pdf" in combined
            or "pdf檔案下載" in combined
            or "icon=..pdf" in combined
            or ("download.ashx" in combined and "pdf" in combined)
            or ("dl-" in href.lower() and "pdf" in combined)
        )
        if not is_pdf_link:
            continue

        full_url = urljoin(resp.url, href)
        if full_url in seen:
            continue
        seen.add(full_url)

        name = text or title or os.path.basename(urlparse(full_url).path) or "attachment.pdf"
        name = re.sub(r"\s*pdf\s*\([^)]*\)\s*$", "", name, flags=re.IGNORECASE).strip()
        if not name.lower().endswith(".pdf"):
            name += ".pdf"
        results.append((name, full_url))

    return results


# =========================
# PDF 中繼資料辨識與去重存檔
# =========================
def normalize_agency_name(name: str) -> str:
    return re.sub(r"\s+", "", name).replace("台", "臺")


def infer_agency_from_text(text: str) -> Optional[str]:
    clean = re.sub(r"[ \t\u3000]+", "", text)

    # 1. 優先偵測公文首行「XXX警察局函」或「XXX警察局公告」
    header_matches: List[Tuple[int, str]] = []
    for pattern in AGENCY_PATTERNS:
        for m in pattern.finditer(clean):
            after = clean[m.end() : m.end() + 4]
            if after.startswith(("函", "公告", "令", "書函")):
                header_matches.append((m.start(), normalize_agency_name(m.group(1))))
    if header_matches:
        header_matches.sort(key=lambda x: x[0])
        return header_matches[0][1]

    # 2. 次之：取所有符合的警察機關中最早出現且非「受文者/正本/副本」者
    all_matches: List[Tuple[int, str]] = []
    for pattern in AGENCY_PATTERNS:
        for m in pattern.finditer(clean):
            before = clean[max(0, m.start() - 6) : m.start()]
            if any(k in before for k in ("受文者", "正本", "副本")):
                continue
            all_matches.append((m.start(), normalize_agency_name(m.group(1))))
    if all_matches:
        all_matches.sort(key=lambda x: x[0])
        return all_matches[0][1]

    # 3. 退而求其次：找「XX市/縣」關鍵字對應（依出現位置最早者）
    clean_norm = clean.replace("台", "臺")
    county_hits: List[Tuple[int, str]] = []
    for county, agency in COUNTY_TO_AGENCY.items():
        pos = clean_norm.find(county)
        if pos != -1:
            county_hits.append((pos, agency))
    if county_hits:
        county_hits.sort(key=lambda x: x[0])
        return county_hits[0][1]

    return None


def infer_date_from_text(text: str) -> Optional[str]:
    m = ROC_DATE_RE.search(text)
    if m:
        roc_y, month, day = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if 80 <= roc_y <= 200 and 1 <= month <= 12 and 1 <= day <= 31:
            return f"{roc_y + 1911:04d}{month:02d}{day:02d}"

    m2 = COMPACT_ROC_DATE_RE.search(text)
    if m2:
        roc_y, month, day = int(m2.group(1)), int(m2.group(2)), int(m2.group(3))
        return f"{roc_y + 1911:04d}{month:02d}{day:02d}"

    return None


def infer_doc_number_from_text(text: str) -> str:
    for pat in DOC_NUMBER_PATTERNS:
        m = pat.search(text)
        if m:
            return re.sub(r"\s+", "", m.group(1))
    return ""


def inspect_pdf_first_two_pages(
    pdf_bytes: bytes,
    fallback_title: str,
    fallback_filename: str,
) -> Tuple[str, str, str]:
    """讀取 PDF 前兩頁文字，辨識 (發文機關, 公文發布日期 YYYYMMDD, 發文字號)。"""
    first_two_text_parts: List[str] = []
    try:
        with pdfplumber.open(io.BytesIO(pdf_bytes)) as pdf:
            for page in pdf.pages[:2]:
                txt = page.extract_text() or ""
                if txt:
                    first_two_text_parts.append(txt)
    except Exception as exc:
        print(f"    [WARN] pdfplumber 預讀前兩頁失敗 ({fallback_filename}): {exc}")

    combined_text = "\n".join(first_two_text_parts)

    agency = (
        infer_agency_from_text(combined_text)
        or infer_agency_from_text(fallback_filename)
        or infer_agency_from_text(fallback_title)
        or "未知機關"
    )
    doc_date = (
        infer_date_from_text(combined_text)
        or infer_date_from_text(fallback_filename)
        or infer_date_from_text(fallback_title)
        or "未知日期"
    )
    doc_number = infer_doc_number_from_text(combined_text)
    return agency, doc_date, doc_number


def sanitize_filename(name: str, max_len: int = 120) -> str:
    name = unquote(name)
    name = re.sub(r'[\\/:*?"<>|\r\n\t]+', "_", name).strip(" ._")
    if not name:
        name = "document.pdf"
    if not name.lower().endswith(".pdf"):
        name += ".pdf"
    if len(name) > max_len:
        stem, ext = os.path.splitext(name)
        name = stem[: max_len - len(ext)] + ext
    return name


def download_and_archive_pdfs(
    session: requests.Session, announcements: List[Announcement]
) -> List[PdfRecordMeta]:
    print(f"\n[4/5] 下載並分類存檔 PDF 附件（共 {len(announcements)} 則符合條件之公告／專頁）...")
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)

    seen_hashes: Set[str] = set()
    seen_doc_numbers: Dict[str, str] = {}
    archived_records: List[PdfRecordMeta] = []

    if METADATA_PATH.exists():
        try:
            raw_list = json.loads(METADATA_PATH.read_text(encoding="utf-8"))
            for item in raw_list:
                p = Path(item["file_path"])
                if not p.is_absolute():
                    p = BASE_DIR / p
                if p.exists():
                    meta = PdfRecordMeta(**item)
                    meta.file_path = str(p)
                    seen_hashes.add(meta.sha256)
                    if meta.doc_number:
                        seen_doc_numbers[meta.doc_number] = meta.announcement_title
                    archived_records.append(meta)
        except Exception:
            pass

    for ann in announcements:
        print(f"\n  公告 [{ann.source}] {ann.title}")
        pdf_links = extract_pdf_links(session, ann)
        if not pdf_links:
            print("    -> 未找到 PDF 附件")
            continue

        ann_shared_date: Optional[str] = infer_date_from_text(ann.title)
        ann_shared_agency: Optional[str] = infer_agency_from_text(ann.title)
        downloaded_batch: List[Tuple[str, str, bytes, str, str, str, str]] = []

        for att_name, dl_url in pdf_links:
            try:
                resp = session.get(dl_url, verify=False, timeout=REQUEST_TIMEOUT)
                polite_sleep()
                if resp.status_code != 200:
                    print(f"    [WARN] 下載失敗 HTTP {resp.status_code}: {att_name}")
                    continue
                pdf_bytes = resp.content
                if not pdf_bytes.startswith(b"%PDF"):
                    print(f"    [SKIP] 非有效 PDF 檔案：{att_name}")
                    continue
            except requests.RequestException as exc:
                print(f"    [ERROR] 下載例外 ({att_name}): {exc}")
                continue

            sha256 = hashlib.sha256(pdf_bytes).hexdigest()
            if sha256 in seen_hashes:
                print(f"    [DEDUP-SHA256] 已存在相同檔案，略過：{att_name}")
                continue

            agency, doc_date, doc_number = inspect_pdf_first_two_pages(
                pdf_bytes, ann.title, att_name
            )
            if doc_date != "未知日期" and ann_shared_date is None:
                ann_shared_date = doc_date
            if agency != "未知機關" and ann_shared_agency is None:
                ann_shared_agency = agency

            downloaded_batch.append(
                (att_name, dl_url, pdf_bytes, sha256, agency, doc_date, doc_number)
            )

        for att_name, dl_url, pdf_bytes, sha256, agency, doc_date, doc_number in downloaded_batch:
            if doc_date == "未知日期" and ann_shared_date:
                doc_date = ann_shared_date
            if agency == "未知機關" and ann_shared_agency:
                agency = ann_shared_agency

            if doc_number and doc_number in seen_doc_numbers and seen_doc_numbers[doc_number] != ann.title:
                print(f"    [DEDUP-DOCNO] 重複發文字號 {doc_number}，略過：{att_name}")
                continue

            seen_hashes.add(sha256)
            if doc_number:
                seen_doc_numbers[doc_number] = ann.title

            agency_dir = OUTPUT_DIR / sanitize_filename(agency).removesuffix(".pdf")
            agency_dir.mkdir(parents=True, exist_ok=True)

            safe_name = sanitize_filename(att_name)
            if doc_date != "未知日期" and doc_date not in safe_name:
                target_name = f"{doc_date}_{safe_name}"
            else:
                target_name = safe_name

            target_path = agency_dir / target_name
            if target_path.exists():
                stem, ext = os.path.splitext(target_name)
                target_path = agency_dir / f"{stem}_{sha256[:8]}{ext}"

            target_path.write_bytes(pdf_bytes)
            print(
                f"    [SAVED] {agency}/{target_path.name} "
                f"(日期: {doc_date}, 文號: {doc_number or '無'})"
            )

            archived_records.append(
                PdfRecordMeta(
                    file_path=str(target_path),
                    agency=agency,
                    doc_date=doc_date,
                    doc_number=doc_number,
                    sha256=sha256,
                    source=ann.source,
                    announcement_title=ann.title,
                    attachment_name=att_name,
                    download_url=dl_url,
                )
            )

    # 儲存相對路徑以利跨機器與 GitHub Actions 使用
    serializable = []
    for meta in archived_records:
        d = dict(meta.__dict__)
        try:
            d["file_path"] = str(Path(meta.file_path).resolve().relative_to(BASE_DIR))
        except ValueError:
            pass
        serializable.append(d)

    METADATA_PATH.write_text(
        json.dumps(serializable, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    return archived_records


# =========================
# PDF 表格解析與欄位正規化
# =========================
def clean_cell(value: Optional[str]) -> str:
    if value is None:
        return ""
    text = str(value).replace("\r", "\n")
    text = re.sub(r"\s*\n\s*", "", text)
    text = re.sub(r"[ \t\u3000]+", " ", text).strip()
    return text


def match_header_column(cell_text: str) -> Optional[str]:
    """將原始表頭儲存格文字映射到統一的 6 欄位之一。"""
    normalized = re.sub(r"\s+", "", cell_text).lower()
    if not normalized or len(normalized) > 25:
        return None
    for unified_col, keywords in COLUMN_KEYWORDS.items():
        for kw in keywords:
            if kw.lower() in normalized:
                return unified_col
    return None


def detect_header_mapping(row: List[str]) -> Optional[Dict[int, str]]:
    """
    判斷某一列是否為表頭列。
    支援多欄表頭、雙欄（如「編號」「地點」）、以及單欄（如「取締路段」）。
    """
    mapping: Dict[int, str] = {}
    used_targets: Set[str] = set()
    has_serial_col = False

    for idx, raw in enumerate(row):
        cell = clean_cell(raw)
        if not cell:
            continue
        if re.fullmatch(r"(編號|項次|序號|序|No\.?|no\.?)", cell):
            has_serial_col = True
            continue
        target = match_header_column(cell)
        if target and target not in used_targets:
            mapping[idx] = target
            used_targets.add(target)

    if len(mapping) >= 2 and "設置地點/路段" in used_targets:
        return mapping
    if len(mapping) >= 3:
        return mapping
    if "設置地點/路段" in used_targets and (has_serial_col or len(row) == 1):
        return mapping
    return None


def is_mobile_pdf(meta: PdfRecordMeta) -> bool:
    """過濾綜合公告內明確標示僅為固定式、區間測速或科技執法的附件。"""
    name = meta.attachment_name
    has_mobile_kw = ("移動式" in name) or ("非固定式" in name)
    has_fixed_only_kw = any(k in name for k in ("固定式", "區間平均速率", "區間測速", "科技執法"))
    if has_fixed_only_kw and not has_mobile_kw:
        return False
    return True


def is_noise_row(record: Dict[str, str]) -> bool:
    """過濾非實際測速點位的雜訊列（空列、表頭重複、跨頁標題列、頁尾註記）。"""
    loc = record.get("設置地點/路段", "").strip()
    if not loc or len(loc) < 2:
        return True
    if loc in ("地點", "設置地點", "取締地點", "路段", "設置地點/路段", "執法地點", "測照地點", "行政區"):
        return True
    if any(k in loc for k in ("一覽表", "警察局", "取締地點", "設置地點", "執法設備", "執法地點")):
        return True
    if re.match(r"^(合計|總計|備註|註[：:\d]|說明|附件|第\d+頁|製表)", loc):
        return True
    return False


def extract_tables_from_page(page: pdfplumber.page.Page) -> List[List[List[Optional[str]]]]:
    """優先採用 lines 格線策略抽取表格，若無格線則退回預設策略（支援單欄與多欄表格）。"""
    tables = page.extract_tables(
        table_settings={
            "vertical_strategy": "lines",
            "horizontal_strategy": "lines",
            "snap_tolerance": 3,
            "join_tolerance": 3,
        }
    )
    valid_tables = [t for t in (tables or []) if t and any(len(r) >= 1 for r in t)]
    if valid_tables:
        return valid_tables

    fallback_tables = page.extract_tables() or []
    return [t for t in fallback_tables if t and any(len(r) >= 1 for r in t)]


def extract_district_from_location(location: str) -> str:
    """若原始表格無獨立行政區欄，嘗試自地點前綴擷取行政區（如「新竹市北區...」->「北區」）。"""
    m = re.match(
        r"^(?:[臺台]?[\u4e00-\u9fff]{1,2}[市縣])?([\u4e00-\u9fff]{1,3}(?:區|鄉|鎮|市))",
        location,
    )
    if m:
        candidate = m.group(1)
        if candidate not in ("市區", "工業區", "園區", "學區", "重劃區"):
            return candidate
    return ""


def extract_direction_from_location(location: str) -> str:
    """若原始表格無獨立方向欄，嘗試自地點括號內擷取方向（如「(往北)」「(北往南)」「(南向北)」）。"""
    m = re.search(
        r"[（(]([^（）()]{1,12}(?:往|向|南下|北上|東行|西行|雙向)[^（）()]{0,10})[）)]",
        location,
    )
    if m:
        return m.group(1).strip()
    return ""


def detect_district_banner(cleaned_row: List[str]) -> Optional[str]:
    """偵測獨立成列的行政區／分局標題列（如臺北市 PDF 中的 ['大同區', '']）。"""
    non_empty = [c for c in cleaned_row if c]
    if len(non_empty) == 1:
        cell = non_empty[0]
        if re.fullmatch(r"[\u4e00-\u9fff]{2,5}(?:區|鄉|鎮|市|分局|大隊)", cell):
            return cell
    return None


def parse_pdf_tables(meta: PdfRecordMeta) -> Tuple[List[Dict[str, str]], bool]:
    """
    解析單一 PDF 檔案中的所有點位列，支援跨頁表頭延續。
    回傳 (點位列清單, 是否為無文字層之掃描影像型 PDF)。
    """
    pdf_path = Path(meta.file_path)
    if not pdf_path.is_absolute():
        pdf_path = BASE_DIR / pdf_path
    if not pdf_path.exists():
        return [], False

    records: List[Dict[str, str]] = []
    active_col_map: Optional[Dict[int, str]] = None
    last_district = ""
    has_any_text = False

    try:
        with pdfplumber.open(str(pdf_path)) as pdf:
            for page in pdf.pages:
                if (page.extract_text() or "").strip():
                    has_any_text = True
                tables = extract_tables_from_page(page)
                for table in tables:
                    for raw_row in table:
                        if not raw_row:
                            continue
                        cleaned_row = [clean_cell(c) for c in raw_row]
                        if not any(cleaned_row):
                            continue

                        banner = detect_district_banner(cleaned_row)
                        if banner:
                            last_district = banner
                            continue

                        new_map = detect_header_mapping(cleaned_row)
                        if new_map is not None:
                            active_col_map = new_map
                            continue

                        if not active_col_map:
                            continue

                        row_dict: Dict[str, str] = {col: "" for col in UNIFIED_COLUMNS}
                        row_dict["公文日期"] = meta.doc_date

                        for col_idx, unified_col in active_col_map.items():
                            if col_idx < len(cleaned_row):
                                val = cleaned_row[col_idx]
                                if val:
                                    if row_dict[unified_col]:
                                        row_dict[unified_col] += " " + val
                                    else:
                                        row_dict[unified_col] = val

                        if row_dict["行政區/分局"]:
                            last_district = row_dict["行政區/分局"]
                        elif last_district and row_dict["設置地點/路段"]:
                            row_dict["行政區/分局"] = last_district
                        elif not row_dict["行政區/分局"] and row_dict["設置地點/路段"]:
                            row_dict["行政區/分局"] = extract_district_from_location(
                                row_dict["設置地點/路段"]
                            )

                        if not row_dict["取締方向"] and row_dict["設置地點/路段"]:
                            row_dict["取締方向"] = extract_direction_from_location(
                                row_dict["設置地點/路段"]
                            )

                        if not row_dict["執法項目/備註"]:
                            row_dict["執法項目/備註"] = "移動式測速照相"

                        if is_noise_row(row_dict):
                            continue

                        records.append(row_dict)
    except Exception as exc:
        print(f"  [ERROR] 解析 PDF 失敗 ({pdf_path.name}): {exc}")

    return records, (not has_any_text)


def parse_primary_speed_limit(raw_limit: str) -> Optional[int]:
    """從速限字串（如 '60/40'、'50公里'、'60'）抽出主要整數速限供 App 數值判斷。"""
    if not raw_limit:
        return None
    m = re.search(r"(\d{2,3})", raw_limit)
    if m:
        val = int(m.group(1))
        if 20 <= val <= 120:
            return val
    return None


def make_camera_id(agency: str, location: str, direction: str, camera_type: str = "mobile") -> str:
    loc_norm = re.sub(r"\s+", "", location)
    dir_norm = re.sub(r"\s+", "", direction)
    raw = f"{camera_type}|{agency}|{loc_norm}|{dir_norm}"
    return hashlib.sha1(raw.encode("utf-8")).hexdigest()[:12]


def parse_float_coord(val: str) -> Optional[float]:
    try:
        num = float(val.strip())
        return num if num != 0.0 else None
    except (ValueError, AttributeError):
        return None


def infer_city_from_agency(agency: str) -> str:
    norm = normalize_agency_name(agency)
    for county in COUNTY_TO_AGENCY:
        if county in norm:
            return county
    if "國道" in norm:
        return "國道"
    return ""


def fetch_npa_fixed_cameras(session: requests.Session) -> List[Dict[str, Any]]:
    """
    從內政部警政署政府資料開放平臺（Dataset 7320）下載全台固定式測速照相資料（含 GPS 經緯度）。
    於記憶體解析，不輸出任何 CSV 檔。
    """
    print("\n[FIXED] 抓取內政部警政署「測速執法設置點」(Dataset 7320) 全台固定式測速資料...")
    download_url = NPA_FALLBACK_CSV_URL
    dataset_date = datetime.now(TZ_TAIPEI).strftime("%Y%m%d")

    try:
        meta_resp = session.get(NPA_DATASET_API_URL, verify=False, timeout=REQUEST_TIMEOUT)
        if meta_resp.status_code == 200:
            payload = meta_resp.json()
            result = payload.get("result") or {}
            mod = str(result.get("modifiedDate") or "")
            m_date = re.search(r"(\d{4})-(\d{2})-(\d{2})", mod)
            if m_date:
                dataset_date = f"{m_date.group(1)}{m_date.group(2)}{m_date.group(3)}"
            for dist in result.get("distribution") or []:
                if str(dist.get("resourceFormat", "")).upper() == "CSV" and dist.get("resourceDownloadUrl"):
                    download_url = dist["resourceDownloadUrl"]
                    break
    except Exception as exc:
        print(f"  [WARN] 查詢 data.gov.tw API 失敗，改用備援下載網址：{exc}")

    try:
        resp = session.get(download_url, verify=False, timeout=REQUEST_TIMEOUT)
        if resp.status_code != 200:
            print(f"  [ERROR] 下載固定式測速資料失敗 HTTP {resp.status_code}")
            return []
        resp.encoding = "utf-8-sig"
    except requests.RequestException as exc:
        print(f"  [ERROR] 下載固定式測速資料例外：{exc}")
        return []

    cameras: List[Dict[str, Any]] = []
    seen_keys: Set[Tuple[str, str, str]] = set()
    reader = csv.DictReader(io.StringIO(resp.text))

    for raw in reader:
        city = (raw.get("CityName") or "").strip().replace("台", "臺")
        region = (raw.get("RegionName") or "").strip()
        address = (raw.get("Address") or "").strip()
        dept = normalize_agency_name(raw.get("DeptNm") or "")
        branch = (raw.get("BranchNm") or "").strip()
        lon = parse_float_coord(raw.get("Longitude") or "")
        lat = parse_float_coord(raw.get("Latitude") or "")
        direction = (raw.get("direct") or "").strip()
        raw_limit = (raw.get("limit") or "").strip()

        # 略過第二列中文欄位說明列
        if city == "設置縣市" or address == "設置地址" or not address:
            continue

        agency = dept or COUNTY_TO_AGENCY.get(city) or (f"{city}警察局" if city else "內政部警政署")
        dedup_key = (agency, re.sub(r"\s+", "", address), re.sub(r"\s+", "", direction))
        if dedup_key in seen_keys:
            continue
        seen_keys.add(dedup_key)

        cameras.append(
            {
                "id": make_camera_id(agency, address, direction, camera_type="fixed"),
                "camera_type": "fixed",
                "agency": agency,
                "city": city or infer_city_from_agency(agency),
                "district": region or branch,
                "branch": branch,
                "location": address,
                "direction": direction,
                "speed_limit": raw_limit,
                "speed_limit_kmh": parse_primary_speed_limit(raw_limit),
                "latitude": lat,
                "longitude": lon,
                "enforcement_type": "固定式測速照相",
                "doc_date": dataset_date,
            }
        )

    print(f"  [OK] 成功載入 {len(cameras)} 筆全台固定式測速照相點位（資料更新日：{dataset_date}）")
    return cameras


def fetch_motc_tech_enforcement_cameras(session: requests.Session) -> List[Dict[str, Any]]:
    """
    從交通部智慧道路設施數位化平臺 (Digiroad) 抓取全臺科技執法設施清單（含 GPS 與違規取締項目）。
    """
    print("\n[TECH] 抓取交通部智慧道路平臺「全臺科技執法設施清單」(TrafficEnforcementCamera)...")
    cameras: List[Dict[str, Any]] = []
    seen_ids: Set[str] = set()
    page_size = 1000
    skip = 0

    while True:
        try:
            resp = session.get(
                MOTC_TECH_CAMERA_API_URL,
                params={"$top": page_size, "$skip": skip, "$format": "JSON"},
                verify=False,
                timeout=REQUEST_TIMEOUT,
            )
            if resp.status_code != 200:
                print(f"  [WARN] 科技執法 API 回傳 HTTP {resp.status_code} (skip={skip})")
                break
            data = resp.json()
        except Exception as exc:
            print(f"  [ERROR] 抓取科技執法 API 失敗 (skip={skip}): {exc}")
            break

        facility_list = data.get("FacilityList") or {}
        facilities = facility_list.get("Facilities") or []
        if not facilities:
            break

        for item in facilities:
            fac_id = str(item.get("FacilityID") or "").strip()
            city = str(item.get("CityName") or "").strip().replace("台", "臺")
            town = str(item.get("TownName") or "").strip()
            authority = str(item.get("Authority") or "").strip()
            location = str(item.get("Location") or "").strip()
            desc = str(item.get("Description") or "").strip()
            kind = str(item.get("FacilityKind") or "").strip()
            enf_types = str(item.get("EnforcementTypes") or "").strip()
            bearing = str(item.get("Bearing") or "").strip()
            raw_limit = str(item.get("SpeedLimit") or "").strip()
            lat = parse_float_coord(str(item.get("Lat") or ""))
            lon = parse_float_coord(str(item.get("Lon") or ""))
            last_upd = str(item.get("LastUpdateTime") or "")
            m_date = re.search(r"(\d{4})-(\d{2})-(\d{2})", last_upd)
            doc_date = (
                f"{m_date.group(1)}{m_date.group(2)}{m_date.group(3)}"
                if m_date
                else datetime.now(TZ_TAIPEI).strftime("%Y%m%d")
            )

            if not location and not desc:
                continue
            full_loc = f"{location}（{desc}）" if (location and desc and desc not in location) else (location or desc)
            agency = COUNTY_TO_AGENCY.get(city) or (f"{city}警察局" if city else "交通部科技執法")
            if "國道" in authority or "國道" in city:
                agency = "國道公路警察局"

            cam_id = (
                hashlib.sha1(f"tech|{fac_id}".encode("utf-8")).hexdigest()[:12]
                if fac_id
                else make_camera_id(agency, full_loc, bearing, camera_type="tech_enforcement")
            )
            if cam_id in seen_ids:
                continue
            seen_ids.add(cam_id)

            enforcement_label = " / ".join(p for p in [kind, enf_types] if p) or "科技執法"
            cameras.append(
                {
                    "id": cam_id,
                    "camera_type": "tech_enforcement",
                    "facility_kind": kind or "科技執法",
                    "agency": agency,
                    "city": city or infer_city_from_agency(agency),
                    "district": town or authority,
                    "branch": authority,
                    "location": full_loc,
                    "direction": bearing,
                    "speed_limit": raw_limit,
                    "speed_limit_kmh": parse_primary_speed_limit(raw_limit),
                    "latitude": lat,
                    "longitude": lon,
                    "enforcement_type": enforcement_label,
                    "doc_date": doc_date,
                }
            )

        if len(facilities) < page_size:
            break
        skip += page_size
        polite_sleep()

    print(f"  [OK] 成功載入 {len(cameras)} 筆全臺科技執法點位")
    return cameras


def load_noise_enforcement_cameras() -> List[Dict[str, Any]]:
    """
    載入聲音照相（噪音科技執法，含固定式 noise_fixed 與流動式 noise_mobile）維護檔。
    """
    if not NOISE_MANUAL_PATH.exists():
        return []
    try:
        raw_payload = json.loads(NOISE_MANUAL_PATH.read_text(encoding="utf-8"))
        raw_list = raw_payload.get("cameras") or []
    except Exception as exc:
        print(f"  [WARN] 讀取 {NOISE_MANUAL_PATH.name} 失敗：{exc}")
        return []

    cameras: List[Dict[str, Any]] = []
    seen_ids: Set[str] = set()
    for item in raw_list:
        ctype = item.get("camera_type") or "noise_fixed"
        if ctype not in ("noise_fixed", "noise_mobile"):
            ctype = "noise_fixed"
        agency = normalize_agency_name(item.get("agency") or "地方政府環境保護局")
        city = (item.get("city") or infer_city_from_agency(agency)).replace("台", "臺")
        district = str(item.get("district") or "").strip()
        location = str(item.get("location") or "").strip()
        direction = str(item.get("direction") or "").strip()
        raw_limit = str(item.get("speed_limit") or "").strip()
        speed_kmh = parse_primary_speed_limit(raw_limit)
        noise_db = item.get("noise_limit_db")
        if noise_db is None and speed_kmh is not None:
            noise_db = 86 if speed_kmh <= 50 else 90
        lat = parse_float_coord(str(item.get("latitude") or "")) if item.get("latitude") is not None else None
        lon = parse_float_coord(str(item.get("longitude") or "")) if item.get("longitude") is not None else None
        doc_date = str(item.get("doc_date") or datetime.now(TZ_TAIPEI).strftime("%Y%m%d")).strip()
        enf_type = str(item.get("enforcement_type") or (
            "固定式聲音照相（噪音科技執法）" if ctype == "noise_fixed" else "移動式聲音照相（噪音科技執法）"
        )).strip()

        if not location:
            continue
        cam_id = make_camera_id(f"{agency}|{district}", location, direction, camera_type=ctype)
        if cam_id in seen_ids:
            continue
        seen_ids.add(cam_id)

        cameras.append(
            {
                "id": cam_id,
                "camera_type": ctype,
                "agency": agency,
                "city": city,
                "district": district,
                "branch": "",
                "location": location,
                "direction": direction,
                "speed_limit": raw_limit,
                "speed_limit_kmh": speed_kmh,
                "noise_limit_db": noise_db,
                "latitude": lat,
                "longitude": lon,
                "enforcement_type": enf_type,
                "doc_date": doc_date,
            }
        )

    print(f"  [OK] 成功載入 {len(cameras)} 筆噪音執法（聲音照相）點位")
    return cameras


def export_unified_databases(
    fixed_cameras: List[Dict[str, Any]],
    tech_cameras: List[Dict[str, Any]],
    mobile_cameras: List[Dict[str, Any]],
    noise_cameras: List[Dict[str, Any]],
) -> None:
    """輸出各分類 JSON，以及「固定式＋科技執法＋移動式＋噪音執法」全台整合 JSON / Markdown 總表。"""
    now = datetime.now(TZ_TAIPEI)
    now_str = now.strftime("%Y-%m-%d %H:%M:%S %z")
    now_iso = now.isoformat(timespec="seconds")

    noise_fixed_count = sum(1 for c in noise_cameras if c["camera_type"] == "noise_fixed")
    noise_mobile_count = sum(1 for c in noise_cameras if c["camera_type"] == "noise_mobile")

    # 1. 獨立固定式 JSON
    fixed_payload = {
        "schema_version": "2.2",
        "updated_at": now_iso,
        "source": "內政部警政署 政府資料開放平臺 (Dataset 7320)",
        "total_count": len(fixed_cameras),
        "cameras": fixed_cameras,
    }
    OUTPUT_FIXED_JSON_PATH.write_text(
        json.dumps(fixed_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # 2. 獨立科技執法 JSON
    tech_payload = {
        "schema_version": "2.2",
        "updated_at": now_iso,
        "source": "交通部智慧道路設施數位化平臺 (Digiroad TrafficEnforcementCamera)",
        "total_count": len(tech_cameras),
        "cameras": tech_cameras,
    }
    OUTPUT_TECH_JSON_PATH.write_text(
        json.dumps(tech_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # 3. 獨立噪音執法 JSON
    noise_payload = {
        "schema_version": "2.2",
        "updated_at": now_iso,
        "source": "各縣市環境保護局公開公告彙整（noise_cameras_manual.json）",
        "total_count": len(noise_cameras),
        "noise_fixed_count": noise_fixed_count,
        "noise_mobile_count": noise_mobile_count,
        "cameras": noise_cameras,
    }
    OUTPUT_NOISE_JSON_PATH.write_text(
        json.dumps(noise_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # 4. 全台整合 JSON
    all_cameras = fixed_cameras + tech_cameras + mobile_cameras + noise_cameras
    by_agency_stats: Dict[str, Dict[str, Any]] = {}
    for cam in all_cameras:
        ag = cam["agency"]
        if ag not in by_agency_stats:
            by_agency_stats[ag] = {
                "name": ag,
                "city": cam.get("city") or infer_city_from_agency(ag),
                "fixed_count": 0,
                "tech_enforcement_count": 0,
                "mobile_count": 0,
                "noise_fixed_count": 0,
                "noise_mobile_count": 0,
                "total_count": 0,
                "latest_doc_date": "",
            }
        stat = by_agency_stats[ag]
        ct = cam["camera_type"]
        if ct == "fixed":
            stat["fixed_count"] += 1
        elif ct == "tech_enforcement":
            stat["tech_enforcement_count"] += 1
        elif ct == "noise_fixed":
            stat["noise_fixed_count"] += 1
        elif ct == "noise_mobile":
            stat["noise_mobile_count"] += 1
        else:
            stat["mobile_count"] += 1
        stat["total_count"] += 1
        d = cam.get("doc_date") or ""
        if d.isdigit() and d > stat["latest_doc_date"]:
            stat["latest_doc_date"] = d

    agencies_list = sorted(by_agency_stats.values(), key=lambda x: x["name"])
    unified_payload = {
        "schema_version": "2.2",
        "updated_at": now_iso,
        "total_count": len(all_cameras),
        "fixed_count": len(fixed_cameras),
        "tech_enforcement_count": len(tech_cameras),
        "mobile_count": len(mobile_cameras),
        "noise_fixed_count": noise_fixed_count,
        "noise_mobile_count": noise_mobile_count,
        "agency_count": len(agencies_list),
        "sources": {
            "fixed": "內政部警政署 政府資料開放平臺 (Dataset 7320，含 GPS 座標)",
            "tech_enforcement": "交通部智慧道路設施數位化平臺 (Digiroad TrafficEnforcementCamera，含 GPS 與取締項目)",
            "mobile": "各縣市警察局交通警察大隊公開公告 PDF",
            "noise": "各縣市環境保護局公開公告聲音照相彙整 (noise_cameras_manual.json)",
        },
        "agencies": agencies_list,
        "cameras": all_cameras,
    }
    OUTPUT_ALL_JSON_PATH.write_text(
        json.dumps(unified_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    # 5. 全台整合 Markdown 總表
    md_lines: List[str] = [
        "# 台灣全區「固定式＋科技執法＋移動式＋噪音執法」整合總表",
        "",
        f"- **更新時間**：{now_str}",
        f"- **涵蓋管轄機關數**：{len(agencies_list)} 個",
        f"- **總點位數（去重後）**：{len(all_cameras)} 筆（固定式 {len(fixed_cameras)} ＋ 科技執法 {len(tech_cameras)} ＋ 移動式 {len(mobile_cameras)} ＋ 噪音固定 {noise_fixed_count} ＋ 噪音流動 {noise_mobile_count}）",
        "- **App 整合資料檔**：`all_speed_cameras.json`",
        "",
        "## 各管轄機關統計總覽",
        "",
        "| 管轄機關 | 固定式 | 科技執法 | 移動式 | 噪音(固定) | 噪音(流動) | 合計 | 最新資料日期 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]
    for st in agencies_list:
        md_lines.append(
            f"| {escape_md_cell(st['name'])} | {st['fixed_count']} | {st['tech_enforcement_count']} "
            f"| {st['mobile_count']} | {st['noise_fixed_count']} | {st['noise_mobile_count']} "
            f"| {st['total_count']} | {st['latest_doc_date'] or '-'} |"
        )
    md_lines.append("")

    grouped_all: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for cam in all_cameras:
        grouped_all[cam["agency"]].append(cam)

    type_labels = {
        "fixed": "固定式",
        "tech_enforcement": "科技執法",
        "mobile": "移動式",
        "noise_fixed": "噪音(固定)",
        "noise_mobile": "噪音(流動)",
    }

    for agency in sorted(grouped_all.keys()):
        cams = grouped_all[agency]
        md_lines.extend(
            [
                f"## {agency}（共 {len(cams)} 筆）",
                "",
                "| 類型 | 行政區/分局 | 設置地點/路段 | 取締方向 | 速限(km/h) | 執法項目 | 緯度 | 經度 | 更新日期 |",
                "| :---: | :--- | :--- | :--- | :---: | :--- | :---: | :---: | :---: |",
            ]
        )
        for cam in cams:
            ctype = type_labels.get(cam["camera_type"], cam["camera_type"])
            lat_s = f"{cam['latitude']:.6f}" if cam.get("latitude") is not None else "-"
            lon_s = f"{cam['longitude']:.6f}" if cam.get("longitude") is not None else "-"
            md_lines.append(
                "| "
                + " | ".join(
                    [
                        ctype,
                        escape_md_cell(cam.get("district") or cam.get("branch") or ""),
                        escape_md_cell(cam.get("location") or ""),
                        escape_md_cell(cam.get("direction") or ""),
                        escape_md_cell(cam.get("speed_limit") or ""),
                        escape_md_cell(cam.get("enforcement_type") or ""),
                        lat_s,
                        lon_s,
                        escape_md_cell(cam.get("doc_date") or ""),
                    ]
                )
                + " |"
            )
        md_lines.append("")

    OUTPUT_ALL_MD_PATH.write_text("\n".join(md_lines), encoding="utf-8")
    print(f"[DONE] 已輸出全台整合總表：{OUTPUT_ALL_MD_PATH}")
    print(f"       已輸出全台整合 JSON：{OUTPUT_ALL_JSON_PATH}")
    print(f"       已輸出固定式 JSON  ：{OUTPUT_FIXED_JSON_PATH}")
    print(f"       已輸出科技執法 JSON：{OUTPUT_TECH_JSON_PATH}")
    print(f"       已輸出噪音執法 JSON：{OUTPUT_NOISE_JSON_PATH}")
    print(
        f"       全台合計：{len(all_cameras)} 筆"
        f"（固定式 {len(fixed_cameras)} + 科技執法 {len(tech_cameras)} + 移動式 {len(mobile_cameras)} + 噪音固定 {noise_fixed_count} + 噪音流動 {noise_mobile_count}）"
    )


# =========================
# 輸出 Markdown 與 JSON
# =========================
def escape_md_cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ").strip() or "-"


def export_markdown_and_json(
    grouped_records: Dict[str, List[Dict[str, str]]],
    total_pdfs_scanned: int,
    mobile_pdfs_parsed: int,
) -> List[Dict[str, Any]]:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    now = datetime.now(TZ_TAIPEI)
    now_str = now.strftime("%Y-%m-%d %H:%M:%S %z")
    now_iso = now.isoformat(timespec="seconds")

    total_rows = sum(len(rows) for rows in grouped_records.values())

    # 1. 輸出 Markdown
    lines: List[str] = [
        "# 台灣各縣市「移動式／非固定式測速照相」執法地點總表",
        "",
        f"- **更新時間**：{now_str}",
        f"- **涵蓋管轄機關數**：{len(grouped_records)} 個",
        f"- **總點位筆數（去重後）**：{total_rows} 筆",
        f"- **掃描 PDF 總數**：{total_pdfs_scanned} 份（納入解析之移動式／非固定式相關 PDF：{mobile_pdfs_parsed} 份）",
        "- **App 結構化資料檔**：`all_mobile_speed_cameras.json`",
        "",
    ]

    if grouped_records:
        lines.extend(
            [
                "## 各管轄機關統計總覽",
                "",
                "| 管轄機關 | 點位筆數 | 最新公文日期 |",
                "| :--- | ---: | :---: |",
            ]
        )
        for agency in sorted(grouped_records.keys()):
            rows = grouped_records[agency]
            dates = [r.get("公文日期", "") for r in rows if r.get("公文日期", "").isdigit()]
            latest_date = max(dates) if dates else "-"
            lines.append(f"| {escape_md_cell(agency)} | {len(rows)} | {latest_date} |")
        lines.append("")

        for agency in sorted(grouped_records.keys()):
            rows = grouped_records[agency]
            lines.extend(
                [
                    f"## {agency}（共 {len(rows)} 筆）",
                    "",
                    "| " + " | ".join(UNIFIED_COLUMNS) + " |",
                    "| :--- | :--- | :--- | :---: | :--- | :---: |",
                ]
            )
            for row in rows:
                cells = [escape_md_cell(row.get(col, "")) for col in UNIFIED_COLUMNS]
                lines.append("| " + " | ".join(cells) + " |")
            lines.append("")
    else:
        lines.extend(
            [
                "> 目前未解析到任何移動式／非固定式測速照相表格資料。",
                "",
            ]
        )

    OUTPUT_MD_PATH.write_text("\n".join(lines), encoding="utf-8")

    # 2. 輸出 App 專用 JSON
    agencies_summary: List[Dict[str, Any]] = []
    cameras_list: List[Dict[str, Any]] = []

    for agency in sorted(grouped_records.keys()):
        rows = grouped_records[agency]
        dates = [r.get("公文日期", "") for r in rows if r.get("公文日期", "").isdigit()]
        agencies_summary.append(
            {
                "name": agency,
                "count": len(rows),
                "latest_doc_date": max(dates) if dates else None,
            }
        )
        for row in rows:
            loc = row.get("設置地點/路段", "").strip()
            direction = row.get("取締方向", "").strip()
            raw_limit = row.get("速限(km/h)", "").strip()
            cameras_list.append(
                {
                    "id": make_camera_id(agency, loc, direction, camera_type="mobile"),
                    "camera_type": "mobile",
                    "agency": agency,
                    "city": infer_city_from_agency(agency),
                    "district": row.get("行政區/分局", "").strip(),
                    "branch": "",
                    "location": loc,
                    "direction": direction,
                    "speed_limit": raw_limit,
                    "speed_limit_kmh": parse_primary_speed_limit(raw_limit),
                    "latitude": None,
                    "longitude": None,
                    "enforcement_type": row.get("執法項目/備註", "").strip(),
                    "doc_date": row.get("公文日期", "").strip(),
                }
            )

    json_payload: Dict[str, Any] = {
        "schema_version": "1.0",
        "updated_at": now_iso,
        "agency_count": len(agencies_summary),
        "total_count": len(cameras_list),
        "agencies": agencies_summary,
        "cameras": cameras_list,
    }
    OUTPUT_JSON_PATH.write_text(
        json.dumps(json_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    print(f"\n[DONE] 已輸出移動式 Markdown 總表：{OUTPUT_MD_PATH}")
    print(f"       已輸出移動式 JSON 檔：{OUTPUT_JSON_PATH}")
    print(f"       移動式管轄機關數：{len(grouped_records)}，總點位數：{total_rows}")
    return cameras_list


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="爬取台灣各縣市移動式／非固定式測速照相公告 PDF 並輸出 Markdown 與 JSON。"
    )
    parser.add_argument(
        "--ntpc-pages",
        type=int,
        default=DEFAULT_NTPC_PAGES,
        help=f"新北市警政公告翻頁數（每頁 60 筆，預設 {DEFAULT_NTPC_PAGES} 頁）",
    )
    parser.add_argument(
        "--taipei-pages",
        type=int,
        default=DEFAULT_TAIPEI_PAGES,
        help=f"臺北市電子公告欄翻頁數（每頁 20 筆，預設 {DEFAULT_TAIPEI_PAGES} 頁）",
    )
    parser.add_argument(
        "--parse-only",
        action="store_true",
        help="僅重新解析本機已下載的 PDF 並產出 Markdown 與 JSON（不連網爬蟲）",
    )
    return parser.parse_args()


def load_archived_metadata() -> List[PdfRecordMeta]:
    if not METADATA_PATH.exists():
        return []
    raw_list = json.loads(METADATA_PATH.read_text(encoding="utf-8"))
    records: List[PdfRecordMeta] = []
    for item in raw_list:
        p = Path(item["file_path"])
        if not p.is_absolute():
            p = BASE_DIR / p
        if p.exists():
            meta = PdfRecordMeta(**item)
            meta.file_path = str(p)
            records.append(meta)
    return records


def main() -> None:
    args = parse_args()

    if args.parse_only:
        print("[PARSE-ONLY] 讀取本機已歸檔 PDF 中繼資料...")
        archived_metas = load_archived_metadata()
    else:
        session = create_session()
        ntpc_anns = scrape_ntpc_announcements(session, max_pages=args.ntpc_pages)
        ntpc_tech_anns = scrape_ntpc_tech_board(session)
        taipei_anns = scrape_taipei_announcements(session, max_pages=args.taipei_pages)
        all_anns = ntpc_tech_anns + taipei_anns + ntpc_anns
        archived_metas = download_and_archive_pdfs(session, all_anns)

    print("\n[5/5] 解析 PDF 表格並整合輸出 Markdown 與 JSON...")
    # 依公文日期由新到舊排序，每個機關僅採用最新有效公文日期之點位清單，避免舊版廢止點位混入
    sorted_metas = sorted(
        archived_metas,
        key=lambda m: (m.doc_date if m.doc_date.isdigit() else "00000000"),
        reverse=True,
    )

    dedup_keys: Set[Tuple[str, str, str]] = set()
    grouped_records: Dict[str, List[Dict[str, str]]] = defaultdict(list)
    agency_active_date: Dict[str, str] = {}

    mobile_pdfs_parsed = 0
    for meta in sorted_metas:
        if not is_mobile_pdf(meta):
            print(f"  [SKIP-FIXED-PDF] 略過純固定式／科技執法附件：{meta.agency}/{meta.attachment_name}")
            continue

        # 若該機關已成功解析過更新日期的完整點位表，略過更早日期的舊版表
        if (
            meta.agency in agency_active_date
            and meta.doc_date.isdigit()
            and agency_active_date[meta.agency].isdigit()
            and meta.doc_date < agency_active_date[meta.agency]
        ):
            print(
                f"  [SKIP-OLDER-PDF] {meta.agency} 已有更新版 ({agency_active_date[meta.agency]})，"
                f"略過舊版：{Path(meta.file_path).name}"
            )
            continue

        mobile_pdfs_parsed += 1
        rows, is_scanned = parse_pdf_tables(meta)
        if is_scanned:
            print(f"  [SKIP-SCANNED-PDF] 掃描影像型 PDF（無內嵌文字層）：{meta.agency}/{Path(meta.file_path).name}")
            continue

        added = 0
        for row in rows:
            key = (
                meta.agency,
                re.sub(r"\s+", "", row.get("設置地點/路段", "")),
                re.sub(r"\s+", "", row.get("取締方向", "")),
            )
            if key in dedup_keys:
                continue
            dedup_keys.add(key)
            grouped_records[meta.agency].append(row)
            added += 1

        if added > 0 and meta.agency not in agency_active_date:
            agency_active_date[meta.agency] = meta.doc_date

        print(f"  [PARSED] {meta.agency}/{Path(meta.file_path).name} -> 抽出 {len(rows)} 筆，新增 {added} 筆")

    mobile_cameras = export_markdown_and_json(
        grouped_records=grouped_records,
        total_pdfs_scanned=len(archived_metas),
        mobile_pdfs_parsed=mobile_pdfs_parsed,
    )

    api_session = create_session()
    if args.parse_only and OUTPUT_FIXED_JSON_PATH.exists():
        fixed_cameras = json.loads(OUTPUT_FIXED_JSON_PATH.read_text(encoding="utf-8")).get("cameras", [])
    else:
        fixed_cameras = fetch_npa_fixed_cameras(api_session)

    if args.parse_only and OUTPUT_TECH_JSON_PATH.exists():
        tech_cameras = json.loads(OUTPUT_TECH_JSON_PATH.read_text(encoding="utf-8")).get("cameras", [])
    else:
        tech_cameras = fetch_motc_tech_enforcement_cameras(api_session)

    noise_cameras = load_noise_enforcement_cameras()

    export_unified_databases(
        fixed_cameras=fixed_cameras,
        tech_cameras=tech_cameras,
        mobile_cameras=mobile_cameras,
        noise_cameras=noise_cameras,
    )


if __name__ == "__main__":
    main()
