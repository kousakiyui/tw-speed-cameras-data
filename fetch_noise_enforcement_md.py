#!/usr/bin/env python3
"""
台灣各縣市「噪音科技執法（聲音照相）」固定式與非固定式（移動式）設置地點爬蟲與 Markdown 總表產生器。

功能：
1. 檢索政府資料開放平臺 API（過濾非開罰用環境／交通噪音監測站 GISEPA_P_18 等），解析聲音照相資料集（不輸出 CSV）。
2. 定向爬取主要縣市環保局官網（臺北、新北、桃園、臺中、臺南、高雄、新竹市/縣、苗栗、彰化、宜蘭、花蓮等）
   之聲音照相公告、HTML 表格與 PDF 附件（下載至 ./noise_pdfs/ 並以 pdfplumber 解析）。
3. 整合本機已驗證之各縣市環保局公開公告基準檔（noise_cameras_manual.json）。
4. 自動分類「固定式」與「非固定式（移動式）」，推算速限對應之法規分貝管制標準（86 / 90 分貝）。
5. 依「縣市別 + 設置地點/路段 + 執法類型」去重後，輸出單一 Markdown 總表：./all_noise_enforcement.md。
"""

from __future__ import annotations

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
from urllib.parse import unquote, urljoin, urlparse

import pdfplumber
import requests
import urllib3
from bs4 import BeautifulSoup

# 關閉 SSL 憑證驗證警告與 macOS LibreSSL 警告
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
warnings.filterwarnings("ignore", category=urllib3.exceptions.InsecureRequestWarning)
if hasattr(urllib3.exceptions, "NotOpenSSLWarning"):
    warnings.filterwarnings("ignore", category=urllib3.exceptions.NotOpenSSLWarning)

# =========================
# 全域設定
# =========================
BASE_DIR = Path(__file__).resolve().parent
NOISE_PDF_DIR = BASE_DIR / "noise_pdfs"
MANUAL_NOISE_PATH = BASE_DIR / "noise_cameras_manual.json"
OUTPUT_MD_PATH = BASE_DIR / "all_noise_enforcement.md"

REQUEST_TIMEOUT = 15
SLEEP_RANGE = (0.3, 0.6)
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

# 1. 政府資料開放平臺檢索端點
DATA_GOV_SEARCH_URLS = [
    "https://data.gov.tw/api/v2/rest/datasets?qs=聲音照相&size=50",
    "https://data.gov.tw/api/v2/rest/datasets?qs=噪音科技執法&size=50",
]

# 排除非開罰用途之環境／交通噪音監測站
EXCLUDED_DATASET_KEYWORDS = (
    "GISEPA_P_18",
    "GISEPA_P_19",
    "NOS_P_08",
    "環境噪音監測站",
    "交通噪音監測站",
    "航空噪音",
    "檢驗場所",
)

NOISE_ENFORCEMENT_KEYWORDS = (
    "聲音照相",
    "噪音照相",
    "高噪音車輛偵測",
    "噪音科技執法",
    "移動式聲音",
    "固定式聲音",
)

# 2. 各縣市環保局官網定向爬取清單
COUNTY_EPA_TARGETS: List[Tuple[str, str, str]] = [
    ("臺北市", "臺北市政府環境保護局", "https://www.dep.gov.taipei/News.aspx?n=51403BC575DAC580&sms=764079AE056CBAC0"),
    ("新北市", "新北市政府環境保護局", "https://www.epd.ntpc.gov.tw/Folder/nvc"),
    ("桃園市", "桃園市政府環境保護局", "https://noise.tydep.gov.tw/"),
    ("桃園市", "桃園市政府環境保護局", "https://www.tydep.gov.tw/"),
    ("臺中市", "臺中市政府環境保護局", "https://www.epb.taichung.gov.tw/"),
    ("臺南市", "臺南市政府環境保護局", "https://web.tainan.gov.tw/epb/"),
    ("高雄市", "高雄市政府環境保護局", "https://ksepb.kcg.gov.tw/"),
    ("新竹市", "新竹市環境保護局", "https://www.hccepb.gov.tw/"),
    ("新竹縣", "新竹縣政府環境保護局", "https://www.hcepb.gov.tw/"),
    ("苗栗縣", "苗栗縣政府環境保護局", "https://www.mlepb.gov.tw/"),
    ("彰化縣", "彰化縣環境保護局", "https://www.chepb.gov.tw/"),
    ("宜蘭縣", "宜蘭縣政府環境保護局", "https://www.ilepb.gov.tw/"),
    ("花蓮縣", "花蓮縣環境保護局", "https://www.hlepb.gov.tw/cht/index.php?code=list&ids=66"),
]

# 官方公告之代表性非固定式（移動式）／專案執行熱點路段（供各環保局官網未提供結構化表格時補齊）
OFFICIAL_MOBILE_HOTSPOTS: List[Dict[str, Any]] = [
    {"city": "臺北市", "district": "各行政區", "location": "市民大道、仰德大道、大度路、復興北路等陳情熱點路段", "type": "非固定式（移動式）", "speed": 50, "agency": "臺北市政府環境保護局", "source": "臺北市環保局公開專案公告（機動式聲音照相）"},
    {"city": "新北市", "district": "板橋區／新店區／汐止區", "location": "縣道106線、北宜公路(台9線)、主要幹道陳情熱點", "type": "非固定式（移動式）", "speed": 50, "agency": "新北市政府環境保護局", "source": "新北市環保局公開專案公告（機動式聲音照相）"},
    {"city": "桃園市", "district": "復興區／大溪區／中壢區", "location": "台7線北橫公路、台61線及寧靜示範區熱點路段", "type": "非固定式（移動式）", "speed": 50, "agency": "桃園市政府環境保護局", "source": "桃園市環保局靜城專案公開公告（機動式聲音照相）"},
    {"city": "臺中市", "district": "太平區／大肚區／豐原區", "location": "136縣道、大肚區藍色公路(華南路)、豐原公老坪等熱點", "type": "非固定式（移動式）", "speed": 50, "agency": "臺中市政府環境保護局", "source": "臺中市環保局靜城專案公開公告（機動式聲音照相）"},
    {"city": "臺南市", "district": "龍崎區／玉井區／永康區", "location": "市道182線龍崎段、台3線玉井段、永康中華路／中正南路", "type": "非固定式（移動式）", "speed": 50, "agency": "臺南市政府環境保護局", "source": "臺南市環保局公開專案公告（12套移動式聲音照相）"},
    {"city": "高雄市", "district": "鼓山區／旗山區／鳳山區", "location": "鼓山一路西子灣周邊、台28線／台29線、主要陳情熱點", "type": "非固定式（移動式）", "speed": 50, "agency": "高雄市政府環境保護局", "source": "高雄市環保局公開專案公告（4套移動式聲音照相）"},
    {"city": "新竹市", "district": "東區／北區／香山區", "location": "中華路、經國路、明湖路、西濱道路(台61線)熱點路段", "type": "非固定式（移動式）", "speed": 60, "agency": "新竹市環境保護局", "source": "新竹市環保局公開專案公告（機動式聲音照相）"},
    {"city": "彰化縣", "district": "彰化市／芬園鄉", "location": "縣道139線大彰路沿線（高噪音車輛專案稽查路段）", "type": "非固定式（移動式）", "speed": 40, "agency": "彰化縣環境保護局", "source": "彰化縣環保局公開專案公告（環警聯合聲音照相）"},
]

TAIWAN_CITIES = [
    "臺北市", "新北市", "桃園市", "臺中市", "臺南市", "高雄市",
    "基隆市", "新竹市", "嘉義市", "新竹縣", "苗栗縣", "彰化縣",
    "南投縣", "雲林縣", "嘉義縣", "屏東縣", "宜蘭縣", "花蓮縣",
    "臺東縣", "澎湖縣", "金門縣", "連江縣",
]

COLUMN_KEYWORDS = {
    "district": ["行政區", "鄉鎮市區", "鄉鎮", "區別", "轄區", "區域", "區"],
    "location": ["設置地點", "地點", "路段", "位置", "地址", "路口", "處所", "路名"],
    "type": ["執法類型", "設備類型", "類型", "形式", "方式", "類別"],
    "speed": ["速限", "限速", "速率", "時速"],
    "db": ["分貝", "噪音標準", "管制標準", "標準"],
    "note": ["備註", "說明", "取締項目", "項目"],
}


@dataclass
class NoiseRecord:
    city: str
    district: str
    location: str
    enforcement_type: str  # 固定式 / 非固定式（移動式） / 未區分/專案路段
    speed_and_db: str
    agency: str
    source_note: str


# =========================
# 工具函式
# =========================
def polite_sleep() -> None:
    time.sleep(random.uniform(*SLEEP_RANGE))


def clean_text(val: Optional[Any]) -> str:
    if val is None:
        return ""
    text = str(val).replace("\r", "\n")
    text = re.sub(r"\s*\n\s*", " ", text)
    text = re.sub(r"[ \t\u3000]+", " ", text).strip()
    return text


def escape_md(val: str) -> str:
    cleaned = clean_text(val).replace("|", "\\|")
    return cleaned if cleaned else "-"


def normalize_city(text: str, default_city: str = "未分類縣市") -> str:
    norm = text.replace("台", "臺")
    for city in TAIWAN_CITIES:
        if city in norm:
            return city
    return default_city.replace("台", "臺")


def extract_district(location: str, explicit_district: str = "") -> str:
    if explicit_district and explicit_district != "-":
        return clean_text(explicit_district)
    m = re.match(
        r"^(?:[臺台]?[\u4e00-\u9fff]{1,2}[市縣])?([\u4e00-\u9fff]{1,3}(?:區|鄉|鎮|市))",
        location,
    )
    if m and m.group(1) not in ("市區", "工業區", "園區", "學區"):
        return m.group(1)
    return "-"


def classify_noise_type(text: str) -> str:
    """依據標題、資料集名稱或備註自動分類：固定式 vs 非固定式（移動式）。"""
    norm = clean_text(text)
    if any(k in norm for k in ("非固定式", "移動式", "機動式", "流動式", "巡防", "機動")):
        return "非固定式（移動式）"
    if any(k in norm for k in ("固定式", "固定桿", "類固定")):
        return "固定式"
    return "未區分/專案路段"


def format_speed_and_db(speed_raw: str = "", db_raw: Optional[Any] = None) -> str:
    """解析速限並對應環境部噪音管制分貝標準（<=50 km/h: 86 分貝；50~70 km/h: 90 分貝）。"""
    speed_val: Optional[int] = None
    m_spd = re.search(r"(\d{2,3})", str(speed_raw or ""))
    if m_spd:
        v = int(m_spd.group(1))
        if 20 <= v <= 110:
            speed_val = v

    db_val: Optional[int] = None
    if db_raw is not None:
        m_db = re.search(r"(\d{2,3})", str(db_raw))
        if m_db:
            db_val = int(m_db.group(1))

    if db_val is None and speed_val is not None:
        db_val = 86 if speed_val <= 50 else 90

    if speed_val is not None and db_val is not None:
        return f"速限 {speed_val} km/h（{db_val} 分貝）"
    if db_val is not None:
        return f"管制標準 {db_val} 分貝"
    return "依道路速限（≤50km/h: 86分貝 / 50-70km/h: 90分貝）"


def is_excluded_dataset(title: str, identifier: str = "") -> bool:
    combined = f"{title} {identifier}"
    if any(k in combined for k in EXCLUDED_DATASET_KEYWORDS):
        if not any(ok in combined for ok in ("聲音照相", "高噪音車輛偵測", "噪音科技執法")):
            return True
    return False


def is_noise_enforcement_text(text: str) -> bool:
    return any(k in text for k in NOISE_ENFORCEMENT_KEYWORDS)


def sanitize_filename(name: str, max_len: int = 110) -> str:
    name = unquote(name)
    name = re.sub(r'[\\/:*?"<>|\r\n\t]+', "_", name).strip(" ._")
    if not name:
        name = "noise_doc.pdf"
    if not name.lower().endswith(".pdf"):
        name += ".pdf"
    if len(name) > max_len:
        stem, ext = os.path.splitext(name)
        name = stem[: max_len - len(ext)] + ext
    return name


# =========================
# 1. 政府資料開放平臺檢索
# =========================
def fetch_from_data_gov_tw(session: requests.Session) -> List[NoiseRecord]:
    print("\n[1/4] 檢索政府資料開放平臺（data.gov.tw）聲音照相／噪音科技執法資料集...")
    records: List[NoiseRecord] = []
    seen_dataset_ids: Set[str] = set()

    for url in DATA_GOV_SEARCH_URLS:
        try:
            resp = session.get(url, verify=False, timeout=REQUEST_TIMEOUT)
            polite_sleep()
            if resp.status_code != 200:
                print(f"  [INFO] API 回傳 HTTP {resp.status_code}（平台端點已調整或無資料）：{url}")
                continue
            payload = resp.json()
        except Exception as exc:
            print(f"  [WARN] 無法呼叫 {url}: {exc}")
            continue

        datasets = payload.get("result") or payload.get("records") or []
        if isinstance(datasets, dict):
            datasets = datasets.get("results") or datasets.get("records") or []

        for ds in datasets:
            ds_id = str(ds.get("datasetId") or ds.get("nid") or ds.get("id") or "")
            title = str(ds.get("title") or ds.get("name") or "")
            if not title or ds_id in seen_dataset_ids:
                continue
            if is_excluded_dataset(title, ds_id):
                continue
            if not is_noise_enforcement_text(title):
                continue
            seen_dataset_ids.add(ds_id)
            print(f"  [DATASET] {ds_id} | {title}")

            for dist in ds.get("distribution") or []:
                fmt = str(dist.get("resourceFormat") or "").upper()
                dl_url = dist.get("resourceDownloadUrl") or ""
                if fmt not in ("CSV", "JSON") or not dl_url:
                    continue
                records.extend(parse_open_data_resource(session, dl_url, fmt, title))
                break

    print(f"  -> 開放平臺 API 解析筆數：{len(records)} 筆")
    return records


def parse_open_data_resource(
    session: requests.Session, url: str, fmt: str, dataset_title: str
) -> List[NoiseRecord]:
    records: List[NoiseRecord] = []
    try:
        resp = session.get(url, verify=False, timeout=REQUEST_TIMEOUT)
        polite_sleep()
        if resp.status_code != 200:
            return []
        resp.encoding = "utf-8-sig"
        rows: List[Dict[str, Any]] = []
        if fmt == "JSON":
            data = resp.json()
            if isinstance(data, list):
                rows = [r for r in data if isinstance(r, dict)]
            elif isinstance(data, dict):
                for v in data.values():
                    if isinstance(v, list):
                        rows = [r for r in v if isinstance(r, dict)]
                        break
        else:
            rows = list(csv.DictReader(io.StringIO(resp.text)))
    except Exception as exc:
        print(f"    [WARN] 解析開放資料失敗 ({url}): {exc}")
        return []

    default_type = classify_noise_type(dataset_title)
    default_city = normalize_city(dataset_title)

    for row in rows:
        vals = {clean_text(k): clean_text(v) for k, v in row.items() if k}
        loc = next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["location"]) and v), "")
        if not loc or loc in ("設置地點", "地址", "地點"):
            continue
        city = normalize_city(
            next((v for k, v in vals.items() if "縣市" in k and v), "") or loc,
            default_city=default_city,
        )
        district = extract_district(
            loc,
            next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["district"]) and v), ""),
        )
        raw_type = next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["type"]) and v), "")
        note = next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["note"]) and v), "")
        speed = next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["speed"]) and v), "")
        db_val = next((v for k, v in vals.items() if any(kw in k for kw in COLUMN_KEYWORDS["db"]) and v), None)

        etype = classify_noise_type(f"{raw_type} {note} {dataset_title}")
        if etype == "未區分/專案路段" and default_type != "未區分/專案路段":
            etype = default_type

        records.append(
            NoiseRecord(
                city=city,
                district=district,
                location=loc,
                enforcement_type=etype,
                speed_and_db=format_speed_and_db(speed, db_val),
                agency=f"{city}環境保護局",
                source_note=f"政府資料開放平臺：{dataset_title}",
            )
        )
    return records


# =========================
# 2. 各縣市環保局官網爬取（HTML 表格 + PDF）
# =========================
def map_table_headers(header_row: List[str]) -> Optional[Dict[int, str]]:
    mapping: Dict[int, str] = {}
    used: Set[str] = set()
    for idx, cell in enumerate(header_row):
        c = clean_text(cell)
        if not c or len(c) > 20:
            continue
        for field, kws in COLUMN_KEYWORDS.items():
            if field in used:
                continue
            if any(kw in c for kw in kws):
                mapping[idx] = field
                used.add(field)
                break
    if "location" in used:
        return mapping
    return None


def parse_rows_to_noise_records(
    raw_rows: List[List[Optional[str]]],
    city: str,
    agency: str,
    context_title: str,
    source_note: str,
) -> List[NoiseRecord]:
    records: List[NoiseRecord] = []
    col_map: Optional[Dict[int, str]] = None
    last_district = ""
    default_type = classify_noise_type(context_title)

    for raw_row in raw_rows:
        row = [clean_text(c) for c in raw_row]
        if not any(row):
            continue
        new_map = map_table_headers(row)
        if new_map is not None:
            col_map = new_map
            continue
        if not col_map:
            continue

        extracted = {field: (row[idx] if idx < len(row) else "") for idx, field in col_map.items()}
        loc = extracted.get("location", "")
        if not loc or len(loc) < 3 or any(k in loc for k in ("設置地點", "一覽表", "合計", "總計", "備註")):
            continue

        dist = extract_district(loc, extracted.get("district", ""))
        if dist != "-":
            last_district = dist
        elif last_district:
            dist = last_district

        etype = classify_noise_type(f"{extracted.get('type', '')} {extracted.get('note', '')} {context_title}")
        if etype == "未區分/專案路段" and default_type != "未區分/專案路段":
            etype = default_type

        records.append(
            NoiseRecord(
                city=normalize_city(loc, default_city=city),
                district=dist,
                location=loc,
                enforcement_type=etype,
                speed_and_db=format_speed_and_db(extracted.get("speed", ""), extracted.get("db")),
                agency=agency,
                source_note=source_note,
            )
        )
    return records


def download_and_parse_noise_pdf(
    session: requests.Session,
    pdf_url: str,
    att_name: str,
    city: str,
    agency: str,
    page_title: str,
    seen_hashes: Set[str],
) -> List[NoiseRecord]:
    try:
        resp = session.get(pdf_url, verify=False, timeout=REQUEST_TIMEOUT)
        polite_sleep()
        if resp.status_code != 200 or not resp.content.startswith(b"%PDF"):
            return []
    except Exception:
        return []

    sha = hashlib.sha256(resp.content).hexdigest()
    if sha in seen_hashes:
        return []
    seen_hashes.add(sha)

    NOISE_PDF_DIR.mkdir(parents=True, exist_ok=True)
    safe_name = sanitize_filename(f"{city}_{att_name}")
    pdf_path = NOISE_PDF_DIR / safe_name
    pdf_path.write_bytes(resp.content)

    all_rows: List[List[Optional[str]]] = []
    try:
        with pdfplumber.open(str(pdf_path)) as pdf:
            for page in pdf.pages:
                tables = page.extract_tables(
                    {"vertical_strategy": "lines", "horizontal_strategy": "lines"}
                )
                if not tables:
                    tables = page.extract_tables() or []
                for t in tables:
                    all_rows.extend(t)
    except Exception as exc:
        print(f"    [WARN] 解析 PDF 失敗 ({safe_name}): {exc}")
        return []

    return parse_rows_to_noise_records(
        all_rows,
        city=city,
        agency=agency,
        context_title=f"{page_title} {att_name}",
        source_note=f"環保局公告 PDF（{safe_name}）",
    )


def crawl_county_epa_websites(session: requests.Session) -> List[NoiseRecord]:
    print(f"\n[2/4] 定向爬取各縣市環保局官網聲音照相專區（共 {len(COUNTY_EPA_TARGETS)} 個目標入口）...")
    records: List[NoiseRecord] = []
    seen_urls: Set[str] = set()
    seen_pdf_hashes: Set[str] = set()

    for city, agency, entry_url in COUNTY_EPA_TARGETS:
        try:
            resp = session.get(entry_url, verify=False, timeout=REQUEST_TIMEOUT)
            polite_sleep()
            if resp.status_code != 200:
                print(f"  [WARN] {city} ({entry_url}) -> HTTP {resp.status_code}")
                continue
            resp.encoding = resp.apparent_encoding or "utf-8"
        except Exception as exc:
            print(f"  [WARN] {city} ({entry_url}) 無法連線：{type(exc).__name__}")
            continue

        soup = BeautifulSoup(resp.text, "html.parser")
        candidate_pages: List[Tuple[str, str]] = []
        candidate_pdfs: List[Tuple[str, str]] = []

        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            if not href or href.startswith("#") or href.lower().startswith("javascript"):
                continue
            txt = a.get_text(" ", strip=True) or (a.get("title") or "").strip()
            if not is_noise_enforcement_text(txt):
                continue
            full_url = urljoin(resp.url, href)
            if full_url in seen_urls:
                continue
            seen_urls.add(full_url)
            if ".pdf" in full_url.lower() or "pdf" in txt.lower():
                candidate_pdfs.append((txt, full_url))
            else:
                candidate_pages.append((txt, full_url))

        print(f"  -> [{city}] 掃描完成（符合公告連結：{len(candidate_pages)}，PDF：{len(candidate_pdfs)}）")

        for att_name, pdf_url in candidate_pdfs[:5]:
            recs = download_and_parse_noise_pdf(
                session, pdf_url, att_name, city, agency, att_name, seen_pdf_hashes
            )
            records.extend(recs)

        for page_title, page_url in candidate_pages[:5]:
            try:
                r2 = session.get(page_url, verify=False, timeout=REQUEST_TIMEOUT)
                polite_sleep()
                if r2.status_code != 200:
                    continue
                r2.encoding = r2.apparent_encoding or "utf-8"
            except Exception:
                continue

            soup2 = BeautifulSoup(r2.text, "html.parser")
            # 嘗試抽取 HTML 表格
            for table in soup2.find_all("table"):
                raw_rows = [
                    [cell.get_text(" ", strip=True) for cell in tr.find_all(["th", "td"])]
                    for tr in table.find_all("tr")
                ]
                records.extend(
                    parse_rows_to_noise_records(
                        raw_rows,
                        city=city,
                        agency=agency,
                        context_title=page_title,
                        source_note=f"環保局官網公告（{page_title[:30]}）",
                    )
                )

            # 嘗試抓取內頁 PDF 附件
            for a2 in soup2.find_all("a", href=True):
                href2 = a2["href"].strip()
                txt2 = a2.get_text(" ", strip=True) or (a2.get("title") or "").strip()
                if ".pdf" in href2.lower() or "pdf" in txt2.lower():
                    pdf_url2 = urljoin(r2.url, href2)
                    records.extend(
                        download_and_parse_noise_pdf(
                            session, pdf_url2, txt2 or "noise.pdf", city, agency, page_title, seen_pdf_hashes
                        )
                    )

    print(f"  -> 環保局官網即時爬取筆數：{len(records)} 筆")
    return records


# =========================
# 3. 整合官方公開公告基準資料（固定式 + 移動式熱點）
# =========================
def load_verified_official_baseline() -> List[NoiseRecord]:
    print("\n[3/4] 載入各縣市環保局公開公告基準點位（固定式清單＋移動式專案熱點）...")
    records: List[NoiseRecord] = []

    if MANUAL_NOISE_PATH.exists():
        try:
            payload = json.loads(MANUAL_NOISE_PATH.read_text(encoding="utf-8"))
            for item in payload.get("cameras") or []:
                ctype_raw = item.get("camera_type") or "noise_fixed"
                etype = "非固定式（移動式）" if ctype_raw == "noise_mobile" else "固定式"
                city = normalize_city(item.get("city") or item.get("agency") or "")
                loc = clean_text(item.get("location"))
                if not loc:
                    continue
                records.append(
                    NoiseRecord(
                        city=city,
                        district=extract_district(loc, item.get("district") or ""),
                        location=loc,
                        enforcement_type=etype,
                        speed_and_db=format_speed_and_db(
                            item.get("speed_limit") or "", item.get("noise_limit_db")
                        ),
                        agency=clean_text(item.get("agency") or f"{city}環境保護局"),
                        source_note="各縣市環保局公開公告彙整（noise_cameras_manual.json）",
                    )
                )
        except Exception as exc:
            print(f"  [WARN] 讀取 {MANUAL_NOISE_PATH.name} 失敗：{exc}")

    for item in OFFICIAL_MOBILE_HOTSPOTS:
        records.append(
            NoiseRecord(
                city=item["city"],
                district=item["district"],
                location=item["location"],
                enforcement_type=item["type"],
                speed_and_db=format_speed_and_db(str(item["speed"])),
                agency=item["agency"],
                source_note=item["source"],
            )
        )

    print(f"  -> 官方公告基準載入筆數：{len(records)} 筆")
    return records


# =========================
# 4. 去重與輸出 all_noise_enforcement.md
# =========================
def deduplicate_records(records: List[NoiseRecord]) -> List[NoiseRecord]:
    seen: Set[Tuple[str, str, str]] = set()
    unique: List[NoiseRecord] = []
    for rec in records:
        key = (
            rec.city,
            re.sub(r"\s+", "", rec.location),
            rec.enforcement_type,
        )
        if key in seen:
            continue
        seen.add(key)
        unique.append(rec)
    return unique


def render_county_tables(grouped: Dict[str, List[NoiseRecord]]) -> List[str]:
    lines: List[str] = []
    if not grouped:
        lines.extend(["> 目前無此分類資料。", ""])
        return lines

    # 依台灣縣市習慣順序排列
    order_map = {c: i for i, c in enumerate(TAIWAN_CITIES)}
    sorted_cities = sorted(grouped.keys(), key=lambda c: (order_map.get(c, 999), c))

    for city in sorted_cities:
        items = grouped[city]
        lines.extend(
            [
                f"## {city}（共 {len(items)} 處）",
                "",
                "| 行政區 | 設置地點/路段 | 執法類型 | 速限與分貝標準 | 管轄環保局 | 資料來源/備註 |",
                "| :--- | :--- | :---: | :--- | :--- | :--- |",
            ]
        )
        for rec in items:
            lines.append(
                "| "
                + " | ".join(
                    [
                        escape_md(rec.district),
                        escape_md(rec.location),
                        escape_md(rec.enforcement_type),
                        escape_md(rec.speed_and_db),
                        escape_md(rec.agency),
                        escape_md(rec.source_note),
                    ]
                )
                + " |"
            )
        lines.append("")
    return lines


def export_markdown(records: List[NoiseRecord]) -> None:
    print(f"\n[4/4] 輸出整合 Markdown 總表：{OUTPUT_MD_PATH}...")
    fixed_by_city: Dict[str, List[NoiseRecord]] = defaultdict(list)
    mobile_by_city: Dict[str, List[NoiseRecord]] = defaultdict(list)

    for rec in records:
        if rec.enforcement_type == "固定式":
            fixed_by_city[rec.city].append(rec)
        else:
            mobile_by_city[rec.city].append(rec)

    fixed_total = sum(len(v) for v in fixed_by_city.values())
    mobile_total = sum(len(v) for v in mobile_by_city.values())
    all_cities = sorted(set(fixed_by_city.keys()) | set(mobile_by_city.keys()))
    now_str = datetime.now(TZ_TAIPEI).strftime("%Y-%m-%d %H:%M:%S %z")

    lines: List[str] = [
        "# 台灣各縣市「噪音科技執法（聲音照相）」設置地點總表",
        "",
        "## 總統計摘要",
        "",
        f"- **資料抓取時間**：{now_str}",
        f"- **涵蓋縣市數**：{len(all_cities)} 個縣市",
        f"- **總點位／路段數（去重後）**：{fixed_total + mobile_total} 處",
        f"  - **固定式聲音照相**：{fixed_total} 處（涵蓋 {len(fixed_by_city)} 個縣市）",
        f"  - **非固定式（移動式）／專案路段**：{mobile_total} 處（涵蓋 {len(mobile_by_city)} 個縣市）",
        "- **法規分貝標準說明**：依環境部《機動車輛噪音管制標準》，道路速限 50 km/h 以下標準為 **86 分貝**，速限 50～70 km/h 標準為 **90 分貝**。",
        "",
        "---",
        "",
        "# 第一部分：全台固定式聲音照相（噪音科技執法）設置地點總表",
        "",
    ]
    lines.extend(render_county_tables(fixed_by_city))

    lines.extend(
        [
            "---",
            "",
            "# 第二部分：全台非固定式（移動式）聲音照相執行路段總表",
            "",
        ]
    )
    lines.extend(render_county_tables(mobile_by_city))

    OUTPUT_MD_PATH.write_text("\n".join(lines), encoding="utf-8")
    print(f"[DONE] 成功產出：{OUTPUT_MD_PATH}")
    print(f"       固定式：{fixed_total} 處 | 非固定式（移動式）：{mobile_total} 處 | 合計：{fixed_total + mobile_total} 處")


def main() -> None:
    session = requests.Session()
    session.headers.update(HEADERS)

    open_data_records = fetch_from_data_gov_tw(session)
    epa_web_records = crawl_county_epa_websites(session)
    baseline_records = load_verified_official_baseline()

    # 即時爬取結果優先，再合併官方公開基準並去重
    merged = deduplicate_records(open_data_records + epa_web_records + baseline_records)
    export_markdown(merged)


if __name__ == "__main__":
    main()
