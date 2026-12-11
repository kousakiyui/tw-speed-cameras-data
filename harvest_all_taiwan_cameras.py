#!/usr/bin/env python3
"""
全台灣測速照相、路口科技執法、區間測速與聲音照相（噪音執法）全方位資料挖掘與整合系統。

四大核心資料挖掘管線：
1. OpenStreetMap (OSM) Overpass API 全台高精度座標萃取（固定測速／區間測速／科技執法）。
2. 政府資料開放平臺（data.gov.tw）全關鍵字自動化掃描 ＋ 內政部警政署 Dataset 7320 ＋
   交通部智慧道路平臺 TrafficEnforcementCamera API ＋ 本機已歸檔之移動式與聲音照相資料。
3. 全網域 `site:gov.tw` PDF 檔案地毯式探測（duckduckgo-search + pdfplumber 表格抽取，存於 ./harvested_pdfs/）。
4. 民間開源圖資補充（GitHub Search API 檢索開源台灣測速／聲音照相 CSV/JSON 資料集）。

資料清洗與輸出：
- 統一為五大執法類別（固定測速／流動測速／科技執法／區間測速／聲音照相）與標準 9 欄位。
- 空間（< 30 公尺 Haversine 距離）＋ 文字相似度雙重去重，合併保留資訊最完整的一筆。
- 輸出單一完整版 Markdown 總表：./taiwan_all_enforcement_master.md。
"""

from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import os
import random
import re
import time
import warnings
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import unquote, urlparse

import pdfplumber
import requests
import urllib3

try:
    from duckduckgo_search import DDGS
except ImportError:
    DDGS = None  # type: ignore

# 關閉 SSL 驗證警告與 macOS LibreSSL 警告
warnings.filterwarnings("ignore")
urllib3.disable_warnings()

# =========================
# 全域設定
# =========================
BASE_DIR = Path(__file__).resolve().parent
HARVESTED_PDF_DIR = BASE_DIR / "harvested_pdfs"
OUTPUT_MASTER_MD = BASE_DIR / "taiwan_all_enforcement_master.md"
OUTPUT_MASTER_JSON = BASE_DIR / "taiwan_all_enforcement_master.json"
LOCAL_MOBILE_JSON = BASE_DIR / "mobile_speed_camera_pdfs" / "all_mobile_speed_cameras.json"
LOCAL_NOISE_JSON = BASE_DIR / "mobile_speed_camera_pdfs" / "all_noise_cameras.json"

TZ_TAIPEI = timezone(timedelta(hours=8))
REQUEST_TIMEOUT = 25

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

# 台灣合理經緯度範圍（含離島）
TW_LAT_MIN, TW_LAT_MAX = 21.5, 26.5
TW_LON_MIN, TW_LON_MAX = 118.0, 122.5

CATEGORIES = ["固定測速", "流動測速", "科技執法", "區間測速", "聲音照相"]

TAIWAN_CITIES = [
    "臺北市", "新北市", "基隆市", "桃園市", "新竹市", "新竹縣",
    "苗栗縣", "臺中市", "彰化縣", "南投縣", "雲林縣", "嘉義市",
    "嘉義縣", "臺南市", "高雄市", "屏東縣", "宜蘭縣", "花蓮縣",
    "臺東縣", "澎湖縣", "金門縣", "連江縣", "國道", "未分類",
]

# 用於 OSM 無縣市標籤時依座標近似推斷所屬縣市（中心點）
COUNTY_CENTROIDS: List[Tuple[str, float, float]] = [
    ("臺北市", 25.0478, 121.5319),
    ("新北市", 25.0120, 121.4657),
    ("基隆市", 25.1283, 121.7419),
    ("桃園市", 24.9936, 121.3010),
    ("新竹市", 24.8039, 120.9647),
    ("新竹縣", 24.8387, 121.0177),
    ("苗栗縣", 24.5602, 120.8214),
    ("臺中市", 24.1477, 120.6736),
    ("彰化縣", 24.0518, 120.5161),
    ("南投縣", 23.9609, 120.9719),
    ("雲林縣", 23.7092, 120.4313),
    ("嘉義市", 23.4801, 120.4491),
    ("嘉義縣", 23.4518, 120.2555),
    ("臺南市", 22.9997, 120.2270),
    ("高雄市", 22.6273, 120.3014),
    ("屏東縣", 22.5519, 120.5488),
    ("宜蘭縣", 24.7021, 121.7377),
    ("花蓮縣", 23.9872, 121.6015),
    ("臺東縣", 22.7583, 121.1444),
    ("澎湖縣", 23.5711, 119.5793),
    ("金門縣", 24.4493, 118.3767),
    ("連江縣", 26.1505, 119.9499),
]

OVERPASS_ENDPOINTS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
]

NPA_DATASET_7320_API = "https://data.gov.tw/api/v2/rest/dataset/7320"
NPA_FALLBACK_CSV = (
    "https://opdadm.moi.gov.tw/api/v1/no-auth/resource/api/dataset/"
    "EA5E6FCD-B82D-43B7-A5CF-E9893253187E/resource/"
    "63C8A4CE-6A7D-49F8-8D3F-CE4F791941C6/download"
)
MOTC_TECH_API = (
    "https://digiroad.transportdata.tw/api/v1/Digiroad/Facility/TrafficEnforcementCamera"
)

DATA_GOV_KEYWORDS = ["測速", "科技執法", "聲音照相", "噪音", "區間測速", "科學儀器"]
EXCLUDED_DATA_GOV_WORDS = (
    "GISEPA_P_18", "GISEPA_P_19", "NOS_P_08",
    "環境噪音監測站", "交通噪音監測站", "航空噪音",
    "招標", "採購", "預算", "決算", "統計表", "取締件數", "檢驗場所",
)

DDGS_PDF_QUERIES = [
    'site:gov.tw "移動式測速" filetype:pdf',
    'site:gov.tw "非固定式測速" filetype:pdf',
    'site:gov.tw "聲音照相" filetype:pdf',
    'site:gov.tw "噪音科技執法" filetype:pdf',
    'site:gov.tw "科技執法" "設置地點" filetype:pdf',
]


@dataclass
class EnforcementRecord:
    category: str       # 固定測速 / 流動測速 / 科技執法 / 區間測速 / 聲音照相
    city: str
    district: str
    location: str
    direction: str
    limit_std: str      # 速限/分貝標準
    latitude: Optional[float]
    longitude: Optional[float]
    source: str


# =========================
# 通用清洗與地理工具
# =========================
def clean_text(val: Optional[Any]) -> str:
    if val is None:
        return ""
    s = str(val).replace("\r", "\n")
    s = re.sub(r"\s*\n\s*", " ", s)
    s = re.sub(r"[ \t\u3000]+", " ", s).strip()
    return s


def escape_md(val: Optional[str]) -> str:
    s = clean_text(val).replace("|", "\\|")
    return s if s else "-"


def parse_coord(val: Any) -> Optional[float]:
    if val is None:
        return None
    try:
        num = float(str(val).strip())
        return num if num != 0.0 else None
    except ValueError:
        return None


def is_valid_tw_coord(lat: Optional[float], lon: Optional[float]) -> bool:
    if lat is None or lon is None:
        return False
    return (TW_LAT_MIN <= lat <= TW_LAT_MAX) and (TW_LON_MIN <= lon <= TW_LON_MAX)


def haversine_meters(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def infer_city_from_coords(lat: float, lon: float) -> str:
    best_city = "未分類"
    best_dist = float("inf")
    for city, clat, clon in COUNTY_CENTROIDS:
        d = (lat - clat) ** 2 + (lon - clon) ** 2
        if d < best_dist:
            best_dist = d
            best_city = city
    return best_city


def normalize_city(text: str, lat: Optional[float] = None, lon: Optional[float] = None) -> str:
    norm = clean_text(text).replace("台", "臺")
    if "國道" in norm:
        return "國道"
    for city in TAIWAN_CITIES:
        if city in ("國道", "未分類"):
            continue
        if city in norm:
            return city
    if is_valid_tw_coord(lat, lon):
        return infer_city_from_coords(lat, lon)  # type: ignore[arg-type]
    return "未分類"


def extract_district(location: str, explicit: str = "") -> str:
    exp = clean_text(explicit)
    if exp and exp != "-":
        return exp
    m = re.match(
        r"^(?:[臺台]?[\u4e00-\u9fff]{1,2}[市縣])?([\u4e00-\u9fff]{1,3}(?:區|鄉|鎮|市|分局))",
        location,
    )
    if m and m.group(1) not in ("市區", "工業區", "園區", "學區"):
        return m.group(1)
    return ""


def classify_category(text: str, default: str = "固定測速") -> str:
    norm = clean_text(text)
    if any(k in norm for k in ("聲音照相", "噪音照相", "高噪音", "噪音科技執法", "分貝")):
        return "聲音照相"
    if any(k in norm for k in ("區間測速", "區間平均速率", "average_speed")):
        return "區間測速"
    if any(k in norm for k in ("移動式", "非固定式", "流動測速", "機動測速")):
        return "流動測速"
    if any(k in norm for k in ("科技執法", "闖紅燈", "不停讓行人", "違規停車", "多功能執法", "traffic_signals")):
        return "科技執法"
    return default


def format_limit_std(raw_speed: str = "", noise_db: Optional[Any] = None, category: str = "") -> str:
    spd = clean_text(raw_speed)
    m_spd = re.search(r"(\d{2,3}(?:/\d{2,3})?)", spd)
    spd_str = f"{m_spd.group(1)} km/h" if m_spd else ""

    if category == "聲音照相":
        db_val = None
        if noise_db is not None and re.search(r"\d+", str(noise_db)):
            db_val = int(re.search(r"\d+", str(noise_db)).group(0))  # type: ignore[union-attr]
        elif m_spd:
            primary = int(m_spd.group(1).split("/")[0])
            db_val = 86 if primary <= 50 else 90
        if spd_str and db_val:
            return f"{spd_str} / {db_val} dB"
        if db_val:
            return f"{db_val} dB"
        return "86/90 dB"

    return spd_str or spd


# =========================
# 管線一：OpenStreetMap Overpass API
# =========================
def pipeline_1_osm_overpass(session: requests.Session) -> List[EnforcementRecord]:
    print("\n[管線 1/4] OpenStreetMap (OSM) Overpass API 全台高精度座標萃取...")
    ql = """
    [out:json][timeout:60];
    (
      node["highway"="speed_camera"](21.8,119.3,25.4,122.1);
      node["enforcement"~"maxspeed|traffic_signals|average_speed"](21.8,119.3,25.4,122.1);
      way["enforcement"~"maxspeed|traffic_signals|average_speed"](21.8,119.3,25.4,122.1);
    );
    out center;
    """
    elements: List[Dict[str, Any]] = []
    for ep in OVERPASS_ENDPOINTS:
        try:
            print(f"  -> 查詢 {ep} ...")
            resp = session.post(
                ep,
                data={"data": ql},
                headers={
                    "User-Agent": "TaiwanEnforcementHarvester/1.0 (+https://github.com/kousakiyui/tw-speed-cameras-data)",
                    "Accept": "application/json",
                },
                verify=False,
                timeout=70,
            )
            if resp.status_code == 200:
                data = resp.json()
                elements = data.get("elements") or []
                print(f"  -> 成功取得 {len(elements)} 筆 OSM 原始圖資元素")
                break
            print(f"  [WARN] {ep} 回傳 HTTP {resp.status_code}")
        except Exception as exc:
            print(f"  [WARN] {ep} 連線失敗：{exc}")

    records: List[EnforcementRecord] = []
    for el in elements:
        tags = el.get("tags") or {}
        lat = parse_coord(el.get("lat") or (el.get("center") or {}).get("lat"))
        lon = parse_coord(el.get("lon") or (el.get("center") or {}).get("lon"))
        if not is_valid_tw_coord(lat, lon):
            continue

        name = clean_text(tags.get("name") or tags.get("name:zh") or tags.get("ref") or "")
        desc = clean_text(tags.get("description") or tags.get("note") or "")
        enf = clean_text(tags.get("enforcement") or "")
        maxspeed = clean_text(tags.get("maxspeed") or "")
        direction = clean_text(tags.get("direction") or "")

        cat = classify_category(f"{enf} {name} {desc}", default="固定測速")
        loc_text = " ".join(p for p in [name, desc] if p) or f"OSM {el.get('type', 'node')}/{el.get('id')}"
        city = normalize_city(f"{tags.get('addr:city', '')} {loc_text}", lat=lat, lon=lon)
        district = extract_district(loc_text, tags.get("addr:district") or "")

        records.append(
            EnforcementRecord(
                category=cat,
                city=city,
                district=district,
                location=loc_text,
                direction=direction,
                limit_std=format_limit_std(maxspeed, category=cat),
                latitude=round(lat, 6),   # type: ignore[arg-type]
                longitude=round(lon, 6),  # type: ignore[arg-type]
                source="OpenStreetMap (Overpass)",
            )
        )

    print(f"  [OK] 管線 1 完成：產出 {len(records)} 筆")
    return records


# =========================
# 管線二：政府資料開放平臺 & 官方公開 API
# =========================
def pipeline_2_gov_open_data(session: requests.Session) -> List[EnforcementRecord]:
    print("\n[管線 2/4] 政府資料開放平臺（data.gov.tw）全關鍵字掃描＋警政署／交通部官方 API...")
    records: List[EnforcementRecord] = []

    # 2A. 依規格掃描 data.gov.tw 關鍵字 API（若回傳 404 則優雅略過）
    seen_ds: Set[str] = set()
    for kw in DATA_GOV_KEYWORDS:
        url = f"https://data.gov.tw/api/v2/rest/datasets?qs={kw}&size=50"
        try:
            r = session.get(url, verify=False, timeout=12)
            if r.status_code != 200:
                continue
            items = r.json().get("result") or []
            if isinstance(items, dict):
                items = items.get("results") or []
            for ds in items:
                ds_id = str(ds.get("datasetId") or ds.get("nid") or "")
                title = str(ds.get("title") or "")
                if not title or ds_id in seen_ds:
                    continue
                if any(ex in f"{title} {ds_id}" for ex in EXCLUDED_DATA_GOV_WORDS):
                    continue
                seen_ds.add(ds_id)
        except Exception:
            pass

    # 2B. 內政部警政署 Dataset 7320（全台固定式測速照相，含 GPS）
    dl_url = NPA_FALLBACK_CSV
    try:
        r_meta = session.get(NPA_DATASET_7320_API, verify=False, timeout=15)
        if r_meta.status_code == 200:
            for dist in (r_meta.json().get("result") or {}).get("distribution") or []:
                if str(dist.get("resourceFormat", "")).upper() == "CSV" and dist.get("resourceDownloadUrl"):
                    dl_url = dist["resourceDownloadUrl"]
                    break
    except Exception:
        pass

    try:
        r_csv = session.get(dl_url, verify=False, timeout=REQUEST_TIMEOUT)
        if r_csv.status_code == 200:
            r_csv.encoding = "utf-8-sig"
            npa_count = 0
            for row in csv.DictReader(io.StringIO(r_csv.text)):
                city_raw = clean_text(row.get("CityName"))
                addr = clean_text(row.get("Address"))
                if not addr or city_raw == "設置縣市" or addr == "設置地址":
                    continue
                lat = parse_coord(row.get("Latitude"))
                lon = parse_coord(row.get("Longitude"))
                valid = is_valid_tw_coord(lat, lon)
                dept = clean_text(row.get("DeptNm"))
                city = normalize_city(f"{city_raw} {dept} {addr}", lat=lat if valid else None, lon=lon if valid else None)
                district = clean_text(row.get("RegionName") or row.get("BranchNm"))
                cat = classify_category(addr, default="固定測速")
                records.append(
                    EnforcementRecord(
                        category=cat,
                        city=city,
                        district=district,
                        location=addr,
                        direction=clean_text(row.get("direct")),
                        limit_std=format_limit_std(clean_text(row.get("limit")), category=cat),
                        latitude=round(lat, 6) if valid else None,   # type: ignore[arg-type]
                        longitude=round(lon, 6) if valid else None,  # type: ignore[arg-type]
                        source="警政署 OpenData (7320)",
                    )
                )
                npa_count += 1
            print(f"  -> 警政署 Dataset 7320：{npa_count} 筆")
    except Exception as exc:
        print(f"  [WARN] 警政署 Dataset 7320 抓取失敗：{exc}")

    # 2C. 交通部智慧道路平臺 TrafficEnforcementCamera（全臺科技執法與區間測速，含 GPS）
    motc_count = 0
    skip = 0
    while True:
        try:
            r_m = session.get(
                MOTC_TECH_API,
                params={"$top": 1000, "$skip": skip, "$format": "JSON"},
                verify=False,
                timeout=REQUEST_TIMEOUT,
            )
            if r_m.status_code != 200:
                break
            facs = (r_m.json().get("FacilityList") or {}).get("Facilities") or []
            if not facs:
                break
            for item in facs:
                loc = clean_text(item.get("Location"))
                desc = clean_text(item.get("Description"))
                if not loc and not desc:
                    continue
                full_loc = f"{loc}（{desc}）" if (loc and desc and desc not in loc) else (loc or desc)
                lat = parse_coord(item.get("Lat"))
                lon = parse_coord(item.get("Lon"))
                valid = is_valid_tw_coord(lat, lon)
                kind = clean_text(item.get("FacilityKind"))
                enf_types = clean_text(item.get("EnforcementTypes"))
                cat = classify_category(f"{kind} {enf_types}", default="科技執法")
                city = normalize_city(
                    f"{item.get('CityName', '')} {item.get('Authority', '')}",
                    lat=lat if valid else None,
                    lon=lon if valid else None,
                )
                records.append(
                    EnforcementRecord(
                        category=cat,
                        city=city,
                        district=clean_text(item.get("TownName") or item.get("Authority")),
                        location=full_loc,
                        direction=clean_text(item.get("Bearing")),
                        limit_std=format_limit_std(clean_text(item.get("SpeedLimit")), category=cat) or enf_types[:24],
                        latitude=round(lat, 6) if valid else None,   # type: ignore[arg-type]
                        longitude=round(lon, 6) if valid else None,  # type: ignore[arg-type]
                        source="交通部 Digiroad API",
                    )
                )
                motc_count += 1
            if len(facs) < 1000:
                break
            skip += 1000
        except Exception as exc:
            print(f"  [WARN] 交通部 Digiroad API 失敗：{exc}")
            break
    print(f"  -> 交通部 Digiroad 科技執法 API：{motc_count} 筆")

    # 2D. 合併本機已爬取歸檔之官方移動式測速與已地理編碼固定式聲音照相
    for local_path, default_cat, src_label in [
        (LOCAL_MOBILE_JSON, "流動測速", "縣市警局公告 PDF"),
        (LOCAL_NOISE_JSON, "聲音照相", "環保局公告＋WGS84編碼"),
    ]:
        if local_path.exists():
            try:
                cams = json.loads(local_path.read_text(encoding="utf-8")).get("cameras") or []
                for c in cams:
                    loc = clean_text(c.get("location"))
                    if not loc:
                        continue
                    lat = parse_coord(c.get("latitude"))
                    lon = parse_coord(c.get("longitude"))
                    valid = is_valid_tw_coord(lat, lon)
                    city = normalize_city(f"{c.get('city', '')} {c.get('agency', '')} {loc}", lat if valid else None, lon if valid else None)
                    records.append(
                        EnforcementRecord(
                            category=default_cat,
                            city=city,
                            district=extract_district(loc, c.get("district") or ""),
                            location=loc,
                            direction=clean_text(c.get("direction")),
                            limit_std=format_limit_std(
                                clean_text(c.get("speed_limit")),
                                noise_db=c.get("noise_limit_db"),
                                category=default_cat,
                            ),
                            latitude=round(lat, 6) if valid else None,   # type: ignore[arg-type]
                            longitude=round(lon, 6) if valid else None,  # type: ignore[arg-type]
                            source=src_label,
                        )
                    )
                print(f"  -> 本機官方歸檔 ({local_path.name})：{len(cams)} 筆")
            except Exception as exc:
                print(f"  [WARN] 讀取 {local_path.name} 失敗：{exc}")

    print(f"  [OK] 管線 2 完成：累計 {len(records)} 筆")
    return records


# =========================
# 管線三：全網域 site:gov.tw PDF 地毯式探測 (DDGS + pdfplumber)
# =========================
def parse_harvested_pdf(pdf_path: Path, query_context: str, source_url: str) -> List[EnforcementRecord]:
    records: List[EnforcementRecord] = []
    default_cat = classify_category(f"{query_context} {pdf_path.name}", default="流動測速")
    default_city = normalize_city(f"{pdf_path.name} {query_context}")

    try:
        with pdfplumber.open(str(pdf_path)) as pdf:
            # 預讀首頁推斷縣市
            first_text = (pdf.pages[0].extract_text() or "") if pdf.pages else ""
            doc_city = normalize_city(first_text[:300]) if first_text else default_city
            if doc_city == "未分類":
                doc_city = default_city

            col_map: Optional[Dict[int, str]] = None
            last_dist = ""
            for page in pdf.pages[:25]:
                tables = page.extract_tables({"vertical_strategy": "lines", "horizontal_strategy": "lines"})
                if not tables:
                    tables = page.extract_tables() or []
                for table in tables:
                    for raw_row in table:
                        row = [clean_text(c) for c in (raw_row or [])]
                        if not any(row):
                            continue
                        # 嘗試辨識表頭
                        detected: Dict[int, str] = {}
                        for idx, cell in enumerate(row):
                            if not cell or len(cell) > 18:
                                continue
                            if any(k in cell for k in ("地點", "路段", "位置", "路口", "地址")):
                                detected[idx] = "location"
                            elif any(k in cell for k in ("行政區", "分局", "鄉鎮", "轄區")):
                                detected[idx] = "district"
                            elif "方向" in cell or "向別" in cell:
                                detected[idx] = "direction"
                            elif "速限" in cell or "限速" in cell or "分貝" in cell:
                                detected[idx] = "limit"
                        if "location" in detected.values():
                            col_map = detected
                            continue
                        if not col_map:
                            continue

                        vals = {field: (row[idx] if idx < len(row) else "") for idx, field in col_map.items()}
                        loc = vals.get("location", "")
                        if not loc or len(loc) < 4 or any(b in loc for b in ("一覽表", "警察局", "地點", "合計", "總計", "備註")):
                            continue
                        dist = extract_district(loc, vals.get("district", ""))
                        if dist:
                            last_dist = dist
                        elif last_dist:
                            dist = last_dist
                        city = normalize_city(loc)
                        if city == "未分類":
                            city = doc_city
                        records.append(
                            EnforcementRecord(
                                category=default_cat,
                                city=city,
                                district=dist,
                                location=loc,
                                direction=vals.get("direction", ""),
                                limit_std=format_limit_std(vals.get("limit", ""), category=default_cat),
                                latitude=None,
                                longitude=None,
                                source=f"gov.tw PDF ({urlparse(source_url).netloc})",
                            )
                        )
    except Exception:
        pass
    return records


def pipeline_3_ddgs_gov_pdfs(session: requests.Session) -> List[EnforcementRecord]:
    print("\n[管線 3/4] 全網域 site:gov.tw PDF 檔案地毯式探測 (duckduckgo-search + pdfplumber)...")
    if DDGS is None:
        print("  [WARN] 未安裝 duckduckgo-search，略過管線 3")
        return []

    HARVESTED_PDF_DIR.mkdir(parents=True, exist_ok=True)
    records: List[EnforcementRecord] = []
    seen_urls: Set[str] = set()
    seen_hashes: Set[str] = set()

    # 預先計算已下載檔案的 SHA-256
    for existing in HARVESTED_PDF_DIR.glob("*.pdf"):
        try:
            seen_hashes.add(hashlib.sha256(existing.read_bytes()).hexdigest())
        except Exception:
            pass

    for q_idx, query in enumerate(DDGS_PDF_QUERIES, start=1):
        print(f"  -> [{q_idx}/{len(DDGS_PDF_QUERIES)}] 搜尋: {query}")
        results: List[Dict[str, Any]] = []
        try:
            with DDGS() as ddgs:
                results = list(ddgs.text(query, max_results=12))
        except Exception as exc:
            print(f"     [WARN] DDGS 搜尋受限或逾時：{type(exc).__name__}")
            time.sleep(2.0)
            continue

        pdf_downloaded = 0
        for item in results:
            href = str(item.get("href") or item.get("link") or "").strip()
            title = clean_text(item.get("title") or "")
            if not href or href in seen_urls:
                continue
            if ".gov.tw" not in href.lower():
                continue
            seen_urls.add(href)

            # 嘗試下載 PDF
            try:
                r = session.get(href, verify=False, timeout=15)
                if r.status_code != 200 or not r.content.startswith(b"%PDF"):
                    continue
                sha = hashlib.sha256(r.content).hexdigest()
                if sha in seen_hashes:
                    continue
                seen_hashes.add(sha)

                raw_name = unquote(os.path.basename(urlparse(href).path)) or f"{sha[:10]}.pdf"
                safe_name = re.sub(r'[\\/:*?"<>|\r\n\t]+', "_", raw_name)
                if not safe_name.lower().endswith(".pdf"):
                    safe_name += ".pdf"
                pdf_path = HARVESTED_PDF_DIR / f"{sha[:8]}_{safe_name[:80]}"
                pdf_path.write_bytes(r.content)
                pdf_downloaded += 1

                parsed = parse_harvested_pdf(pdf_path, f"{query} {title}", href)
                records.extend(parsed)
                print(f"     [PDF] {pdf_path.name} -> 抽出 {len(parsed)} 筆")
            except Exception:
                continue

        if pdf_downloaded == 0:
            print(f"     (本組搜尋回傳 {len(results)} 筆，未新增可解析 PDF)")
        time.sleep(2.0)

    print(f"  [OK] 管線 3 完成：抽出 {len(records)} 筆")
    return records


# =========================
# 管線四：GitHub 開源社群台灣測速／聲音照相資料集
# =========================
def parse_github_data_file(content: str, ext: str, repo_name: str, file_name: str) -> List[EnforcementRecord]:
    records: List[EnforcementRecord] = []
    rows: List[Dict[str, Any]] = []
    try:
        if ext == ".json":
            data = json.loads(content)
            if isinstance(data, list):
                rows = [r for r in data if isinstance(r, dict)]
            elif isinstance(data, dict):
                for key in ("cameras", "records", "data", "features", "items", "result"):
                    val = data.get(key)
                    if isinstance(val, list):
                        if key == "features":
                            for f in val:
                                props = dict(f.get("properties") or {})
                                coords = (f.get("geometry") or {}).get("coordinates") or []
                                if len(coords) >= 2:
                                    props["longitude"] = coords[0]
                                    props["latitude"] = coords[1]
                                rows.append(props)
                        else:
                            rows = [r for r in val if isinstance(r, dict)]
                        break
        elif ext == ".csv":
            rows = list(csv.DictReader(io.StringIO(content.lstrip("\ufeff"))))
    except Exception:
        return []

    default_cat = classify_category(f"{repo_name} {file_name}", default="固定測速")
    for row in rows[:3000]:
        norm_row = {str(k).strip().lower(): clean_text(v) for k, v in row.items() if k}
        lat = parse_coord(
            next((v for k, v in norm_row.items() if k in ("lat", "latitude", "緯度", "y") and v), None)
        )
        lon = parse_coord(
            next((v for k, v in norm_row.items() if k in ("lon", "lng", "longitude", "經度", "x") and v), None)
        )
        if not is_valid_tw_coord(lat, lon):
            continue

        loc = next(
            (v for k, v in norm_row.items() if any(w in k for w in ("address", "location", "road", "地點", "地址", "路段")) and v),
            "",
        )
        if not loc:
            loc = f"GitHub 座標點 ({lat:.5f}, {lon:.5f})"
        city_hint = next((v for k, v in norm_row.items() if any(w in k for w in ("city", "county", "縣市")) and v), "")
        dist_hint = next((v for k, v in norm_row.items() if any(w in k for w in ("region", "district", "town", "鄉鎮", "行政區")) and v), "")
        direction = next((v for k, v in norm_row.items() if any(w in k for w in ("dir", "方向")) and v), "")
        limit = next((v for k, v in norm_row.items() if any(w in k for w in ("limit", "speed", "速限")) and v), "")
        type_hint = next((v for k, v in norm_row.items() if any(w in k for w in ("type", "kind", "類別", "項目")) and v), "")

        cat = classify_category(f"{type_hint} {loc}", default=default_cat)
        city = normalize_city(f"{city_hint} {loc}", lat=lat, lon=lon)
        records.append(
            EnforcementRecord(
                category=cat,
                city=city,
                district=extract_district(loc, dist_hint),
                location=loc,
                direction=direction,
                limit_std=format_limit_std(limit, category=cat),
                latitude=round(lat, 6),   # type: ignore[arg-type]
                longitude=round(lon, 6),  # type: ignore[arg-type]
                source=f"GitHub ({repo_name})",
            )
        )
    return records


def pipeline_4_github_opensource(session: requests.Session) -> List[EnforcementRecord]:
    print("\n[管線 4/4] 民間開源圖資補充（GitHub Search API）...")
    gh_headers = {**HEADERS, "Accept": "application/vnd.github+json"}
    queries = ["taiwan+speed+camera", "台灣+測速"]
    records: List[EnforcementRecord] = []
    seen_repos: Set[str] = set()

    for q in queries:
        try:
            r = session.get(
                f"https://api.github.com/search/repositories?q={q}&sort=stars&per_page=8",
                headers=gh_headers,
                verify=False,
                timeout=15,
            )
            if r.status_code != 200:
                print(f"  [WARN] GitHub API ({q}) -> HTTP {r.status_code}")
                continue
            repos = r.json().get("items") or []
        except Exception as exc:
            print(f"  [WARN] GitHub API 失敗 ({q}): {exc}")
            continue

        for repo in repos:
            full_name = str(repo.get("full_name") or "")
            if not full_name or full_name in seen_repos or full_name.lower() == "kousakiyui/tw-speed-cameras-data":
                continue
            seen_repos.add(full_name)
            branch = repo.get("default_branch") or "main"

            # 檢查 repo 根目錄與常見資料夾內的 CSV / JSON
            try:
                r_tree = session.get(
                    f"https://api.github.com/repos/{full_name}/git/trees/{branch}?recursive=1",
                    headers=gh_headers,
                    verify=False,
                    timeout=12,
                )
                if r_tree.status_code != 200:
                    continue
                tree = r_tree.json().get("tree") or []
            except Exception:
                continue

            matched_files = [
                f["path"]
                for f in tree
                if f.get("type") == "blob"
                and f.get("size", 0) < 4_000_000
                and os.path.splitext(f["path"])[1].lower() in (".csv", ".json")
                and any(
                    kw in f["path"].lower()
                    for kw in ("speed", "camera", "enforcement", "noise", "測速", "執法", "照相", "data")
                )
                and "package" not in f["path"].lower()
                and "tsconfig" not in f["path"].lower()
            ]

            for fpath in matched_files[:2]:
                raw_url = f"https://raw.githubusercontent.com/{full_name}/{branch}/{fpath}"
                try:
                    r_raw = session.get(raw_url, verify=False, timeout=15)
                    if r_raw.status_code != 200:
                        continue
                    ext = os.path.splitext(fpath)[1].lower()
                    parsed = parse_github_data_file(r_raw.text, ext, full_name, fpath)
                    if parsed:
                        records.extend(parsed)
                        print(f"  -> [GitHub] {full_name}/{fpath}：取得 {len(parsed)} 筆有效台灣點位")
                except Exception:
                    continue

    print(f"  [OK] 管線 4 完成：產出 {len(records)} 筆")
    return records


# =========================
# 空間 (<30m) ＋ 文字相似度雙重去重
# =========================
def completeness_score(rec: EnforcementRecord) -> int:
    score = 0
    if is_valid_tw_coord(rec.latitude, rec.longitude):
        score += 10
    if rec.limit_std:
        score += 4
    if rec.direction:
        score += 3
    if rec.district:
        score += 2
    if rec.location and not rec.location.startswith(("OSM ", "GitHub ")):
        score += 5
    # 優先官方來源
    if any(k in rec.source for k in ("警政署", "交通部", "縣市警局", "環保局")):
        score += 4
    return score


def merge_two_records(primary: EnforcementRecord, secondary: EnforcementRecord) -> EnforcementRecord:
    if completeness_score(secondary) > completeness_score(primary):
        primary, secondary = secondary, primary

    sources = [s.strip() for s in primary.source.split(" / ") if s.strip()]
    for s in secondary.source.split(" / "):
        s = s.strip()
        if s and s not in sources:
            sources.append(s)

    return EnforcementRecord(
        category=primary.category,
        city=primary.city if primary.city != "未分類" else secondary.city,
        district=primary.district or secondary.district,
        location=primary.location if not primary.location.startswith(("OSM ", "GitHub ")) else (secondary.location or primary.location),
        direction=primary.direction or secondary.direction,
        limit_std=primary.limit_std or secondary.limit_std,
        latitude=primary.latitude if primary.latitude is not None else secondary.latitude,
        longitude=primary.longitude if primary.longitude is not None else secondary.longitude,
        source=" / ".join(sources[:3]),
    )


def normalize_road_key(loc: str) -> str:
    s = re.sub(r"[（(][^）)]*[）)]", "", loc)
    s = re.sub(r"[\s\-_、,，.。/]+", "", s)
    return s.replace("台", "臺")


def spatial_and_text_deduplicate(records: List[EnforcementRecord]) -> List[EnforcementRecord]:
    print(f"\n[去重清洗] 開始對 {len(records)} 筆原始點位執行 30 公尺空間＋文字雙重去重...")
    final_records: List[EnforcementRecord] = []

    by_cat: Dict[str, List[EnforcementRecord]] = defaultdict(list)
    for r in records:
        by_cat[r.category].append(r)

    grid_size = 0.0005  # 約 55 公尺格網

    for cat, items in by_cat.items():
        # 先依完整度排序，完整度高者優先建索引
        items.sort(key=completeness_score, reverse=True)
        kept: List[EnforcementRecord] = []
        spatial_grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        text_index: Dict[str, List[int]] = defaultdict(list)

        for rec in items:
            matched_idx: Optional[int] = None

            # 1. 空間距離 < 30 公尺比對
            if is_valid_tw_coord(rec.latitude, rec.longitude):
                gx = int(rec.latitude / grid_size)   # type: ignore[operator]
                gy = int(rec.longitude / grid_size)  # type: ignore[operator]
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        for idx in spatial_grid.get((gx + dx, gy + dy), []):
                            cand = kept[idx]
                            if is_valid_tw_coord(cand.latitude, cand.longitude):
                                dist_m = haversine_meters(
                                    rec.latitude, rec.longitude,    # type: ignore[arg-type]
                                    cand.latitude, cand.longitude,  # type: ignore[arg-type]
                                )
                                if dist_m < 30.0:
                                    matched_idx = idx
                                    break
                        if matched_idx is not None:
                            break
                    if matched_idx is not None:
                        break

            # 2. 同縣市文字高度相似比對
            if matched_idx is None:
                norm_loc = normalize_road_key(rec.location)
                if len(norm_loc) >= 4 and not norm_loc.startswith(("OSM", "GitHub")):
                    bucket_key = f"{rec.city}|{norm_loc[:4]}"
                    for idx in text_index.get(bucket_key, []):
                        cand = kept[idx]
                        cand_norm = normalize_road_key(cand.location)
                        if norm_loc == cand_norm or SequenceMatcher(None, norm_loc, cand_norm).ratio() >= 0.86:
                            # 若兩者皆有不同方向（如南下 vs 北上）則不合併
                            if rec.direction and cand.direction and rec.direction != cand.direction:
                                continue
                            matched_idx = idx
                            break

            if matched_idx is not None:
                kept[matched_idx] = merge_two_records(kept[matched_idx], rec)
            else:
                new_idx = len(kept)
                kept.append(rec)
                if is_valid_tw_coord(rec.latitude, rec.longitude):
                    gx = int(rec.latitude / grid_size)   # type: ignore[operator]
                    gy = int(rec.longitude / grid_size)  # type: ignore[operator]
                    spatial_grid[(gx, gy)].append(new_idx)
                norm_loc = normalize_road_key(rec.location)
                if len(norm_loc) >= 4:
                    text_index[f"{rec.city}|{norm_loc[:4]}"].append(new_idx)

        final_records.extend(kept)
        print(f"  -> [{cat}] {len(items)} 筆 -> 去重後 {len(kept)} 筆")

    print(f"  [OK] 全台去重完成：總計 {len(final_records)} 筆唯一執法點位")
    return final_records


# =========================
# 輸出完整版 Markdown 總表
# =========================
def export_master_markdown(
    records: List[EnforcementRecord], pipeline_counts: Dict[str, int]
) -> None:
    now_str = datetime.now(TZ_TAIPEI).strftime("%Y-%m-%d %H:%M:%S %z")
    total = len(records)
    with_gps = sum(1 for r in records if is_valid_tw_coord(r.latitude, r.longitude))

    cat_totals = {c: 0 for c in CATEGORIES}
    city_cat_counts: Dict[str, Dict[str, int]] = defaultdict(lambda: {c: 0 for c in CATEGORIES})
    grouped: Dict[str, Dict[str, List[EnforcementRecord]]] = defaultdict(lambda: defaultdict(list))

    for r in records:
        cat_totals[r.category] = cat_totals.get(r.category, 0) + 1
        city_cat_counts[r.city][r.category] += 1
        grouped[r.city][r.category].append(r)

    order_map = {c: i for i, c in enumerate(TAIWAN_CITIES)}
    sorted_cities = sorted(grouped.keys(), key=lambda c: (order_map.get(c, 999), c))

    lines: List[str] = [
        "# 台灣全區執法點位大彙整總表（固定測速／流動測速／科技執法／區間測速／聲音照相）",
        "",
        "## 總覽儀表板",
        "",
        f"- **資料彙整時間**：{now_str}",
        f"- **全台唯一執法點位總數（空間＋文字去重後）**：**{total} 筆**（具精確 WGS84 經緯度：{with_gps} 筆）",
        f"- **涵蓋縣市／單位數**：{len(sorted_cities)} 個",
        "",
        "### 五大執法類別統計",
        "",
        "| 執法類別 | 唯一點位數 | 占比 |",
        "| :--- | ---: | ---: |",
    ]
    for cat in CATEGORIES:
        cnt = cat_totals.get(cat, 0)
        pct = (cnt / total * 100.0) if total else 0.0
        lines.append(f"| {cat} | {cnt} | {pct:.1f}% |")

    lines.extend(
        [
            "",
            "### 四大資料挖掘管線原始抓取量",
            "",
            "| 管線來源 | 原始抓取筆數 |",
            "| :--- | ---: |",
        ]
    )
    for p_name, p_cnt in pipeline_counts.items():
        lines.append(f"| {p_name} | {p_cnt} |")

    lines.extend(
        [
            "",
            "### 各縣市執法點位分佈表",
            "",
            "| 縣市 | 固定測速 | 流動測速 | 科技執法 | 區間測速 | 聲音照相 | 合計 |",
            "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for city in sorted_cities:
        cc = city_cat_counts[city]
        row_sum = sum(cc.values())
        lines.append(
            f"| {city} | {cc['固定測速']} | {cc['流動測速']} | {cc['科技執法']} "
            f"| {cc['區間測速']} | {cc['聲音照相']} | {row_sum} |"
        )

    lines.extend(["", "---", ""])

    for city in sorted_cities:
        city_total = sum(city_cat_counts[city].values())
        lines.append(f"## {city}（共 {city_total} 筆）")
        lines.append("")

        for cat in CATEGORIES:
            items = grouped[city].get(cat)
            if not items:
                continue
            lines.extend(
                [
                    f"### {city} - {cat}（共 {len(items)} 筆）",
                    "",
                    "| 執法類別 | 縣市 | 行政區 | 設置地點/路段 | 拍攝方向 | 速限/分貝標準 | 緯度(Lat) | 經度(Lon) | 資料來源 |",
                    "| :---: | :---: | :--- | :--- | :--- | :---: | :---: | :---: | :--- |",
                ]
            )
            for rec in items:
                if is_valid_tw_coord(rec.latitude, rec.longitude):
                    lat_s = f"{rec.latitude:.6f}"
                    lon_s = f"[{rec.longitude:.6f}](https://www.google.com/maps/search/?api=1&query={rec.latitude:.6f},{rec.longitude:.6f})"
                else:
                    lat_s = "-"
                    lon_s = "-"
                lines.append(
                    "| "
                    + " | ".join(
                        [
                            escape_md(rec.category),
                            escape_md(rec.city),
                            escape_md(rec.district),
                            escape_md(rec.location),
                            escape_md(rec.direction),
                            escape_md(rec.limit_std),
                            lat_s,
                            lon_s,
                            escape_md(rec.source),
                        ]
                    )
                    + " |"
                )
            lines.append("")

    OUTPUT_MASTER_MD.write_text("\n".join(lines), encoding="utf-8")

    # 同步輸出 App 專用全量整合 JSON（schema_version: 3.0）
    cat_to_key = {
        "固定測速": "fixed",
        "流動測速": "mobile",
        "科技執法": "tech_enforcement",
        "區間測速": "section_speed",
        "聲音照相": "noise_fixed",
    }
    now_iso = datetime.now(TZ_TAIPEI).isoformat(timespec="seconds")
    cameras_json: List[Dict[str, Any]] = []
    for rec in records:
        cam_type = cat_to_key.get(rec.category, "fixed")
        if rec.category == "聲音照相" and any(k in rec.location + rec.source for k in ("移動式", "流動", "機動")):
            cam_type = "noise_mobile"
        m_spd = re.search(r"(\d{2,3})", rec.limit_std or "")
        speed_kmh = int(m_spd.group(1)) if (m_spd and 20 <= int(m_spd.group(1)) <= 120) else None
        m_db = re.search(r"(\d{2,3})\s*(?:dB|分貝)", rec.limit_std or "", flags=re.IGNORECASE)
        noise_db = int(m_db.group(1)) if m_db else (86 if (rec.category == "聲音照相" and (speed_kmh or 50) <= 50) else (90 if rec.category == "聲音照相" else None))
        loc_norm = re.sub(r"\s+", "", rec.location)
        dir_norm = re.sub(r"\s+", "", rec.direction)
        cid = hashlib.sha1(f"{cam_type}|{rec.city}|{loc_norm}|{dir_norm}".encode("utf-8")).hexdigest()[:12]
        cameras_json.append(
            {
                "id": cid,
                "camera_type": cam_type,
                "category_zh": rec.category,
                "city": rec.city,
                "district": rec.district,
                "location": rec.location,
                "direction": rec.direction,
                "limit_std": rec.limit_std,
                "speed_limit_kmh": speed_kmh,
                "noise_limit_db": noise_db,
                "latitude": rec.latitude,
                "longitude": rec.longitude,
                "source": rec.source,
            }
        )

    master_payload = {
        "schema_version": "3.0",
        "updated_at": now_iso,
        "update_schedule": "Every Monday & Thursday 03:00 Asia/Taipei (GitHub Actions)",
        "total_count": total,
        "with_gps_count": with_gps,
        "counts_by_type": {
            "fixed": cat_totals.get("固定測速", 0),
            "mobile": cat_totals.get("流動測速", 0),
            "tech_enforcement": cat_totals.get("科技執法", 0),
            "section_speed": cat_totals.get("區間測速", 0),
            "noise": cat_totals.get("聲音照相", 0),
        },
        "pipeline_raw_counts": pipeline_counts,
        "cameras": cameras_json,
    }
    OUTPUT_MASTER_JSON.write_text(
        json.dumps(master_payload, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    print(f"\n[DONE] 已產出完整版總表：{OUTPUT_MASTER_MD}")
    print(f"       已產出全量 App JSON：{OUTPUT_MASTER_JSON}")
    print(f"       總唯一點位數：{total} 筆（含 GPS 座標：{with_gps} 筆）")


def main() -> None:
    session = requests.Session()
    session.headers.update(HEADERS)

    p1 = pipeline_1_osm_overpass(session)
    p2 = pipeline_2_gov_open_data(session)
    p3 = pipeline_3_ddgs_gov_pdfs(session)
    p4 = pipeline_4_github_opensource(session)

    pipeline_counts = {
        "管線 1：OpenStreetMap (Overpass API)": len(p1),
        "管線 2：政府開放平臺＋警政署／交通部／縣市歸檔": len(p2),
        "管線 3：全網域 site:gov.tw PDF 探測": len(p3),
        "管線 4：GitHub 開源台灣測速圖資": len(p4),
    }

    all_raw = p2 + p1 + p3 + p4
    deduped = spatial_and_text_deduplicate(all_raw)
    export_master_markdown(deduped, pipeline_counts)


if __name__ == "__main__":
    main()
