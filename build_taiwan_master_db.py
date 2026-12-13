#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
全台統一執法資料庫整合引擎 (build_taiwan_master_db.py)
整合全台灣 22 縣市（含離島）與國道之：
  1. 固定式測速
  2. 區間測速
  3. 路口科技執法
  4. 固定式聲音照相
  5. 流動式測速（常設點位）

四路採集（官方 API / cctvs.doitwell.tw 全台圖譜 BFS / OSM Overpass / 本機 PDF）
-> 標準化、Geopy 座標補全、50 公尺 Haversine 空間聚類去重與複合設備整併
-> 輸出零重複的 Markdown 總表：taiwan_unified_enforcement_clean.md
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import os
import re
import threading
import time
import warnings
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Set, Tuple

import pdfplumber
import requests
import urllib3
from geopy.extra.rate_limiter import RateLimiter
from geopy.geocoders import ArcGIS, Nominatim

warnings.filterwarnings("ignore")
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# =============================================================================
# 常數與設定
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent
OUTPUT_MD = BASE_DIR / "taiwan_unified_enforcement_clean.md"
CACHE_DOITWELL = BASE_DIR / "cache_doitwell.json"
CACHE_GEOCODE = BASE_DIR / "cache_geocode.json"
LEGACY_GEOCODE_CACHE = BASE_DIR / "_geocode_cache.json"
SOURCE_CACHE_DIR = BASE_DIR / "source_cache"
MOBILE_PDF_DIR = BASE_DIR / "mobile_speed_camera_pdfs"
NOISE_PDF_DIR = BASE_DIR / "noise_pdfs"
NOISE_MANUAL_JSON = BASE_DIR / "noise_cameras_manual.json"

NPA_7320_META_URL = "https://data.gov.tw/api/v2/rest/dataset/7320"
MOTC_DIGIROAD_URL = (
    "https://digiroad.transportdata.tw/api/v1/Digiroad/Facility/TrafficEnforcementCamera"
)
DOITWELL_SITEMAP_URL = "https://cctvs.doitwell.tw/speedCameras/theSpeedCameras.xml"
DOITWELL_NODE_URL = "https://cctvs.doitwell.tw/speedCameras/{node_id}"
OVERPASS_URLS = [
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
    "https://overpass-api.de/api/interpreter",
]

# 全台含金馬澎地理邊界
TW_LAT_MIN, TW_LAT_MAX = 21.80, 25.45
TW_LON_MIN, TW_LON_MAX = 118.20, 122.10

# 五大互斥主類別（依輸出排序）
CAT_FIXED = "固定式測速"
CAT_SECTION = "區間測速"
CAT_TECH = "路口科技執法"
CAT_NOISE = "固定式聲音照相"
CAT_MOBILE = "流動式測速（常設點位）"

CATEGORY_ORDER = [CAT_FIXED, CAT_SECTION, CAT_TECH, CAT_NOISE, CAT_MOBILE]
CATEGORY_RANK = {c: i for i, c in enumerate(CATEGORY_ORDER)}

# 22 縣市 + 國道標準順序
CITY_ORDER = [
    "基隆市", "臺北市", "新北市", "桃園市", "新竹市", "新竹縣", "苗栗縣",
    "臺中市", "彰化縣", "南投縣", "雲林縣", "嘉義市", "嘉義縣",
    "臺南市", "高雄市", "屏東縣", "宜蘭縣", "花蓮縣", "臺東縣",
    "澎湖縣", "金門縣", "連江縣", "國道",
]
CITY_RANK = {c: i for i, c in enumerate(CITY_ORDER)}

# 縣市中心點（僅供無法從文字判斷縣市之純座標點反推，優先以行政區對照表為主）
CITY_CENTROIDS: List[Tuple[str, float, float]] = [
    ("基隆市", 25.1283, 121.7419),
    ("臺北市", 25.0375, 121.5637),
    ("新北市", 25.0120, 121.4657),
    ("桃園市", 24.9936, 121.3010),
    ("新竹市", 24.8039, 120.9647),
    ("新竹縣", 24.8269, 121.0129),
    ("苗栗縣", 24.5602, 120.8214),
    ("臺中市", 24.1477, 120.6736),
    ("彰化縣", 24.0757, 120.5446),
    ("南投縣", 23.9157, 120.6869),
    ("雲林縣", 23.7092, 120.4313),
    ("嘉義市", 23.4801, 120.4491),
    ("嘉義縣", 23.4589, 120.2929),
    ("臺南市", 22.9997, 120.2270),
    ("高雄市", 22.6273, 120.3014),
    ("屏東縣", 22.6714, 120.4879),
    ("宜蘭縣", 24.7570, 121.7530),
    ("花蓮縣", 23.9770, 121.6044),
    ("臺東縣", 22.7583, 121.1444),
    ("澎湖縣", 23.5712, 119.5793),
    ("金門縣", 24.4367, 118.3186),
    ("連江縣", 26.1506, 119.9499),
]

# 常見易誤判行政區 -> 縣市明確對照表（特別強化高雄外圍區與直轄市區）
DISTRICT_TO_CITY: Dict[str, str] = {
    # 高雄市
    "美濃區": "高雄市", "林園區": "高雄市", "大寮區": "高雄市", "六龜區": "高雄市",
    "旗山區": "高雄市", "田寮區": "高雄市", "茄萣區": "高雄市", "路竹區": "高雄市",
    "甲仙區": "高雄市", "杉林區": "高雄市", "內門區": "高雄市", "茂林區": "高雄市",
    "桃源區": "高雄市", "那瑪夏區": "高雄市", "永安區": "高雄市", "彌陀區": "高雄市",
    "梓官區": "高雄市", "岡山區": "高雄市", "橋頭區": "高雄市", "燕巢區": "高雄市",
    "阿蓮區": "高雄市", "湖內區": "高雄市", "大樹區": "高雄市", "大社區": "高雄市",
    "仁武區": "高雄市", "鳥松區": "高雄市", "鳳山區": "高雄市", "小港區": "高雄市",
    "前鎮區": "高雄市", "旗津區": "高雄市", "苓雅區": "高雄市", "新興區": "高雄市",
    "前金區": "高雄市", "鹽埕區": "高雄市", "鼓山區": "高雄市", "左營區": "高雄市",
    "楠梓區": "高雄市", "三民區": "高雄市",
    # 臺北市
    "中正區": "臺北市", "大同區": "臺北市", "中山區": "臺北市", "松山區": "臺北市",
    "大安區": "臺北市", "萬華區": "臺北市", "信義區": "臺北市", "士林區": "臺北市",
    "北投區": "臺北市", "內湖區": "臺北市", "南港區": "臺北市", "文山區": "臺北市",
    # 新北市
    "板橋區": "新北市", "三重區": "新北市", "中和區": "新北市", "永和區": "新北市",
    "新莊區": "新北市", "新店區": "新北市", "樹林區": "新北市", "鶯歌區": "新北市",
    "三峽區": "新北市", "淡水區": "新北市", "汐止區": "新北市", "瑞芳區": "新北市",
    "土城區": "新北市", "蘆洲區": "新北市", "五股區": "新北市", "泰山區": "新北市",
    "林口區": "新北市", "深坑區": "新北市", "石碇區": "新北市", "坪林區": "新北市",
    "三芝區": "新北市", "石門區": "新北市", "八里區": "新北市", "平溪區": "新北市",
    "雙溪區": "新北市", "貢寮區": "新北市", "金山區": "新北市", "萬里區": "新北市",
    "烏來區": "新北市",
    # 桃園市
    "桃園區": "桃園市", "中壢區": "桃園市", "大溪區": "桃園市", "楊梅區": "桃園市",
    "蘆竹區": "桃園市", "大園區": "桃園市", "龜山區": "桃園市", "八德區": "桃園市",
    "龍潭區": "桃園市", "平鎮區": "桃園市", "新屋區": "桃園市", "觀音區": "桃園市",
    "復興區": "桃園市",
    # 臺中市
    "中區": "臺中市", "東區": "臺中市", "南區": "臺中市", "西區": "臺中市",
    "北區": "臺中市", "西屯區": "臺中市", "南屯區": "臺中市", "北屯區": "臺中市",
    "豐原區": "臺中市", "大里區": "臺中市", "太平區": "臺中市", "清水區": "臺中市",
    "沙鹿區": "臺中市", "大甲區": "臺中市", "東勢區": "臺中市", "梧棲區": "臺中市",
    "烏日區": "臺中市", "神岡區": "臺中市", "大肚區": "臺中市", "大雅區": "臺中市",
    "后里區": "臺中市", "霧峰區": "臺中市", "潭子區": "臺中市", "龍井區": "臺中市",
    "外埔區": "臺中市", "和平區": "臺中市", "石岡區": "臺中市", "大安區(中)": "臺中市",
    "新社區": "臺中市",
    # 臺南市
    "新營區": "臺南市", "鹽水區": "臺南市", "白河區": "臺南市", "柳營區": "臺南市",
    "後壁區": "臺南市", "東山區": "臺南市", "麻豆區": "臺南市", "下營區": "臺南市",
    "六甲區": "臺南市", "官田區": "臺南市", "大內區": "臺南市", "佳里區": "臺南市",
    "學甲區": "臺南市", "西港區": "臺南市", "七股區": "臺南市", "將軍區": "臺南市",
    "北門區": "臺南市", "新化區": "臺南市", "善化區": "臺南市", "新市區": "臺南市",
    "安定區": "臺南市", "山上區": "臺南市", "玉井區": "臺南市", "楠西區": "臺南市",
    "南化區": "臺南市", "左鎮區": "臺南市", "仁德區": "臺南市", "歸仁區": "臺南市",
    "關廟區": "臺南市", "龍崎區": "臺南市", "永康區": "臺南市", "安南區": "臺南市",
    "安平區": "臺南市", "中西區": "臺南市",
}

NOISE_KEYWORDS = (
    "聲音照相", "噪音照相", "噪音科技執法", "噪音車取締", "另有聲音偵測",
    "聲音偵測", "高噪音", "噪音量測", "分貝", "靜桃",
)
SECTION_KEYWORDS = ("區間測速", "區間平均速率", "平均速率")
TECH_KEYWORDS = (
    "科技執法", "闖紅燈", "未依標誌", "未禮讓", "違規停車", "違停",
    "跨越雙白線", "佔用", "占用", "禁止左轉", "禁止右轉", "未保持路口淨空",
    "多功能", "路口執法", "轉彎車道",
)
MOBILE_KEYWORDS = ("移動式", "非固定式", "流動式", "手持式", "三角架", "警車測速")

# 預設跨縣市種子（僅在 sitemap 無法連線時作為備援）
FALLBACK_DOITWELL_SEEDS = [
    "4683208904",  # 苗栗
    "4960213109",  # 桃園
    "4277207509",  # 台中
    "3637204679",  # 雲林
]

HTTP_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}


# =============================================================================
# 標準資料結構
# =============================================================================
@dataclass
class UnifiedCamera:
    id: str
    category: str
    city: str
    district: str
    address: str
    direction: str
    speed_limit: str
    noise_flag: bool
    lat: Optional[float]
    lon: Optional[float]
    source_priority: int
    sources: List[str] = field(default_factory=list)
    remarks: str = ""
    coord_origin: str = "official"  # official / streetview / osm / geocoded / none


# =============================================================================
# 工具函式：文字清理、地理運算、標準化
# =============================================================================
def clean_cell(val: object) -> str:
    if val is None:
        return ""
    s = str(val).replace("\r", " ").replace("\n", " ").replace("|", "／")
    s = re.sub(r"\s+", " ", s).strip()
    return s


def is_valid_tw_coord(lat: Optional[float], lon: Optional[float]) -> bool:
    if lat is None or lon is None:
        return False
    # 含連江縣北至 26.40
    return (TW_LAT_MIN <= lat <= 26.40) and (TW_LON_MIN <= lon <= TW_LON_MAX)


def parse_float(val: object) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip()
    if not s:
        return None
    try:
        f = float(s)
        if math.isnan(f) or math.isinf(f):
            return None
        return f
    except ValueError:
        return None


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1 = math.radians(lat1)
    p2 = math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2.0) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2.0) ** 2
    return 2.0 * r * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))


def normalize_city(
    raw_city: str,
    raw_district: str = "",
    raw_address: str = "",
    lat: Optional[float] = None,
    lon: Optional[float] = None,
) -> str:
    text_all = f"{raw_city} {raw_district} {raw_address}".replace("台", "臺")

    # 國道判定
    if (
        "國道" in raw_city
        or "高公局" in raw_city
        or re.search(r"國道[1-9一二三四五六七八九十]+號", raw_address)
        or re.match(r"^\s*國[1-9]\b", raw_address)
    ):
        # 若為平面連絡道/匝道口明確屬市區道路且非國道主線，則交由縣市判定；否則歸國道
        if "國道公路警察局" in raw_city or raw_city.strip() == "國道":
            return "國道"
        if not any(c in raw_city.replace("台", "臺") for c in CITY_ORDER[:-1]):
            return "國道"

    # 直接比對 22 縣市名
    for city in CITY_ORDER[:-1]:
        if city in raw_city.replace("台", "臺"):
            return city
    for city in CITY_ORDER[:-1]:
        if city in raw_address.replace("台", "臺"):
            return city

    # 行政區對照表（避免如美濃、林園被 centroid 誤判成屏東）
    dist_clean = raw_district.replace("台", "臺").strip()
    if dist_clean in DISTRICT_TO_CITY and dist_clean not in {"中正區", "東區", "西區", "南區", "北區", "中山區", "信義區", "大安區"}:
        return DISTRICT_TO_CITY[dist_clean]

    for d_name, c_name in DISTRICT_TO_CITY.items():
        if d_name in {"中正區", "東區", "西區", "南區", "北區", "中山區", "信義區", "大安區", "中區"}:
            continue
        if d_name in text_all:
            return c_name

    # 簡稱比對（如「台北」「新北」「桃園」）
    short_map = {
        "基隆": "基隆市", "臺北": "臺北市", "新北": "新北市", "桃園": "桃園市",
        "苗栗": "苗栗縣", "臺中": "臺中市", "彰化": "彰化縣", "南投": "南投縣",
        "雲林": "雲林縣", "臺南": "臺南市", "高雄": "高雄市", "屏東": "屏東縣",
        "宜蘭": "宜蘭縣", "花蓮": "花蓮縣", "臺東": "臺東縣", "澎湖": "澎湖縣",
        "金門": "金門縣", "連江": "連江縣", "馬祖": "連江縣",
    }
    for short, full in short_map.items():
        if short in text_all:
            return full

    # 最後才以座標距離中心點反推
    if is_valid_tw_coord(lat, lon):
        best_city = "臺北市"
        best_dist = float("inf")
        for c_name, clat, clon in CITY_CENTROIDS:
            d = haversine_m(lat, lon, clat, clon)
            if d < best_dist:
                best_dist = d
                best_city = c_name
        return best_city

    return "臺北市"


def extract_district(address: str, raw_district: str = "") -> str:
    d = clean_cell(raw_district)
    if d and not any(k in d for k in ("警察局", "分局", "大隊", "環保局")):
        # 去除郵遞區號與縣市前綴
        d = re.sub(r"^\d{3,5}", "", d)
        d = re.sub(r"^[\u4e00-\u9fff]{2}[縣市]", "", d)
        if re.match(r"^[\u4e00-\u9fff]{1,4}[區鄉鎮市]$", d):
            return d
    m = re.search(r"(?:[縣市])?([\u4e00-\u9fff]{1,3}[區鄉鎮市])", address)
    if m:
        cand = m.group(1)
        if cand not in {"臺北市", "新北市", "桃園市", "臺中市", "臺南市", "高雄市", "基隆市", "新竹市", "嘉義市"}:
            return cand
    return d


def normalize_direction(raw_dir: str, address: str = "") -> str:
    s = clean_cell(raw_dir)
    if not s and address:
        # 僅從地址中明確方向詞抽取
        m = re.search(
            r"(雙向|南北雙向|東西雙向|南北向|東西向|北向南|南向北|東向西|西向東|往北|往南|往東|往西|北上|南下|東向|西向|北向|南向)",
            address,
        )
        if m:
            s = m.group(1)
    if not s:
        return ""

    # 雙向最高覆蓋權
    if any(k in s for k in ("雙向", "雙邊", "全向", "各方向", "南北向", "東西向", "南北", "東西")):
        if not any(k in s for k in ("北向南", "南向北", "東向西", "西向東", "往北", "往南", "往東", "往西")):
            return "雙向"
    if "雙向" in s:
        return "雙向"

    # 單向正規化：務必先比對三字明確流向（北向南/南向北/東向西/西向東），再比對兩字簡稱
    if any(k in s for k in ("北向南", "北往南")):
        return "往南"
    if any(k in s for k in ("南向北", "南往北")):
        return "往北"
    if any(k in s for k in ("東向西", "東往西")):
        return "往西"
    if any(k in s for k in ("西向東", "西往東")):
        return "往東"
    if any(k in s for k in ("北上", "往北", "北向", "北行")):
        return "往北"
    if any(k in s for k in ("南下", "往南", "南向", "南行")):
        return "往南"
    if any(k in s for k in ("往東", "東向", "東行")):
        return "往東"
    if any(k in s for k in ("往西", "西向", "西行")):
        return "往西"
    if any(k in s for k in ("往東北", "東北")):
        return "往東北"
    if any(k in s for k in ("往西北", "西北")):
        return "往西北"
    if any(k in s for k in ("往東南", "東南")):
        return "往東南"
    if any(k in s for k in ("往西南", "西南")):
        return "往西南"
    if "內環" in s or "順時針" in s:
        return "順向/內環"
    if "外環" in s or "逆時針" in s:
        return "逆向/外環"
    return s[:20]


def directions_conflict(d1: str, d2: str) -> bool:
    """判定兩個方向是否明確相反（相反方向絕不合併）。"""
    if not d1 or not d2 or d1 == "雙向" or d2 == "雙向":
        return False
    opposites = {
        ("往北", "往南"), ("往南", "往北"),
        ("往東", "往西"), ("往西", "往東"),
        ("往東北", "往西南"), ("往西南", "往東北"),
        ("往西北", "往東南"), ("往東南", "往西北"),
    }
    return (d1, d2) in opposites


def merge_directions(d1: str, d2: str) -> str:
    if d1 == "雙向" or d2 == "雙向":
        return "雙向"
    if d1 and not d2:
        return d1
    if d2 and not d1:
        return d2
    if d1 == d2:
        return d1
    return d1 or d2


def parse_speed_limit(raw_limit: object, context_text: str = "") -> str:
    """
    安全解析速限或分貝標準。
    絕不從省道/國道編號（如台64、台74、110縣道）誤抓速限！
    """
    s = clean_cell(raw_limit)
    if s:
        # 已有分貝標示
        m_db = re.search(r"(\d{2,3})\s*(?:dB|分貝)", s, re.IGNORECASE)
        m_spd = re.search(r"(\d{2,3})\s*(?:km/h|公里)?", s, re.IGNORECASE)
        if m_db and m_spd and m_db.group(1) != m_spd.group(1):
            spd_val = int(m_spd.group(1))
            if 20 <= spd_val <= 120:
                return f"{spd_val} km/h / {m_db.group(1)} dB"
        if m_db:
            return f"{m_db.group(1)} dB"
        # 純數字欄位（來自官方速限欄）
        if re.fullmatch(r"\d{2,3}", s):
            v = int(s)
            if 20 <= v <= 120:
                return f"{v} km/h"
        # 含明確 km/h 或 速限字樣
        m_explicit = re.search(r"(?:速限|限速)?\s*(\d{2,3})\s*(?:km/h|公里)", s, re.IGNORECASE)
        if m_explicit:
            v = int(m_explicit.group(1))
            if 20 <= v <= 120:
                return f"{v} km/h"
        # 多車道速限（如 60/40 km/h）
        m_dual = re.search(r"(\d{2,3}\s*/\s*\d{2,3})\s*(?:km/h|公里)?", s, re.IGNORECASE)
        if m_dual:
            return f"{m_dual.group(1).replace(' ', '')} km/h"

    # 若原始欄空，僅從 context 中找「明確帶有速限/km/h/分貝」之字樣
    if context_text:
        m_ctx = re.search(r"(?:速限|限速)\s*(\d{2,3})", context_text)
        if m_ctx:
            v = int(m_ctx.group(1))
            if 20 <= v <= 120:
                return f"{v} km/h"
        m_db = re.search(r"(\d{2,3})\s*(?:dB|分貝)", context_text, re.IGNORECASE)
        if m_db:
            return f"{m_db.group(1)} dB"
    return ""


def detect_noise_flag(text: str) -> bool:
    return any(k in text for k in NOISE_KEYWORDS)


def classify_category(text: str, default_cat: str = CAT_FIXED) -> Tuple[str, bool]:
    """嚴格歸類為 5 大互斥主類別，同時回傳是否具備聲音偵測旗標。"""
    noise_flag = detect_noise_flag(text)
    if any(k in text for k in SECTION_KEYWORDS):
        return CAT_SECTION, noise_flag
    if any(k in text for k in MOBILE_KEYWORDS):
        return CAT_MOBILE, noise_flag
    # 移除「聲音照相科技執法 / 噪音科技執法」字樣後再判斷是否真的具備路口科技執法項目
    stripped_for_tech = re.sub(r"(聲音照相|噪音|高噪音)科技執法", "", text)
    has_real_tech = any(k in stripped_for_tech for k in TECH_KEYWORDS)
    # 若為純聲音照相（非路口科技執法/固定測速附掛）
    if noise_flag and not has_real_tech and "測速" not in stripped_for_tech:
        return CAT_NOISE, True
    if has_real_tech:
        return CAT_TECH, noise_flag
    if noise_flag:
        # 同時有測速與聲音偵測 -> 歸預設（多為固定式測速）並保留 noise_flag=True 供複合備註
        return default_cat, True
    return default_cat, False


def normalize_road_key(address: str) -> str:
    s = address.replace("台", "臺")
    s = re.sub(r"^\d{3,5}", "", s)
    s = re.sub(r"[（(][^）)]*[）)]", "", s)
    s = re.sub(r"[\s,，、。\.：:；;「」『』\-_/]", "", s)
    return s.lower()


def make_id(prefix: str, key: str) -> str:
    h = hashlib.sha1(key.encode("utf-8")).hexdigest()[:12]
    return f"{prefix}_{h}"


# =============================================================================
# 採集器 A（優先權 1）：官方開放資料 API（NPA 7320 + MOTC Digiroad + 聲音照相）
# =============================================================================
def collect_official_apis() -> Tuple[List[UnifiedCamera], Dict[str, int]]:
    records: List[UnifiedCamera] = []
    stats: Dict[str, int] = {}
    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)

    # --- A1: 警政署 NPA Dataset 7320 ---
    npa_rows: List[dict] = []
    try:
        meta = sess.get(NPA_7320_META_URL, timeout=15, verify=False).json()
        csv_url = ""
        for res in meta.get("result", {}).get("distribution", []):
            fmt = str(res.get("resourceFormat", "")).upper()
            url = res.get("resourceDownloadUrl", "")
            if url and ("CSV" in fmt or url.lower().endswith(".csv")):
                csv_url = url
                break
        if csv_url:
            resp = sess.get(csv_url, timeout=25, verify=False)
            resp.encoding = "utf-8-sig"
            reader = csv.DictReader(io.StringIO(resp.text))
            for row in reader:
                if row.get("CityName") == "設置縣市" or row.get("Address") == "設置地址":
                    continue
                npa_rows.append(row)
    except Exception as exc:
        print(f"[採集器 A1] NPA 7320 連線失敗，改讀本機快取：{exc}")

    if not npa_rows and (SOURCE_CACHE_DIR / "npa_7320.json").exists():
        try:
            loaded = json.loads((SOURCE_CACHE_DIR / "npa_7320.json").read_text("utf-8"))
            npa_rows = loaded.get("records", []) if isinstance(loaded, dict) else loaded
        except Exception:
            npa_rows = []

    a1_count = 0
    for idx, row in enumerate(npa_rows):
        if not isinstance(row, dict):
            continue
        raw_city = clean_cell(row.get("CityName") or row.get("設置縣市") or row.get("city") or "")
        raw_dist = clean_cell(row.get("RegionName") or row.get("設置市區鄉鎮") or row.get("district") or "")
        addr = clean_cell(row.get("Address") or row.get("設置地址") or row.get("location") or "")
        dept = clean_cell(row.get("DeptNm") or row.get("管轄警局") or "")
        branch = clean_cell(row.get("BranchNm") or row.get("管轄分局") or "")
        raw_dir = clean_cell(row.get("direct") or row.get("拍攝方向") or row.get("direction") or "")
        raw_lim = clean_cell(row.get("limit") or row.get("速限") or row.get("limit_std") or row.get("speed_limit_kmh") or "")
        lat = parse_float(row.get("Latitude") or row.get("緯度") or row.get("lat"))
        lon = parse_float(row.get("Longitude") or row.get("經度") or row.get("lon"))
        if not is_valid_tw_coord(lat, lon):
            lat, lon = None, None
        if not addr:
            continue

        full_text = f"{raw_city} {raw_dist} {addr} {dept} {branch} {row.get('enforcement_detail', '')}"
        cat, nflag = classify_category(full_text, default_cat=CAT_FIXED)
        city = normalize_city(raw_city or dept, raw_dist, addr, lat, lon)
        dist = extract_district(addr, raw_dist)
        direction = normalize_direction(raw_dir, addr)
        speed_limit = parse_speed_limit(raw_lim, addr)

        records.append(
            UnifiedCamera(
                id=make_id("npa7320", f"{city}|{addr}|{direction}|{idx}"),
                category=cat,
                city=city,
                district=dist,
                address=addr,
                direction=direction,
                speed_limit=speed_limit,
                noise_flag=nflag,
                lat=lat,
                lon=lon,
                source_priority=1,
                sources=["政府開放資料(NPA-7320)"],
                coord_origin="official" if lat is not None else "none",
            )
        )
        a1_count += 1
    stats["A1_NPA_7320"] = a1_count

    # --- A2: 交通部運研所 MOTC Digiroad 科技執法 API ---
    digiroad_rows: List[dict] = []
    try:
        skip = 0
        while True:
            r = sess.get(
                MOTC_DIGIROAD_URL,
                params={"$top": 1000, "$skip": skip, "$format": "JSON"},
                timeout=20,
                verify=False,
            )
            if r.status_code != 200:
                break
            payload = r.json()
            if isinstance(payload, dict):
                batch = (
                    payload.get("TrafficEnforcementCameras")
                    or payload.get("records")
                    or payload.get("data")
                    or []
                )
            elif isinstance(payload, list):
                batch = payload
            else:
                batch = []
            if not batch:
                break
            digiroad_rows.extend(batch)
            if len(batch) < 1000:
                break
            skip += 1000
    except Exception as exc:
        print(f"[採集器 A2] MOTC Digiroad 連線失敗，改讀本機快取：{exc}")

    if not digiroad_rows and (SOURCE_CACHE_DIR / "motc_digiroad.json").exists():
        try:
            loaded = json.loads((SOURCE_CACHE_DIR / "motc_digiroad.json").read_text("utf-8"))
            digiroad_rows = loaded.get("records", []) if isinstance(loaded, dict) else loaded
        except Exception:
            digiroad_rows = []

    a2_count = 0
    for idx, row in enumerate(digiroad_rows):
        if not isinstance(row, dict):
            continue
        lat = parse_float(row.get("PositionLat") or row.get("lat"))
        lon = parse_float(row.get("PositionLon") or row.get("lon"))
        if not is_valid_tw_coord(lat, lon):
            lat, lon = None, None
        road = clean_cell(row.get("RoadName") or "")
        loc_desc = clean_cell(row.get("LocationDescription") or row.get("location") or "")
        addr = loc_desc if (not road or road in loc_desc) else f"{road} {loc_desc}".strip()
        if not addr:
            continue
        raw_city = clean_cell(row.get("CityName") or row.get("AuthorityName") or row.get("city") or "")
        raw_dist = clean_cell(row.get("TownName") or row.get("district") or "")
        raw_dir = clean_cell(row.get("Direction") or row.get("direction") or "")
        raw_lim = clean_cell(row.get("SpeedLimit") or row.get("limit_std") or row.get("speed_limit_kmh") or "")
        enf_types = row.get("EnforcementTypes") or row.get("enforcement_detail") or []
        if isinstance(enf_types, list):
            enf_str = "、".join(clean_cell(x) for x in enf_types if x)
        else:
            enf_str = clean_cell(enf_types)
        kind = clean_cell(row.get("FacilityKind") or row.get("category") or "")
        full_text = f"{kind} {enf_str} {addr}"

        cat, nflag = classify_category(full_text, default_cat=CAT_TECH)
        city = normalize_city(raw_city, raw_dist, addr, lat, lon)
        dist = extract_district(addr, raw_dist)
        direction = normalize_direction(raw_dir, addr)
        speed_limit = parse_speed_limit(raw_lim, full_text)

        records.append(
            UnifiedCamera(
                id=make_id("digiroad", f"{row.get('EnforcementID', idx)}|{addr}"),
                category=cat,
                city=city,
                district=dist,
                address=addr,
                direction=direction,
                speed_limit=speed_limit,
                noise_flag=nflag,
                lat=lat,
                lon=lon,
                source_priority=1,
                sources=["交通部Digiroad科技執法"],
                remarks=enf_str,
                coord_origin="official" if lat is not None else "none",
            )
        )
        a2_count += 1
    stats["A2_MOTC_Digiroad"] = a2_count

    # --- A3: 政府開放資料搜尋（科技執法 / 聲音照相，嚴格排除 GISEPA_P_18/19）+ 官方聲音照相清冊 ---
    a3_count = 0
    for kw in ("科技執法", "聲音照相"):
        try:
            r = sess.get(
                "https://data.gov.tw/api/v2/rest/datasets",
                params={"qs": kw, "size": 50},
                timeout=8,
                verify=False,
            )
            if r.status_code == 200:
                payload = r.json()
                for ds in payload.get("result", {}).get("records", []):
                    title = str(ds.get("title", ""))
                    ds_id = str(ds.get("identifier", ""))
                    if "GISEPA_P_18" in ds_id or "GISEPA_P_19" in ds_id or "監測站" in title:
                        continue
                    # 僅處理結構化 CSV/JSON 資源
                    for dist_item in ds.get("distribution", []):
                        dl_url = dist_item.get("resourceDownloadUrl", "")
                        fmt = str(dist_item.get("resourceFormat", "")).upper()
                        if dl_url and fmt in ("CSV", "JSON"):
                            # 若未來端點恢復可於此解析
                            pass
        except Exception:
            pass

    # 載入官方已驗證之固定式聲音照相清冊（含臺北市環保局28處官方PDF與各縣市環保局公告）
    if NOISE_MANUAL_JSON.exists():
        try:
            noise_items = json.loads(NOISE_MANUAL_JSON.read_text("utf-8"))
            if isinstance(noise_items, dict):
                noise_items = noise_items.get("cameras", [])
            for idx, item in enumerate(noise_items):
                addr = clean_cell(item.get("location") or item.get("address") or "")
                if not addr:
                    continue
                raw_city = clean_cell(item.get("city") or "")
                raw_dist = clean_cell(item.get("district") or "")
                lat = parse_float(item.get("lat"))
                lon = parse_float(item.get("lon"))
                if not is_valid_tw_coord(lat, lon):
                    lat, lon = None, None
                city = normalize_city(raw_city, raw_dist, addr, lat, lon)
                dist = extract_district(addr, raw_dist)
                direction = normalize_direction(item.get("direction", ""), addr)
                speed_limit = parse_speed_limit(
                    item.get("speed_limit") or item.get("limit") or item.get("db_limit") or "",
                    addr,
                )
                if not speed_limit:
                    speed_limit = "86/90 dB"
                src_name = clean_cell(item.get("source") or "環保局官方聲音照相公告")
                records.append(
                    UnifiedCamera(
                        id=make_id("noise_off", f"{city}|{addr}|{idx}"),
                        category=CAT_NOISE,
                        city=city,
                        district=dist,
                        address=addr,
                        direction=direction,
                        speed_limit=speed_limit,
                        noise_flag=True,
                        lat=lat,
                        lon=lon,
                        source_priority=1,
                        sources=[src_name],
                        coord_origin="official" if lat is not None else "none",
                    )
                )
                a3_count += 1
        except Exception as exc:
            print(f"[採集器 A3] 讀取 {NOISE_MANUAL_JSON.name} 失敗：{exc}")
    stats["A3_Official_Noise"] = a3_count

    return records, stats


# =============================================================================
# 採集器 B（優先權 2）：cctvs.doitwell.tw 全台圖譜 BFS 遍歷（支援斷點續傳快取）
# =============================================================================
def _parse_doitwell_node_to_camera(node_id: str, node: dict) -> Optional[UnifiedCamera]:
    lat = parse_float(node.get("lat"))
    lon = parse_float(node.get("lng"))
    if not is_valid_tw_coord(lat, lon):
        return None
    label_raw = str(node.get("label") or "")
    text_raw = str(node.get("text") or "")
    icon_url = str(node.get("icon") or "")

    parts = [clean_cell(p) for p in re.split(r"<br\s*/?>", label_raw, flags=re.IGNORECASE) if clean_cell(p)]
    if not parts and text_raw:
        parts = [clean_cell(text_raw)]
    if not parts:
        return None

    # 典型 label 格式：
    # [0]: "351苗栗縣頭份市"
    # [1]: "台1線95.2公里處（紡安紡織公司口），南向北"
    # [2..]: "備註:..." 或 "60"
    header = parts[0]
    raw_limit = ""
    remarks_list: List[str] = []
    addr_parts: List[str] = []

    for p in parts[1:]:
        if re.fullmatch(r"\d{2,3}", p):
            raw_limit = p
        elif p.startswith("備註:") or p.startswith("備註："):
            remarks_list.append(p.split(":", 1)[-1].split("：", 1)[-1].strip())
        elif p in ("違停", "闖紅燈", "科技執法", "聲音照相", "噪音車取締"):
            remarks_list.append(p)
        else:
            addr_parts.append(p)

    # 移除 header 中的郵遞區號
    header_clean = re.sub(r"^\d{3,5}", "", header).strip()
    addr = " ".join(addr_parts).strip() if addr_parts else header_clean
    full_text = f"{header_clean} {addr} {' '.join(remarks_list)} {text_raw}"

    city = normalize_city(header_clean, "", full_text, lat, lon)
    dist = extract_district(header_clean + " " + addr, "")
    direction = normalize_direction("", addr)
    speed_limit = parse_speed_limit(raw_limit, full_text)

    # 類別與噪音偵測旗標判斷
    # icon 參考：speed-v1-12 多為科技執法，但仍以內文為主
    default_cat = CAT_TECH if "speed-v1-12" in icon_url else CAT_FIXED
    cat, nflag = classify_category(full_text, default_cat=default_cat)

    # 若地址內含多餘的「，科技執法」或方向尾綴，保留完整地址方便辨識
    return UnifiedCamera(
        id=f"doitwell_{node_id}",
        category=cat,
        city=city,
        district=dist,
        address=addr,
        direction=direction,
        speed_limit=speed_limit,
        noise_flag=nflag,
        lat=lat,
        lon=lon,
        source_priority=2,
        sources=["cctvs.doitwell.tw"],
        remarks="、".join(dict.fromkeys(r for r in remarks_list if r)),
        coord_origin="streetview",
    )


def collect_doitwell_bfs() -> Tuple[List[UnifiedCamera], Dict[str, int]]:
    # 載入斷點續傳快取
    cache: Dict[str, dict] = {"nodes": {}, "fetched": [], "sitemap_done": False}
    if CACHE_DOITWELL.exists():
        try:
            loaded = json.loads(CACHE_DOITWELL.read_text("utf-8"))
            if isinstance(loaded, dict) and "nodes" in loaded:
                cache = loaded
        except Exception:
            pass

    nodes: Dict[str, dict] = cache.get("nodes", {})
    fetched: Set[str] = set(cache.get("fetched", []))

    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)

    # 取得全台 sitemap 種子（涵蓋 22 縣市、離島與國道）
    sitemap_ids: List[str] = []
    if not cache.get("sitemap_done"):
        try:
            r = sess.get(DOITWELL_SITEMAP_URL, timeout=20, verify=False)
            if r.status_code == 200:
                sitemap_ids = re.findall(r"/speedCameras/(\d+)</loc>", r.text)
                print(f"[採集器 B] 取得 doitwell Sitemap 種子共 {len(sitemap_ids)} 筆")
        except Exception as exc:
            print(f"[採集器 B] 讀取 Sitemap 失敗，改用跨縣市預設種子：{exc}")

    if not sitemap_ids and not nodes:
        sitemap_ids = list(FALLBACK_DOITWELL_SEEDS)

    # 建立 BFS 佇列：優先展開尚未收錄資料的跨縣市種子（交錯抽樣讓全台快速鋪滿）
    queue: deque = deque()
    queued: Set[str] = set()
    if sitemap_ids:
        # 交錯步長排序，確保南北東與離島同步展開
        stride = max(1, len(sitemap_ids) // 50)
        ordered_seeds = []
        for offset in range(stride):
            ordered_seeds.extend(sitemap_ids[offset::stride])
        for sid in ordered_seeds:
            if sid not in fetched and sid not in nodes and sid not in queued:
                queue.append(sid)
                queued.add(sid)

    lock = threading.Lock()
    fetch_count = 0
    error_count = 0

    def save_cache(done: bool = False) -> None:
        payload = {
            "updated_at": datetime.now().isoformat(timespec="seconds"),
            "sitemap_done": done,
            "fetched": sorted(fetched),
            "nodes": nodes,
        }
        tmp = CACHE_DOITWELL.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        tmp.replace(CACHE_DOITWELL)

    def fetch_one(node_id: str) -> Tuple[str, List[dict]]:
        time.sleep(0.25)  # 嚴格遵守每請求 0.25 秒間隔
        url = DOITWELL_NODE_URL.format(node_id=node_id)
        try:
            r = sess.get(url, timeout=12, verify=False)
            if r.status_code != 200:
                return node_id, []
            m = re.search(r"var locations = (\[.*?\]);", r.text)
            if not m:
                return node_id, []
            locs = json.loads(m.group(1))
            return node_id, locs if isinstance(locs, list) else []
        except Exception:
            return node_id, []

    if queue:
        print(f"[採集器 B] 啟動全台 BFS 圖譜遍歷（待探測候選 {len(queue)}，已快取節點 {len(nodes)}）...")
        workers = 6
        with ThreadPoolExecutor(max_workers=workers) as ex:
            while queue:
                batch: List[str] = []
                while queue and len(batch) < workers * 4:
                    nid = queue.popleft()
                    # 若該節點已透過鄰居的 var locations 收錄完整資料，直接略過重複請求
                    if nid in fetched or nid in nodes:
                        continue
                    batch.append(nid)
                if not batch:
                    break

                futures = {ex.submit(fetch_one, nid): nid for nid in batch}
                for fut in as_completed(futures):
                    nid, locs = fut.result()
                    with lock:
                        fetched.add(nid)
                        fetch_count += 1
                        if not locs:
                            error_count += 1
                        for loc in locs:
                            href = str(loc.get("href") or "")
                            m_id = re.search(r"/speedCameras/(\d+)$", href)
                            cid = m_id.group(1) if m_id else nid
                            lat = parse_float(loc.get("lat"))
                            lon = parse_float(loc.get("lng"))
                            if is_valid_tw_coord(lat, lon):
                                if cid not in nodes:
                                    nodes[cid] = {
                                        "lat": lat,
                                        "lng": lon,
                                        "label": loc.get("label", ""),
                                        "text": loc.get("text", ""),
                                        "href": href,
                                        "icon": loc.get("icon", ""),
                                    }
                                    # 若鄰居節點本身尚未在佇列或已抓取，排入 BFS 繼續外擴
                                    if cid not in fetched and cid not in queued and not sitemap_ids:
                                        queue.append(cid)
                                        queued.add(cid)

                        if fetch_count % 80 == 0:
                            save_cache(done=False)
                            print(
                                f"  [採集器 B] 已請求 {fetch_count} 頁 | 已收錄全台節點 {len(nodes)} 筆 | 剩餘佇列 {len(queue)}"
                            )

        save_cache(done=True)
        print(f"[採集器 B] BFS 完成：本次請求 {fetch_count} 頁（無效/逾時 {error_count}），總收錄節點 {len(nodes)} 筆")
    else:
        print(f"[採集器 B] 使用本地快取 {CACHE_DOITWELL.name}：共 {len(nodes)} 筆節點")

    records: List[UnifiedCamera] = []
    for nid, nodedata in nodes.items():
        cam = _parse_doitwell_node_to_camera(nid, nodedata)
        if cam is not None:
            records.append(cam)
    return records, {"B_Doitwell_BFS": len(records)}


# =============================================================================
# 採集器 C（優先權 3）：OpenStreetMap Overpass API 全台開源圖資
# =============================================================================
def collect_osm_overpass() -> Tuple[List[UnifiedCamera], Dict[str, int]]:
    query = """
[out:json][timeout:20];
(
  node["highway"="speed_camera"](21.8,118.2,25.5,122.2);
  way["highway"="speed_camera"](21.8,118.2,25.5,122.2);
  node["enforcement"](21.8,118.2,25.5,122.2);
  way["enforcement"](21.8,118.2,25.5,122.2);
);
out center tags;
""".strip()

    elements: List[dict] = []
    headers = {
        "User-Agent": "TaiwanEnforcementMasterDB/1.0 (+https://github.com/kousakiyui/tw-speed-cameras-data)",
        "Accept": "application/json",
    }
    for ep in OVERPASS_URLS:
        try:
            r = requests.post(ep, data={"data": query}, headers=headers, timeout=15)
            if r.status_code == 200 and r.text.strip().startswith("{"):
                elements = r.json().get("elements", [])
                print(f"[採集器 C] OSM Overpass ({ep}) 取得 {len(elements)} 筆原始圖元")
                break
            else:
                print(f"[採集器 C] OSM Overpass ({ep}) 回傳 HTTP {r.status_code}")
        except Exception as exc:
            print(f"[採集器 C] OSM Overpass ({ep}) 連線異常：{exc}")

    records: List[UnifiedCamera] = []
    for el in elements:
        tags = el.get("tags") or {}
        lat = parse_float(el.get("lat") or (el.get("center") or {}).get("lat"))
        lon = parse_float(el.get("lon") or (el.get("center") or {}).get("lon"))
        if not is_valid_tw_coord(lat, lon):
            continue
        name = clean_cell(tags.get("name") or tags.get("name:zh") or tags.get("description") or "")
        ref = clean_cell(tags.get("ref") or "")
        addr = name or ref or f"OSM 測速點 ({lat:.5f}, {lon:.5f})"
        enf = clean_cell(tags.get("enforcement") or "")
        raw_lim = clean_cell(tags.get("maxspeed") or "")
        raw_dir = clean_cell(tags.get("direction") or "")

        full_text = f"{addr} {enf} {tags.get('note', '')}"
        default_cat = CAT_TECH if enf in ("traffic_signals", "not_stopping") else CAT_FIXED
        if enf == "average_speed":
            default_cat = CAT_SECTION
        cat, nflag = classify_category(full_text, default_cat=default_cat)
        city = normalize_city("", "", full_text, lat, lon)
        dist = extract_district(addr, "")
        direction = normalize_direction(raw_dir, addr)
        speed_limit = parse_speed_limit(raw_lim, full_text)

        records.append(
            UnifiedCamera(
                id=f"osm_{el.get('type', 'n')}_{el.get('id')}",
                category=cat,
                city=city,
                district=dist,
                address=addr,
                direction=direction,
                speed_limit=speed_limit,
                noise_flag=nflag,
                lat=lat,
                lon=lon,
                source_priority=3,
                sources=["OpenStreetMap(Overpass)"],
                coord_origin="osm",
            )
        )
    return records, {"C_OSM_Overpass": len(records)}


# =============================================================================
# 採集器 D（優先權 2）：本機已下載 PDF（移動式測速 & 噪音照相）
# =============================================================================
def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _parse_pdf_tables(pdf_path: Path, default_city: str, default_cat: str) -> List[UnifiedCamera]:
    out: List[UnifiedCamera] = []
    try:
        with pdfplumber.open(str(pdf_path)) as pdf:
            header_map: Dict[str, int] = {}
            for page in pdf.pages:
                tables = page.extract_tables({"vertical_strategy": "lines", "horizontal_strategy": "lines"})
                if not tables:
                    tables = page.extract_tables()
                for tbl in tables or []:
                    for row in tbl:
                        if not row:
                            continue
                        cells = [clean_cell(c) for c in row]
                        if not any(cells):
                            continue
                        joined = "".join(cells)
                        # 偵測表頭列
                        if any(k in joined for k in ("地點", "路段", "設置位置", "執法路段")) and len(cells) >= 2:
                            header_map = {}
                            for i, c in enumerate(cells):
                                if any(k in c for k in ("行政區", "分局", "轄區", "鄉鎮")):
                                    header_map["district"] = i
                                elif any(k in c for k in ("地點", "路段", "位置", "地址")):
                                    header_map["address"] = i
                                elif any(k in c for k in ("方向", "行向")):
                                    header_map["direction"] = i
                                elif any(k in c for k in ("速限", "限速", "標準", "分貝")):
                                    header_map["limit"] = i
                            continue

                        if not header_map or "address" not in header_map:
                            continue
                        idx_addr = header_map["address"]
                        if idx_addr >= len(cells):
                            continue
                        addr = cells[idx_addr]
                        if len(addr) < 3 or any(k in addr for k in ("設置地點", "執法路段", "合計", "總計")):
                            continue
                        raw_dist = cells[header_map["district"]] if "district" in header_map and header_map["district"] < len(cells) else ""
                        raw_dir = cells[header_map["direction"]] if "direction" in header_map and header_map["direction"] < len(cells) else ""
                        raw_lim = cells[header_map["limit"]] if "limit" in header_map and header_map["limit"] < len(cells) else ""

                        city = normalize_city(default_city, raw_dist, addr)
                        dist = extract_district(addr, raw_dist)
                        direction = normalize_direction(raw_dir, addr)
                        speed_limit = parse_speed_limit(raw_lim, addr)
                        cat, nflag = classify_category(f"{pdf_path.name} {addr}", default_cat=default_cat)

                        out.append(
                            UnifiedCamera(
                                id=make_id("pdf", f"{city}|{addr}|{direction}|{cat}"),
                                category=cat,
                                city=city,
                                district=dist,
                                address=addr,
                                direction=direction,
                                speed_limit=speed_limit,
                                noise_flag=nflag or (cat == CAT_NOISE),
                                lat=None,
                                lon=None,
                                source_priority=2,
                                sources=[f"官方PDF({pdf_path.parent.name})"],
                                coord_origin="none",
                            )
                        )
    except Exception:
        pass
    return out


def collect_local_pdfs() -> Tuple[List[UnifiedCamera], Dict[str, int]]:
    records: List[UnifiedCamera] = []
    cache_file = MOBILE_PDF_DIR / "_pdf_parse_cache.json"
    pdf_cache: Dict[str, list] = {}
    if cache_file.exists():
        try:
            pdf_cache = json.loads(cache_file.read_text("utf-8"))
        except Exception:
            pdf_cache = {}

    seen_hashes: Set[str] = set()
    mobile_count = 0
    noise_count = 0

    # 1. 掃描 mobile_speed_camera_pdfs/
    if MOBILE_PDF_DIR.exists():
        for pdf_path in sorted(MOBILE_PDF_DIR.rglob("*.pdf")):
            h = _sha256_file(pdf_path)
            if h in seen_hashes:
                continue
            seen_hashes.add(h)
            folder_city = pdf_path.parent.name
            if h in pdf_cache and isinstance(pdf_cache[h], list):
                for idx, item in enumerate(pdf_cache[h]):
                    addr = clean_cell(item.get("location") or "")
                    if len(addr) < 3:
                        continue
                    raw_city = clean_cell(item.get("city") or folder_city)
                    raw_dist = clean_cell(item.get("district") or "")
                    raw_dir = clean_cell(item.get("direction") or "")
                    raw_lim = clean_cell(item.get("limit") or "")
                    city = normalize_city(raw_city, raw_dist, addr)
                    dist = extract_district(addr, raw_dist)
                    direction = normalize_direction(raw_dir, addr)
                    speed_limit = parse_speed_limit(raw_lim, addr)
                    records.append(
                        UnifiedCamera(
                            id=make_id("mobpdf", f"{city}|{addr}|{direction}|{idx}"),
                            category=CAT_MOBILE,
                            city=city,
                            district=dist,
                            address=addr,
                            direction=direction,
                            speed_limit=speed_limit,
                            noise_flag=detect_noise_flag(addr),
                            lat=None,
                            lon=None,
                            source_priority=2,
                            sources=[f"官方移動式PDF({folder_city})"],
                            coord_origin="none",
                        )
                    )
                    mobile_count += 1
            else:
                parsed = _parse_pdf_tables(pdf_path, folder_city, CAT_MOBILE)
                records.extend(parsed)
                mobile_count += len(parsed)

    # 2. 掃描 noise_pdfs/（若存在）
    if NOISE_PDF_DIR.exists():
        for pdf_path in sorted(NOISE_PDF_DIR.rglob("*.pdf")):
            h = _sha256_file(pdf_path)
            if h in seen_hashes:
                continue
            seen_hashes.add(h)
            parsed = _parse_pdf_tables(pdf_path, pdf_path.parent.name, CAT_NOISE)
            records.extend(parsed)
            noise_count += len(parsed)

    return records, {"D_Mobile_PDF": mobile_count, "D_Noise_PDF": noise_count}


# =============================================================================
# 第二階段：Geopy 座標補全（每秒節流 1 次 + cache_geocode.json）
# =============================================================================
def geocode_missing_official_points(
    records: List[UnifiedCamera], max_live_queries: int = 40
) -> int:
    geo_cache: Dict[str, Optional[List[float]]] = {}
    if CACHE_GEOCODE.exists():
        try:
            geo_cache = json.loads(CACHE_GEOCODE.read_text("utf-8"))
        except Exception:
            geo_cache = {}
    elif LEGACY_GEOCODE_CACHE.exists():
        # 承接既有快取，避免對已反查過的官方門牌重複送出網路請求
        try:
            legacy = json.loads(LEGACY_GEOCODE_CACHE.read_text("utf-8"))
            for k, v in legacy.items():
                if isinstance(v, dict) and v.get("lat") and v.get("lon"):
                    geo_cache[k] = [float(v["lat"]), float(v["lon"])]
                elif isinstance(v, list) and len(v) == 2:
                    geo_cache[k] = [float(v[0]), float(v[1])]
        except Exception:
            pass

    arcgis = ArcGIS(timeout=10)
    nominatim = Nominatim(user_agent="tw_unified_enforcement_master_v1", timeout=10)
    rate_arcgis = RateLimiter(arcgis.geocode, min_delay_seconds=1.0, swallow_exceptions=True)
    rate_nom = RateLimiter(nominatim.geocode, min_delay_seconds=1.0, swallow_exceptions=True)

    filled = 0
    live_queries = 0
    dirty = False

    # 僅針對缺座標的固定型官方點位（優先權 1 或非流動式）進行地理編碼
    for cam in records:
        if cam.lat is not None and cam.lon is not None:
            continue
        if cam.category == CAT_MOBILE:
            continue  # 流動式多為純路段清冊，保留文字去重，避免大量無門牌路段拖慢執行
        query_addr = f"台灣{cam.city}{cam.district}{cam.address}".replace("台灣國道", "台灣")
        query_addr = re.sub(r"[（(][^）)]*[）)]", "", query_addr).strip()
        if len(query_addr) < 5:
            continue

        if query_addr in geo_cache:
            cached = geo_cache[query_addr]
            if cached and is_valid_tw_coord(cached[0], cached[1]):
                cam.lat, cam.lon = cached[0], cached[1]
                cam.coord_origin = "geocoded"
                filled += 1
            continue

        if live_queries >= max_live_queries:
            continue

        live_queries += 1
        loc = rate_arcgis(query_addr)
        if not loc:
            loc = rate_nom(query_addr)

        if loc and is_valid_tw_coord(loc.latitude, loc.longitude):
            cam.lat = round(float(loc.latitude), 6)
            cam.lon = round(float(loc.longitude), 6)
            cam.coord_origin = "geocoded"
            geo_cache[query_addr] = [cam.lat, cam.lon]
            filled += 1
        else:
            geo_cache[query_addr] = None
        dirty = True

    if dirty or (not CACHE_GEOCODE.exists() and geo_cache):
        CACHE_GEOCODE.write_text(
            json.dumps(geo_cache, ensure_ascii=False, indent=2), encoding="utf-8"
        )
    return filled


# =============================================================================
# 第二階段：50 公尺 Haversine 空間聚類與屬性合併引擎
# =============================================================================
def _coord_rank(cam: UnifiedCamera) -> int:
    # 優先採用街景實測 (Priority 2 doitwell) 或官方高精度座標 (Priority 1)
    rank_map = {"streetview": 4, "official": 3, "osm": 2, "geocoded": 1, "none": 0}
    return rank_map.get(cam.coord_origin, 0)


def _should_merge_spatial(a: UnifiedCamera, b: UnifiedCamera) -> bool:
    if a.lat is None or a.lon is None or b.lat is None or b.lon is None:
        return False
    if directions_conflict(a.direction, b.direction):
        return False
    dist_m = haversine_m(a.lat, a.lon, b.lat, b.lon)
    if dist_m >= 50.0:
        return False

    # 規則 1：同主類別
    if a.category == b.category:
        return True
    # 規則 2：固定式測速 + 路口科技執法（且非相反方向）
    pair = {a.category, b.category}
    if pair == {CAT_FIXED, CAT_TECH}:
        return True
    # 規則 3：複合聲音偵測整併（任一方為固定式聲音照相，另一方為固定測速/科技執法，同桿共構）
    if CAT_NOISE in pair and (CAT_FIXED in pair or CAT_TECH in pair):
        return True
    return False


def _merge_two(base: UnifiedCamera, other: UnifiedCamera) -> UnifiedCamera:
    # 座標：優先街景實測或官方高精度
    if _coord_rank(other) > _coord_rank(base):
        lat, lon, coord_origin = other.lat, other.lon, other.coord_origin
    else:
        lat, lon, coord_origin = base.lat, base.lon, base.coord_origin

    # 官方屬性優先（source_priority 數字越小越優先）
    primary, secondary = (base, other) if base.source_priority <= other.source_priority else (other, base)

    # 類別決定：
    # - 若一為固定測速、一為科技執法 -> 以科技執法為主（複合功能）
    # - 若一為聲音照相、一為測速/科技執法 -> 保留測速/科技執法為主類別並設 noise_flag=True
    pair = {base.category, other.category}
    if CAT_NOISE in pair and (CAT_FIXED in pair or CAT_TECH in pair):
        category = CAT_TECH if CAT_TECH in pair else CAT_FIXED
        noise_flag = True
    elif pair == {CAT_FIXED, CAT_TECH}:
        category = CAT_TECH
        noise_flag = base.noise_flag or other.noise_flag
    else:
        category = primary.category
        noise_flag = base.noise_flag or other.noise_flag

    # 速限：優先官方，若官方缺則補次要來源
    speed_limit = primary.speed_limit or secondary.speed_limit
    # 方向：雙向最高覆蓋權
    direction = merge_directions(primary.direction, secondary.direction)
    # 行政區與地址：優先官方且非 OSM 座標佔位字
    address = primary.address
    if secondary.address and (
        address.startswith("OSM 測速點") or len(address) < 4
    ):
        address = secondary.address
    district = primary.district or secondary.district
    city = primary.city if primary.city != "臺北市" or secondary.city == "臺北市" else secondary.city
    if primary.source_priority == 1:
        city = primary.city

    # 備註合併
    rem_parts: List[str] = []
    for r in (primary.remarks, secondary.remarks):
        if r:
            for item in re.split(r"[、,，;；]", r):
                item = item.strip()
                if item and item not in rem_parts:
                    rem_parts.append(item)

    # 來源聯集
    merged_sources = list(dict.fromkeys(base.sources + other.sources))

    return UnifiedCamera(
        id=primary.id,
        category=category,
        city=city,
        district=district,
        address=address,
        direction=direction,
        speed_limit=speed_limit,
        noise_flag=noise_flag,
        lat=lat,
        lon=lon,
        source_priority=min(base.source_priority, other.source_priority),
        sources=merged_sources,
        remarks="、".join(rem_parts),
        coord_origin=coord_origin,
    )


def deduplicate_and_merge(records: List[UnifiedCamera]) -> Tuple[List[UnifiedCamera], int]:
    """
    先將有座標點位依優先權排序後以空間格網（~55m）執行 50m Haversine 聚類合併；
    再將無座標純文字路段以「縣市 + 正規化路名 + 方向 + 類別」去重。
    """
    with_gps = [r for r in records if r.lat is not None and r.lon is not None]
    without_gps = [r for r in records if r.lat is None or r.lon is None]

    # 排序：官方優先 (priority 1 -> 2 -> 3)，確保主紀錄穩定
    with_gps.sort(key=lambda c: (c.source_priority, CATEGORY_RANK.get(c.category, 9), c.id))

    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    clusters: List[UnifiedCamera] = []
    merged_gps_count = 0

    cell_size = 0.0005  # 約 55 公尺

    for cam in with_gps:
        gx = int(math.floor(cam.lat / cell_size))
        gy = int(math.floor(cam.lon / cell_size))
        matched_idx: Optional[int] = None
        best_dist = 50.0

        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for idx in grid.get((gx + dx, gy + dy), ()):
                    cand = clusters[idx]
                    if _should_merge_spatial(cand, cam):
                        d = haversine_m(cand.lat, cand.lon, cam.lat, cam.lon)
                        if d < best_dist:
                            best_dist = d
                            matched_idx = idx

        if matched_idx is not None:
            clusters[matched_idx] = _merge_two(clusters[matched_idx], cam)
            merged_gps_count += 1
        else:
            new_idx = len(clusters)
            clusters.append(cam)
            grid[(gx, gy)].append(new_idx)

    # 無座標純文字點位去重
    text_map: Dict[Tuple[str, str, str, str], UnifiedCamera] = {}
    merged_text_count = 0
    for cam in without_gps:
        rkey = normalize_road_key(cam.address)
        if not rkey:
            continue
        tkey = (cam.city, cam.category, rkey, cam.direction)
        if tkey in text_map:
            text_map[tkey] = _merge_two(text_map[tkey], cam)
            merged_text_count += 1
        else:
            text_map[tkey] = cam

    final_list = clusters + list(text_map.values())
    final_list.sort(
        key=lambda c: (
            CITY_RANK.get(c.city, 99),
            CATEGORY_RANK.get(c.category, 9),
            c.district,
            c.address,
        )
    )
    return final_list, (merged_gps_count + merged_text_count)


# =============================================================================
# 第三階段：輸出零重複的全台統一 Markdown 總表
# =============================================================================
def write_clean_markdown(
    cameras: List[UnifiedCamera],
    raw_total: int,
    merged_count: int,
    collector_stats: Dict[str, int],
    geocoded_count: int,
) -> None:
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    net_total = len(cameras)
    gps_count = sum(1 for c in cameras if c.lat is not None and c.lon is not None)
    noise_attached_count = sum(
        1 for c in cameras if c.noise_flag and c.category != CAT_NOISE
    )
    dedup_rate = (merged_count / raw_total * 100.0) if raw_total else 0.0

    cat_counts = Counter(c.category for c in cameras)
    by_city: Dict[str, List[UnifiedCamera]] = defaultdict(list)
    for c in cameras:
        by_city[c.city].append(c)

    lines: List[str] = []
    lines.append("# 全台統一交通執法資料庫總表（零重複淨化版）")
    lines.append("")
    lines.append(f"> 產生時間：{now_str} ｜ 空間去重閾值：50 公尺（Haversine 球面距離，相反方向隔離）")
    lines.append("")
    lines.append("## 資料庫健康度與去重報告")
    lines.append("")
    lines.append("| 指標項目 | 數值 |")
    lines.append("| :--- | ---: |")
    lines.append(f"| 原始採集總筆數（合併前） | {raw_total:,} |")
    lines.append(f"| 空間與文字去重合併筆數 | {merged_count:,}（重複率 {dedup_rate:.1f}%） |")
    lines.append(f"| 去重後淨點位數 | **{net_total:,}** |")
    lines.append(f"| 具備精確 WGS84 座標點位 | {gps_count:,}（{gps_count / max(1, net_total) * 100:.1f}%） |")
    lines.append(f"| Geopy 自動補全座標筆數 | {geocoded_count:,} |")
    lines.append(f"| 複合設備整併 `[附掛聲音偵測]` 筆數 | {noise_attached_count:,} |")
    lines.append("")

    lines.append("### 各採集器原始筆數明細")
    lines.append("")
    lines.append("| 採集器來源 | 原始筆數 |")
    lines.append("| :--- | ---: |")
    for k, v in collector_stats.items():
        lines.append(f"| {clean_cell(k)} | {v:,} |")
    lines.append("")

    lines.append("### 五大執法類別分佈")
    lines.append("")
    lines.append("| 執法類別 | 淨點位數 | 佔比 |")
    lines.append("| :--- | ---: | ---: |")
    for cat in CATEGORY_ORDER:
        cnt = cat_counts.get(cat, 0)
        pct = cnt / max(1, net_total) * 100.0
        lines.append(f"| {cat} | {cnt:,} | {pct:.1f}% |")
    lines.append("")

    lines.append("### 各縣市（22 縣市＋國道）數量統計表")
    lines.append("")
    lines.append(
        "| 縣市／國道 | 總計 | 固定式測速 | 區間測速 | 路口科技執法 | 固定式聲音照相 | 流動式測速 |"
    )
    lines.append("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for city in CITY_ORDER:
        items = by_city.get(city, [])
        c_sub = Counter(x.category for x in items)
        lines.append(
            f"| {city} | {len(items):,} | {c_sub[CAT_FIXED]:,} | {c_sub[CAT_SECTION]:,} "
            f"| {c_sub[CAT_TECH]:,} | {c_sub[CAT_NOISE]:,} | {c_sub[CAT_MOBILE]:,} |"
        )
    lines.append("")
    lines.append("---")
    lines.append("")

    # 各縣市分章節明細表
    for city in CITY_ORDER:
        items = by_city.get(city, [])
        if not items:
            continue
        lines.append(f"## {city}（共 {len(items):,} 處）")
        lines.append("")
        lines.append(
            "| 行政區 | 執法類別 | 設置地點/路段 | 拍攝方向 | 速限/管制標準 | 複合功能備註(如聲音偵測) | 緯度 | 經度 | Google Maps | 資料來源 |"
        )
        lines.append(
            "| :--- | :--- | :--- | :--- | :--- | :--- | ---: | ---: | :---: | :--- |"
        )

        for cam in items:
            dist_s = clean_cell(cam.district) or "-"
            cat_s = clean_cell(cam.category)
            addr_s = clean_cell(cam.address)
            dir_s = clean_cell(cam.direction) or "-"
            lim_s = clean_cell(cam.speed_limit) or "-"

            note_parts: List[str] = []
            if cam.noise_flag and cam.category != CAT_NOISE:
                note_parts.append("[附掛聲音偵測]")
            if cam.remarks:
                note_parts.append(clean_cell(cam.remarks))
            note_s = " ".join(note_parts) if note_parts else "-"

            if cam.lat is not None and cam.lon is not None:
                lat_s = f"{cam.lat:.5f}"
                lon_s = f"{cam.lon:.5f}"
                gmap_s = f"[地圖](https://www.google.com/maps/search/?api=1&query={lat_s},{lon_s})"
            else:
                lat_s = "-"
                lon_s = "-"
                gmap_s = "-"

            src_s = clean_cell("、".join(cam.sources))
            lines.append(
                f"| {dist_s} | {cat_s} | {addr_s} | {dir_s} | {lim_s} | {note_s} | {lat_s} | {lon_s} | {gmap_s} | {src_s} |"
            )
        lines.append("")

    OUTPUT_MD.write_text("\n".join(lines), encoding="utf-8")


# =============================================================================
# 主流程
# =============================================================================
def main() -> None:
    t0 = time.time()
    print("=== 全台統一交通執法資料庫整合引擎啟動 ===")

    all_records: List[UnifiedCamera] = []
    collector_stats: Dict[str, int] = {}

    # 採集器 A
    recs_a, stats_a = collect_official_apis()
    all_records.extend(recs_a)
    collector_stats.update(stats_a)
    print(f"[完成] 採集器 A（官方開放資料）：{len(recs_a)} 筆 {stats_a}")

    # 採集器 B
    recs_b, stats_b = collect_doitwell_bfs()
    all_records.extend(recs_b)
    collector_stats.update(stats_b)
    print(f"[完成] 採集器 B（cctvs.doitwell.tw）：{len(recs_b)} 筆")

    # 採集器 C
    recs_c, stats_c = collect_osm_overpass()
    all_records.extend(recs_c)
    collector_stats.update(stats_c)
    print(f"[完成] 採集器 C（OSM Overpass）：{len(recs_c)} 筆")

    # 採集器 D
    recs_d, stats_d = collect_local_pdfs()
    all_records.extend(recs_d)
    collector_stats.update(stats_d)
    print(f"[完成] 採集器 D（本機官方 PDF）：{len(recs_d)} 筆 {stats_d}")

    raw_total = len(all_records)
    print(f"\n[第二階段] 開始座標補全與 50m Haversine 空間聚類去重（原始總筆數：{raw_total}）...")
    geocoded_count = geocode_missing_official_points(all_records, max_live_queries=40)
    print(f"  -> Geopy 補全座標：{geocoded_count} 筆")

    clean_cameras, merged_count = deduplicate_and_merge(all_records)
    print(f"  -> 去重合併：{merged_count} 筆 | 淨點位數：{len(clean_cameras)} 筆")

    print(f"\n[第三階段] 輸出 Markdown 總表至 {OUTPUT_MD.name} ...")
    write_clean_markdown(
        clean_cameras,
        raw_total=raw_total,
        merged_count=merged_count,
        collector_stats=collector_stats,
        geocoded_count=geocoded_count,
    )

    elapsed = time.time() - t0
    print(f"=== 全部完成！耗時 {elapsed:.1f} 秒，已產出 {OUTPUT_MD} ===")


if __name__ == "__main__":
    main()
