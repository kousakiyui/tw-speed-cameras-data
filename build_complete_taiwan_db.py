#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
全台交通與噪音科技執法統一資料庫建構專案 (build_complete_taiwan_db.py)
從零開始（無需任何前置檔案）自動執行：
  第一階段：五大採集引擎全量抓取
    - 引擎 A (優先權 1)：政府資料開放平臺 NPA 7320 + 交通部 Digiroad + 科技執法/聲音照相/區間測速檢索
    - 引擎 B (優先權 2)：cctvs.doitwell.tw 全台含離島蜘蛛網 BFS 圖譜遍歷（./cache/doitwell_cache.json）
    - 引擎 C (優先權 3)：OpenStreetMap Overpass API 全台及金馬澎開源圖資
    - 引擎 D (優先權 2)：新北／臺北交通大隊公告欄「移動式測速」PDF 自動下載與 pdfplumber 表格解析
    - 引擎 E (優先權 2)：六都環保局「固定式／類固定式聲音照相」網頁表格與 PDF 專區補齊
  第二階段：Geopy 門牌地理編碼 + 互斥主類別／方向正規化 + 50 公尺 Haversine 空間聚類去重與複合設備整併
  第三階段：同時輸出 ./taiwan_master_enforcement.json 與 ./taiwan_master_enforcement.md
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import re
import threading
import time
import warnings
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple
from urllib.parse import urljoin

import pdfplumber
import requests
import urllib3
from bs4 import BeautifulSoup
from geopy.extra.rate_limiter import RateLimiter
from geopy.geocoders import ArcGIS, Nominatim

warnings.filterwarnings("ignore")
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# =============================================================================
# 路徑與常數設定
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent
CACHE_DIR = BASE_DIR / "cache"
PDF_CACHE_DIR = CACHE_DIR / "pdfs"
DOITWELL_CACHE_FILE = CACHE_DIR / "doitwell_cache.json"
GEOCODE_CACHE_FILE = CACHE_DIR / "geocode_cache.json"
PDF_META_CACHE_FILE = CACHE_DIR / "pdf_meta_cache.json"

OUTPUT_JSON = BASE_DIR / "taiwan_master_enforcement.json"
OUTPUT_MD = BASE_DIR / "taiwan_master_enforcement.md"

NPA_7320_META_URL = "https://data.gov.tw/api/v2/rest/dataset/7320"
MOTC_DIGIROAD_URL = (
    "https://digiroad.transportdata.tw/api/v1/Digiroad/Facility/TrafficEnforcementCamera"
)
DOITWELL_HOME_URL = "https://cctvs.doitwell.tw/speedCameras/"
DOITWELL_SITEMAP_URL = "https://cctvs.doitwell.tw/speedCameras/theSpeedCameras.xml"
DOITWELL_NODE_URL = "https://cctvs.doitwell.tw/speedCameras/{node_id}"
OVERPASS_URLS = [
    "https://overpass-api.de/api/interpreter",
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
]

# 引擎 D：新北與臺北交通大隊公告欄
NTPC_NEWS_BASE = "https://www.traffic.police.ntpc.gov.tw/lp-1431-26.html"
TPE_NEWS_BASE = (
    "https://td.police.gov.taipei/News.aspx?n=19D8A24A22325413&sms=9D72E82EC16F3E64"
)
MOBILE_TITLE_REGEX = re.compile(
    r"(移動式|非固定式|科學儀器).*(測速|測照|執法).*(地點|路段|一覽表|公告)"
)

# 引擎 E：六都環保局聲音照相專區（含官方已發布之固定式聲音照相 PDF 與網頁）
EPB_NOISE_TARGETS: List[Tuple[str, str, str]] = [
    (
        "臺北市",
        "臺北市環保局固定式聲音照相PDF",
        "https://www-ws.gov.taipei/001/Upload/448/relfile/33986/8333740/a3d5fa8b-034b-4a43-89b2-3b4d08aef40a.pdf",
    ),
    (
        "新北市",
        "新北市環保局聲音照相專區",
        "https://www.epd.ntpc.gov.tw/Article?catID=1957",
    ),
    (
        "桃園市",
        "桃園市環保局靜桃專案",
        "https://noise.tydep.gov.tw/",
    ),
    (
        "臺中市",
        "臺中市環保局聲音照相專區",
        "https://www.epb.taichung.gov.tw/1690837/Lpsimplelist",
    ),
    (
        "臺南市",
        "臺南市環保局類固定式聲音照相",
        "https://web.tainan.gov.tw/epb/News.aspx?n=16107&sms=17574",
    ),
    (
        "高雄市",
        "高雄市環保局聲音照相專區",
        "https://ksepb.kcg.gov.tw/",
    ),
]

# 引擎 B 內建多組地理種子（含指定桃園種子與全台各區/國道種子）
BUILTIN_DOITWELL_SEEDS = [
    "4868212199",  # 桃園龍潭
    "5036211104",  # 桃園觀音
    "4937212051",  # 桃園平鎮
    "4961212584",  # 桃園中壢
    "4683208904",  # 苗栗頭份
    "4277207509",  # 臺中豐原
    "3637204679",  # 雲林大埤
]

# 全台及金馬澎邊界框
TW_LAT_MIN, TW_LAT_MAX = 21.80, 26.40
TW_LON_MIN, TW_LON_MAX = 118.10, 122.20

# 五大互斥主類別
CAT_FIXED = "固定式測速"
CAT_SECTION = "區間測速"
CAT_TECH = "路口科技執法"
CAT_NOISE = "固定式聲音照相"
CAT_MOBILE = "流動式測速"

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

# 易誤判行政區對照表（特別強化高雄外圍行政區與直轄市行政區）
DISTRICT_TO_CITY: Dict[str, str] = {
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
    "大同區": "臺北市", "松山區": "臺北市", "萬華區": "臺北市", "士林區": "臺北市",
    "北投區": "臺北市", "內湖區": "臺北市", "南港區": "臺北市", "文山區": "臺北市",
    "板橋區": "新北市", "三重區": "新北市", "中和區": "新北市", "永和區": "新北市",
    "新莊區": "新北市", "新店區": "新北市", "樹林區": "新北市", "鶯歌區": "新北市",
    "三峽區": "新北市", "淡水區": "新北市", "汐止區": "新北市", "瑞芳區": "新北市",
    "土城區": "新北市", "蘆洲區": "新北市", "五股區": "新北市", "泰山區": "新北市",
    "林口區": "新北市", "深坑區": "新北市", "石碇區": "新北市", "坪林區": "新北市",
    "三芝區": "新北市", "石門區": "新北市", "八里區": "新北市", "平溪區": "新北市",
    "雙溪區": "新北市", "貢寮區": "新北市", "金山區": "新北市", "萬里區": "新北市",
    "烏來區": "新北市",
    "桃園區": "桃園市", "中壢區": "桃園市", "大溪區": "桃園市", "楊梅區": "桃園市",
    "蘆竹區": "桃園市", "大園區": "桃園市", "龜山區": "桃園市", "八德區": "桃園市",
    "龍潭區": "桃園市", "平鎮區": "桃園市", "新屋區": "桃園市", "觀音區": "桃園市",
    "復興區": "桃園市",
    "西屯區": "臺中市", "南屯區": "臺中市", "北屯區": "臺中市", "豐原區": "臺中市",
    "大里區": "臺中市", "太平區": "臺中市", "清水區": "臺中市", "沙鹿區": "臺中市",
    "大甲區": "臺中市", "東勢區": "臺中市", "梧棲區": "臺中市", "烏日區": "臺中市",
    "神岡區": "臺中市", "大肚區": "臺中市", "大雅區": "臺中市", "后里區": "臺中市",
    "霧峰區": "臺中市", "潭子區": "臺中市", "龍井區": "臺中市", "外埔區": "臺中市",
    "和平區": "臺中市", "石岡區": "臺中市", "新社區": "臺中市",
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

HTTP_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}


# =============================================================================
# 標準物件 CameraRecord
# =============================================================================
@dataclass
class CameraRecord:
    uid: str
    category: str
    city: str
    district: str
    address: str
    direction: str
    speed_limit: str
    noise_flag: bool
    lat: Optional[float]
    lon: Optional[float]
    priority: int
    sources: List[str] = field(default_factory=list)
    raw_note: str = ""
    coord_origin: str = "none"  # streetview / official / osm / geocoded / none


# =============================================================================
# 共用工具函式
# =============================================================================
def clean_cell(val: object) -> str:
    if val is None:
        return ""
    s = str(val).replace("\r", " ").replace("\n", " ").replace("|", "／")
    return re.sub(r"\s+", " ", s).strip()


def parse_float(val: object) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip()
    if not s:
        return None
    try:
        f = float(s)
        return None if (math.isnan(f) or math.isinf(f)) else f
    except ValueError:
        return None


def is_valid_tw_coord(lat: Optional[float], lon: Optional[float]) -> bool:
    if lat is None or lon is None:
        return False
    return (TW_LAT_MIN <= lat <= TW_LAT_MAX) and (TW_LON_MIN <= lon <= TW_LON_MAX)


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2.0) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2.0) ** 2
    return 2.0 * r * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))


def make_uid(prefix: str, key: str) -> str:
    return f"{prefix}_{hashlib.sha1(key.encode('utf-8')).hexdigest()[:12]}"


def normalize_city(
    raw_city: str,
    raw_district: str = "",
    raw_address: str = "",
    lat: Optional[float] = None,
    lon: Optional[float] = None,
) -> str:
    rc = raw_city.replace("台", "臺")
    ra = raw_address.replace("台", "臺")
    text_all = f"{rc} {raw_district.replace('台', '臺')} {ra}"

    if (
        "國道" in rc
        or "高公局" in rc
        or re.search(r"國道[1-9一二三四五六七八九十]+號", ra)
        or re.match(r"^\s*國[1-9]\b", ra)
    ):
        if "國道公路警察局" in rc or rc.strip() == "國道":
            return "國道"
        if not any(c in rc for c in CITY_ORDER[:-1]):
            return "國道"

    for city in CITY_ORDER[:-1]:
        if city in rc:
            return city
    for city in CITY_ORDER[:-1]:
        if city in ra:
            return city

    d_clean = raw_district.replace("台", "臺").strip()
    if d_clean in DISTRICT_TO_CITY:
        return DISTRICT_TO_CITY[d_clean]
    for d_name, c_name in DISTRICT_TO_CITY.items():
        if d_name in text_all:
            return c_name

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
        d = re.sub(r"^\d{3,5}", "", d)
        d = re.sub(r"^[\u4e00-\u9fff]{2}[縣市]", "", d)
        if re.match(r"^[\u4e00-\u9fff]{1,4}[區鄉鎮市]$", d):
            return d
    m = re.search(r"(?:[縣市])?([\u4e00-\u9fff]{1,3}[區鄉鎮市])", address)
    if m:
        cand = m.group(1)
        if cand not in {
            "臺北市", "新北市", "桃園市", "臺中市", "臺南市", "高雄市",
            "基隆市", "新竹市", "嘉義市",
        }:
            return cand
    return d


# 地標／鄉鎮市區 WGS84 參考座標表（用於將「往大溪方向」「往市區」等相對行向精準換算為標準方位）
DIRECTION_LANDMARKS: Dict[str, Tuple[float, float]] = {
    # 桃園市各區與主要地標／幹道
    "桃園市區": (24.9936, 121.3010), "桃園車站": (24.9892, 121.3135), "桃園交流道": (25.0268, 121.2980),
    "桃園": (24.9936, 121.3010), "市府": (24.9934, 121.3010),
    "中壢": (24.9537, 121.2256), "平鎮": (24.9296, 121.2054), "八德": (24.9288, 121.2848),
    "大溪": (24.8806, 121.2869), "大園": (25.0644, 121.1965), "蘆竹": (25.0456, 121.2928),
    "龜山": (24.9924, 121.3375), "龍潭": (24.8647, 121.2116), "新屋": (24.9722, 121.1064),
    "觀音": (25.0358, 121.0827), "復興": (24.8213, 121.3516), "楊梅": (24.9075, 121.1459),
    "新莊": (25.0359, 121.4326), "新豐": (24.8998, 120.9854),
    "高鐵站": (25.0130, 121.2150), "高鐵": (25.0130, 121.2150),
    "中原大學": (24.9576, 121.2410), "體育大學": (25.0405, 121.3879),
    "石門水庫": (24.8115, 121.2464), "永安漁港": (24.9839, 121.0124),
    "埔心": (24.9195, 121.1835), "山腳": (25.0847, 121.2896), "大埔": (25.0445, 121.3588),
    "員樹林": (24.8898, 121.2683),
    "國道二號": (25.0442, 121.2135), "台66快速道路": (24.9061, 121.2313),
    "榮民南路": (24.9467, 121.2582), "環中東路": (24.9614, 121.2512),
    "興豐路": (24.9284, 121.2856), "大鶯路": (24.8920, 121.2920),
    "中豐路": (24.9225, 121.2130), "環南路": (24.9445, 121.2185),
    "大興西路": (25.0136, 121.2974), "寶慶路": (25.0185, 121.2945),
    # 臺北市
    "台北市": (25.0375, 121.5637), "臺北市": (25.0375, 121.5637),
}

# 各行政區「往市區」預設中心點
DISTRICT_CENTER_FOR_CITYWARD: Dict[str, Tuple[float, float]] = {
    "中壢區": (24.9537, 121.2256),
    "龍潭區": (24.8647, 121.2116),
    "桃園區": (24.9936, 121.3010),
    "北投區": (25.0375, 121.5637),
    "士林區": (25.0375, 121.5637),
}

VALID_DIRECTIONS = {"北上", "南下", "東向", "西向", "雙向", ""}


def _bearing_to_cardinal(lat1: float, lon1: float, lat2: float, lon2: float) -> str:
    dlat = lat2 - lat1
    dlon = (lon2 - lon1) * math.cos(math.radians((lat1 + lat2) / 2.0))
    ang = math.degrees(math.atan2(dlon, dlat))
    if -45.0 <= ang < 45.0:
        return "北上"
    if 45.0 <= ang < 135.0:
        return "東向"
    if -135.0 <= ang < -45.0:
        return "西向"
    return "南下"


def normalize_direction(
    raw_dir: str,
    address: str = "",
    city: str = "",
    district: str = "",
    lat: Optional[float] = None,
    lon: Optional[float] = None,
) -> Tuple[str, str]:
    """
    嚴格正規化為 {"北上", "南下", "東向", "西向", "雙向", ""}，
    並回傳 (標準化方向, 保留之原始行向備註)。
    """
    orig = clean_cell(raw_dir)
    s = orig
    if not s and address:
        m = re.search(
            r"(雙向|南北雙向|東西雙向|南北向|東西向|北向南|南向北|東向西|西向東|往北|往南|往東|往西|北上|南下|東向|西向|北向|南向)",
            address,
        )
        if m:
            s = m.group(1)
    if not s:
        return "", ""

    # 1. 雙向／全向／多向
    if any(k in s for k in ("雙向", "雙邊", "全向", "全行向", "多向", "各方向")) or (
        any(k in s for k in ("南北向", "東西向", "南北", "東西"))
        and not any(k in s for k in ("北向南", "南向北", "東向西", "西向東", "往北", "往南", "往東", "往西"))
    ):
        return "雙向", (f"原行向:{orig}" if orig and orig not in VALID_DIRECTIONS else "")

    # 2. 明確單向（先三字流向、再兩字方位）
    def _match_cardinal(txt: str) -> str:
        if any(k in txt for k in ("北向南", "北往南")):
            return "南下"
        if any(k in txt for k in ("南向北", "南往北")):
            return "北上"
        if any(k in txt for k in ("東向西", "東往西")):
            return "西向"
        if any(k in txt for k in ("西向東", "西往東")):
            return "東向"
        if any(k in txt for k in ("北上", "往北", "北向", "北行")):
            return "北上"
        if any(k in txt for k in ("南下", "往南", "南向", "南行")):
            return "南下"
        if any(k in txt for k in ("往東", "東向", "東行")):
            return "東向"
        if any(k in txt for k in ("往西", "西向", "西行")):
            return "西向"
        return ""

    card = _match_cardinal(s)
    if card:
        return card, ""

    # 若方向欄無明確方位，但地址內已明示 (東向)/(西向) 等（如金門大橋）
    if address:
        addr_card = _match_cardinal(address)
        if addr_card:
            return addr_card, (f"原行向:{orig}" if orig else "")

    # 3. 明確無法判定方位之「單向」-> 留空（安全雙向警示），備註保留原文
    if s == "單向":
        return "", "原行向:單向"

    # 4. 陽明山／北投下山方向
    if "下山" in s and city == "臺北市":
        return "南下", f"原行向:{orig}"

    # 5. 有 GPS 座標時，透過目標地標座標計算真實大地測量方位角 (Bearing)
    if is_valid_tw_coord(lat, lon):
        if "市區" in s and district in DISTRICT_CENTER_FOR_CITYWARD:
            tlat, tlon = DISTRICT_CENTER_FOR_CITYWARD[district]
            return _bearing_to_cardinal(lat, lon, tlat, tlon), f"原行向:{orig}"
        for lm_key in sorted(DIRECTION_LANDMARKS, key=len, reverse=True):
            if lm_key in s:
                tlat, tlon = DIRECTION_LANDMARKS[lm_key]
                return _bearing_to_cardinal(lat, lon, tlat, tlon), f"原行向:{orig}"

    # 6. 臺中市公路路段常見地標方向對照（無 GPS 之流動式清冊）
    if city == "臺中市" or "臺8線" in address or "臺7甲" in address:
        if any(k in s for k in ("谷關", "德基")):
            return "東向", f"原行向:{orig}"
        if "梨山" in s:
            return ("南下" if "臺7甲" in address or "中興路" in address else "東向"), f"原行向:{orig}"
        if "宜蘭" in s:
            return "北上", f"原行向:{orig}"
        if "士林" in s and "東崎路" in address:
            return "北上", f"原行向:{orig}"
        if "雙崎" in s and "東崎路" in address:
            return "東向", f"原行向:{orig}"
        if "卓蘭" in s:
            return "北上", f"原行向:{orig}"
        if "梧棲" in s:
            return "西向", f"原行向:{orig}"
        if "烏日" in s:
            return "西向", f"原行向:{orig}"
        if "國姓" in s:
            return "南下", f"原行向:{orig}"
        if "新社" in s:
            return "北上", f"原行向:{orig}"
        if "豐原" in s:
            return ("北上" if "明德路" in address else "西向"), f"原行向:{orig}"
        if "石岡" in s:
            return ("南下" if "石城街" in address else "東向"), f"原行向:{orig}"
        if "臺灣大道" in address and any(k in s for k in ("市區", "龍井")):
            return "東向", f"原行向:{orig}"
        if "松竹路" in address and "市區" in s:
            return "西向", f"原行向:{orig}"

    # 7. 其餘無法安全判定之相對文字 -> 回傳空字串避免對向誤報，並保留原文於備註
    return "", (f"原行向:{orig}" if orig else "")


def directions_conflict(d1: str, d2: str) -> bool:
    if not d1 or not d2 or d1 == "雙向" or d2 == "雙向":
        return False
    return (d1, d2) in {("北上", "南下"), ("南下", "北上"), ("東向", "西向"), ("西向", "東向")}


def merge_directions(d1: str, d2: str) -> str:
    if d1 == "雙向" or d2 == "雙向":
        return "雙向"
    if d1 and not d2:
        return d1
    if d2 and not d1:
        return d2
    return d1


def parse_speed_limit(raw_limit: object, context_text: str = "") -> str:
    """安全解析速限或分貝標準，絕不從省道/國道編號誤抓數字。"""
    s = clean_cell(raw_limit)
    if s:
        m_db = re.search(r"(\d{2,3})\s*(?:dB|分貝)", s, re.IGNORECASE)
        m_spd = re.search(r"(\d{2,3})\s*(?:km/h|公里)?", s, re.IGNORECASE)
        if m_db and m_spd and m_db.group(1) != m_spd.group(1):
            v = int(m_spd.group(1))
            if 20 <= v <= 120:
                return f"{v} km/h / {m_db.group(1)} dB"
        if m_db:
            return f"{m_db.group(1)} dB"
        if re.fullmatch(r"\d{2,3}", s):
            v = int(s)
            if 20 <= v <= 120:
                return f"{v} km/h"
        m_ex = re.search(r"(?:速限|限速)?\s*(\d{2,3})\s*(?:km/h|公里)", s, re.IGNORECASE)
        if m_ex:
            v = int(m_ex.group(1))
            if 20 <= v <= 120:
                return f"{v} km/h"
        m_dual = re.search(r"(\d{2,3}\s*/\s*\d{2,3})\s*(?:km/h|公里)?", s, re.IGNORECASE)
        if m_dual:
            return f"{m_dual.group(1).replace(' ', '')} km/h"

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
    noise_flag = detect_noise_flag(text)
    if any(k in text for k in SECTION_KEYWORDS):
        return CAT_SECTION, noise_flag
    if any(k in text for k in MOBILE_KEYWORDS):
        return CAT_MOBILE, noise_flag
    stripped = re.sub(r"(聲音照相|噪音|高噪音)科技執法", "", text)
    has_tech = any(k in stripped for k in TECH_KEYWORDS)
    if noise_flag and not has_tech and "測速" not in stripped:
        return CAT_NOISE, True
    if has_tech:
        return CAT_TECH, noise_flag
    if noise_flag:
        return default_cat, True
    return default_cat, False


def normalize_road_key(address: str) -> str:
    s = address.replace("台", "臺")
    s = re.sub(r"^\d{3,5}", "", s)
    s = re.sub(r"[（(][^）)]*[）)]", "", s)
    s = re.sub(r"[\s,，、。\.：:；;「」『』\-_/]", "", s)
    return s.lower()


# =============================================================================
# 引擎 A（優先權 1）：政府資料開放平臺全量 API（NPA 7320 + MOTC Digiroad + 關鍵字檢索）
# =============================================================================
def run_engine_a() -> Tuple[List[CameraRecord], Dict[str, int]]:
    records: List[CameraRecord] = []
    stats: Dict[str, int] = {"A_NPA_7320": 0, "A_MOTC_Digiroad": 0, "A_DataGov_Search": 0}
    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)

    # A1: NPA Dataset 7320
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
            for idx, row in enumerate(csv.DictReader(io.StringIO(resp.text))):
                if row.get("CityName") == "設置縣市" or row.get("Address") == "設置地址":
                    continue
                raw_city = clean_cell(row.get("CityName") or "")
                raw_dist = clean_cell(row.get("RegionName") or "")
                addr = clean_cell(row.get("Address") or "")
                dept = clean_cell(row.get("DeptNm") or "")
                if not addr:
                    continue
                lat = parse_float(row.get("Latitude"))
                lon = parse_float(row.get("Longitude"))
                if not is_valid_tw_coord(lat, lon):
                    lat, lon = None, None
                raw_dir_val = clean_cell(row.get("direct") or "")
                full_text = f"{raw_city} {raw_dist} {addr} {dept} {raw_dir_val}"
                cat, nflag = classify_category(full_text, default_cat=CAT_FIXED)
                city = normalize_city(raw_city or dept, raw_dist, addr, lat, lon)
                dist = extract_district(addr, raw_dist)
                direction, dir_note = normalize_direction(raw_dir_val, addr, city, dist, lat, lon)
                speed_limit = parse_speed_limit(row.get("limit") or "", addr)
                records.append(
                    CameraRecord(
                        uid=make_uid("npa7320", f"{city}|{addr}|{direction}|{idx}"),
                        category=cat,
                        city=city,
                        district=dist,
                        address=addr,
                        direction=direction,
                        speed_limit=speed_limit,
                        noise_flag=nflag,
                        lat=lat,
                        lon=lon,
                        priority=1,
                        sources=["政府開放資料(NPA-7320)"],
                        raw_note=dir_note,
                        coord_origin="official" if lat is not None else "none",
                    )
                )
                stats["A_NPA_7320"] += 1
    except Exception as exc:
        print(f"[引擎 A1] NPA 7320 抓取失敗：{exc}")

    # A2: 交通部運研所 MOTC Digiroad 科技執法與區間測速開放 API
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
                flist = payload.get("FacilityList")
                if isinstance(flist, dict) and isinstance(flist.get("Facilities"), list):
                    batch = flist["Facilities"]
                else:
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
            for idx, row in enumerate(batch):
                if not isinstance(row, dict):
                    continue
                lat = parse_float(row.get("PositionLat") or row.get("Lat"))
                lon = parse_float(row.get("PositionLon") or row.get("Lon"))
                if not is_valid_tw_coord(lat, lon):
                    lat, lon = None, None
                road = clean_cell(row.get("RoadName") or "")
                loc_desc = clean_cell(row.get("LocationDescription") or row.get("Location") or "")
                addr = loc_desc if (not road or road in loc_desc) else f"{road} {loc_desc}".strip()
                if not addr:
                    continue
                raw_city = clean_cell(row.get("CityName") or row.get("AuthorityName") or "")
                raw_dist = clean_cell(row.get("TownName") or "")
                enf_types = row.get("EnforcementTypes") or []
                enf_str = (
                    "、".join(clean_cell(x) for x in enf_types if x)
                    if isinstance(enf_types, list)
                    else clean_cell(enf_types)
                )
                kind = clean_cell(row.get("FacilityKind") or "")
                full_text = f"{kind} {enf_str} {addr}"
                cat, nflag = classify_category(full_text, default_cat=CAT_TECH)
                city = normalize_city(raw_city, raw_dist, addr, lat, lon)
                dist = extract_district(addr, raw_dist)
                direction, dir_note = normalize_direction(row.get("Direction") or "", addr, city, dist, lat, lon)
                speed_limit = parse_speed_limit(row.get("SpeedLimit") or "", full_text)
                note_comb = "、".join(x for x in (enf_str, dir_note) if x)
                records.append(
                    CameraRecord(
                        uid=make_uid("digiroad", f"{row.get('FacilityID') or row.get('EnforcementID', skip + idx)}|{addr}"),
                        category=cat,
                        city=city,
                        district=dist,
                        address=addr,
                        direction=direction,
                        speed_limit=speed_limit,
                        noise_flag=nflag,
                        lat=lat,
                        lon=lon,
                        priority=1,
                        sources=["交通部Digiroad科技執法"],
                        raw_note=note_comb,
                        coord_origin="official" if lat is not None else "none",
                    )
                )
                stats["A_MOTC_Digiroad"] += 1
            # FacilityList 格式為單次全量回傳，不重複分頁
            if isinstance(payload, dict) and isinstance(payload.get("FacilityList"), dict):
                break
            if len(batch) < 1000:
                break
            skip += 1000
    except Exception as exc:
        print(f"[引擎 A2] MOTC Digiroad 抓取失敗：{exc}")

    # A3: data.gov.tw 關鍵字檢索（科技執法 / 聲音照相 / 區間測速，排除 GISEPA_P_18 / GISEPA_P_19）
    for kw in ("科技執法", "聲音照相", "區間測速"):
        try:
            r = sess.get(
                "https://data.gov.tw/api/v2/rest/datasets",
                params={"qs": kw, "size": 50},
                timeout=8,
                verify=False,
            )
            if r.status_code != 200:
                continue
            for ds in r.json().get("result", {}).get("records", []):
                ds_id = str(ds.get("identifier", ""))
                title = str(ds.get("title", ""))
                if "GISEPA_P_18" in ds_id or "GISEPA_P_19" in ds_id or "監測站" in title:
                    continue
                for res in ds.get("distribution", []):
                    dl_url = res.get("resourceDownloadUrl", "")
                    fmt = str(res.get("resourceFormat", "")).upper()
                    if not dl_url or fmt not in ("CSV", "JSON"):
                        continue
                    try:
                        dr = sess.get(dl_url, timeout=12, verify=False)
                        if dr.status_code != 200:
                            continue
                        rows: List[dict] = []
                        if fmt == "JSON":
                            j = dr.json()
                            rows = j if isinstance(j, list) else j.get("records", [])
                        else:
                            dr.encoding = "utf-8-sig"
                            rows = list(csv.DictReader(io.StringIO(dr.text)))
                        for idx, row in enumerate(rows):
                            if not isinstance(row, dict):
                                continue
                            addr = clean_cell(
                                row.get("設置地點") or row.get("地點") or row.get("Address") or row.get("路段") or ""
                            )
                            if len(addr) < 3:
                                continue
                            lat = parse_float(row.get("緯度") or row.get("Latitude") or row.get("lat"))
                            lon = parse_float(row.get("經度") or row.get("Longitude") or row.get("lon"))
                            if not is_valid_tw_coord(lat, lon):
                                lat, lon = None, None
                            cat, nflag = classify_category(f"{title} {addr}", default_cat=CAT_TECH)
                            city = normalize_city(
                                clean_cell(row.get("縣市") or row.get("CityName") or title),
                                clean_cell(row.get("行政區") or ""),
                                addr,
                                lat,
                                lon,
                            )
                            dgv_dist = extract_district(addr, clean_cell(row.get("行政區") or ""))
                            dgv_dir, dgv_dnote = normalize_direction(clean_cell(row.get("方向") or ""), addr, city, dgv_dist, lat, lon)
                            records.append(
                                CameraRecord(
                                    uid=make_uid("dgv", f"{ds_id}|{city}|{addr}|{idx}"),
                                    category=cat,
                                    city=city,
                                    district=dgv_dist,
                                    address=addr,
                                    direction=dgv_dir,
                                    speed_limit=parse_speed_limit(clean_cell(row.get("速限") or ""), addr),
                                    noise_flag=nflag,
                                    lat=lat,
                                    lon=lon,
                                    priority=1,
                                    sources=[f"data.gov.tw({ds_id or kw})"],
                                    raw_note=dgv_dnote,
                                    coord_origin="official" if lat is not None else "none",
                                )
                            )
                            stats["A_DataGov_Search"] += 1
                    except Exception:
                        continue
        except Exception:
            continue

    return records, stats


# =============================================================================
# 引擎 B（優先權 2）：cctvs.doitwell.tw 全台含離島蜘蛛網 BFS 遍歷
# =============================================================================
def _parse_doitwell_node(node_id: str, node: dict) -> Optional[CameraRecord]:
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

    header = re.sub(r"^\d{3,5}", "", parts[0]).strip()
    raw_limit = ""
    notes: List[str] = []
    addr_parts: List[str] = []

    for p in parts[1:]:
        if re.fullmatch(r"\d{2,3}", p):
            raw_limit = p
        elif p.startswith("備註:") or p.startswith("備註："):
            notes.append(p.split(":", 1)[-1].split("：", 1)[-1].strip())
        elif p in ("違停", "闖紅燈", "科技執法", "聲音照相", "噪音車取締"):
            notes.append(p)
        else:
            addr_parts.append(p)

    addr = " ".join(addr_parts).strip() if addr_parts else header
    full_text = f"{header} {addr} {' '.join(notes)} {text_raw}"

    city = normalize_city(header, "", full_text, lat, lon)
    dist = extract_district(header + " " + addr, "")
    direction, dir_note = normalize_direction("", addr, city, dist, lat, lon)
    if dir_note:
        notes.append(dir_note)
    speed_limit = parse_speed_limit(raw_limit, full_text)
    default_cat = CAT_TECH if "speed-v1-12" in icon_url else CAT_FIXED
    cat, nflag = classify_category(full_text, default_cat=default_cat)

    return CameraRecord(
        uid=f"doitwell_{node_id}",
        category=cat,
        city=city,
        district=dist,
        address=addr,
        direction=direction,
        speed_limit=speed_limit,
        noise_flag=nflag,
        lat=lat,
        lon=lon,
        priority=2,
        sources=["cctvs.doitwell.tw"],
        raw_note="、".join(dict.fromkeys(x for x in notes if x)),
        coord_origin="streetview",
    )


def run_engine_b() -> Tuple[List[CameraRecord], Dict[str, int]]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache: Dict[str, object] = {"nodes": {}, "fetched": [], "sitemap_done": False}
    if DOITWELL_CACHE_FILE.exists():
        try:
            loaded = json.loads(DOITWELL_CACHE_FILE.read_text("utf-8"))
            if isinstance(loaded, dict) and "nodes" in loaded:
                cache = loaded
        except Exception:
            pass

    nodes: Dict[str, dict] = cache.get("nodes", {})  # type: ignore
    fetched: Set[str] = set(cache.get("fetched", []))  # type: ignore

    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)

    seed_ids: List[str] = list(BUILTIN_DOITWELL_SEEDS)
    if not cache.get("sitemap_done"):
        # 解析首頁與 Sitemap 所有 /speedCameras/\d+ 連結，涵蓋全台灣本島、花東與金馬澎
        try:
            r_home = sess.get(DOITWELL_HOME_URL, timeout=12, verify=False)
            if r_home.status_code == 200:
                seed_ids.extend(re.findall(r"/speedCameras/(\d+)", r_home.text))
        except Exception:
            pass
        try:
            r_xml = sess.get(DOITWELL_SITEMAP_URL, timeout=20, verify=False)
            if r_xml.status_code == 200:
                xml_ids = re.findall(r"/speedCameras/(\d+)</loc>", r_xml.text)
                stride = max(1, len(xml_ids) // 50)
                for offset in range(stride):
                    seed_ids.extend(xml_ids[offset::stride])
                print(f"[引擎 B] 解析 doitwell Sitemap 種子共 {len(xml_ids)} 筆")
        except Exception as exc:
            print(f"[引擎 B] 讀取 Sitemap 異常，改以內建種子展開：{exc}")

    queue: deque = deque()
    queued: Set[str] = set()
    if not cache.get("sitemap_done"):
        for sid in seed_ids:
            if sid not in fetched and sid not in nodes and sid not in queued:
                queue.append(sid)
                queued.add(sid)

    lock = threading.Lock()
    fetch_count = 0

    def save_cache(done: bool = False) -> None:
        payload = {
            "updated_at": datetime.now().isoformat(timespec="seconds"),
            "sitemap_done": done,
            "fetched": sorted(fetched),
            "nodes": nodes,
        }
        tmp = DOITWELL_CACHE_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        tmp.replace(DOITWELL_CACHE_FILE)

    def fetch_one(node_id: str) -> Tuple[str, List[dict]]:
        time.sleep(0.25)
        try:
            r = sess.get(DOITWELL_NODE_URL.format(node_id=node_id), timeout=12, verify=False)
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
        print(f"[引擎 B] 啟動全台含離島 BFS 圖譜遍歷（候選 {len(queue)}，已快取 {len(nodes)}）...")
        workers = 6
        with ThreadPoolExecutor(max_workers=workers) as ex:
            while queue:
                batch: List[str] = []
                while queue and len(batch) < workers * 4:
                    nid = queue.popleft()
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
                        for loc in locs:
                            href = str(loc.get("href") or "")
                            m_id = re.search(r"/speedCameras/(\d+)$", href)
                            cid = m_id.group(1) if m_id else nid
                            lat = parse_float(loc.get("lat"))
                            lon = parse_float(loc.get("lng"))
                            if is_valid_tw_coord(lat, lon) and cid not in nodes:
                                nodes[cid] = {
                                    "lat": lat,
                                    "lng": lon,
                                    "label": loc.get("label", ""),
                                    "text": loc.get("text", ""),
                                    "href": href,
                                    "icon": loc.get("icon", ""),
                                }
                                if cid not in fetched and cid not in queued:
                                    queue.append(cid)
                                    queued.add(cid)
                        if fetch_count % 100 == 0:
                            save_cache(done=False)
                            print(
                                f"  [引擎 B] 已請求 {fetch_count} 頁 | 收錄全台節點 {len(nodes)} 筆 | 剩餘 {len(queue)}"
                            )
        save_cache(done=True)
        print(f"[引擎 B] BFS 完成：共請求 {fetch_count} 頁，總收錄 {len(nodes)} 筆節點")
    else:
        print(f"[引擎 B] 使用斷點續傳快取 {DOITWELL_CACHE_FILE.name}：共 {len(nodes)} 筆節點")

    records: List[CameraRecord] = []
    for nid, nd in nodes.items():
        rec = _parse_doitwell_node(nid, nd)
        if rec is not None:
            records.append(rec)
    return records, {"B_Doitwell_BFS": len(records)}


# =============================================================================
# 引擎 C（優先權 3）：OpenStreetMap Overpass API
# =============================================================================
def run_engine_c() -> Tuple[List[CameraRecord], Dict[str, int]]:
    query = """
[out:json][timeout:18];
(
  node["highway"="speed_camera"](21.8,118.1,26.4,122.2);
  way["highway"="speed_camera"](21.8,118.1,26.4,122.2);
  node["enforcement"](21.8,118.1,26.4,122.2);
  way["enforcement"](21.8,118.1,26.4,122.2);
);
out center tags;
""".strip()
    headers = {
        "User-Agent": "TaiwanCompleteEnforcementDB/1.0 (+https://github.com/kousakiyui/tw-speed-cameras-data)",
        "Accept": "application/json",
    }
    elements: List[dict] = []
    for ep in OVERPASS_URLS:
        try:
            r = requests.post(ep, data={"data": query}, headers=headers, timeout=15)
            if r.status_code == 200 and r.text.strip().startswith("{"):
                elements = r.json().get("elements", [])
                print(f"[引擎 C] OSM Overpass ({ep}) 取得 {len(elements)} 筆")
                break
            else:
                print(f"[引擎 C] OSM Overpass ({ep}) 回傳 HTTP {r.status_code}")
        except Exception as exc:
            print(f"[引擎 C] OSM Overpass ({ep}) 異常：{exc}")

    records: List[CameraRecord] = []
    for el in elements:
        tags = el.get("tags") or {}
        lat = parse_float(el.get("lat") or (el.get("center") or {}).get("lat"))
        lon = parse_float(el.get("lon") or (el.get("center") or {}).get("lon"))
        if not is_valid_tw_coord(lat, lon):
            continue
        name = clean_cell(tags.get("name") or tags.get("name:zh") or tags.get("description") or "")
        addr = name or clean_cell(tags.get("ref") or "") or f"OSM 測速點 ({lat:.5f}, {lon:.5f})"
        enf = clean_cell(tags.get("enforcement") or "")
        full_text = f"{addr} {enf} {tags.get('note', '')}"
        default_cat = CAT_SECTION if enf == "average_speed" else (CAT_TECH if enf in ("traffic_signals", "not_stopping") else CAT_FIXED)
        cat, nflag = classify_category(full_text, default_cat=default_cat)
        city = normalize_city("", "", full_text, lat, lon)
        osm_dist = extract_district(addr, "")
        osm_dir, osm_dnote = normalize_direction(clean_cell(tags.get("direction") or ""), addr, city, osm_dist, lat, lon)
        records.append(
            CameraRecord(
                uid=f"osm_{el.get('type', 'n')}_{el.get('id')}",
                category=cat,
                city=city,
                district=osm_dist,
                address=addr,
                direction=osm_dir,
                speed_limit=parse_speed_limit(clean_cell(tags.get("maxspeed") or ""), full_text),
                noise_flag=nflag,
                lat=lat,
                lon=lon,
                priority=3,
                sources=["OpenStreetMap(Overpass)"],
                raw_note=osm_dnote,
                coord_origin="osm",
            )
        )
    return records, {"C_OSM_Overpass": len(records)}


# =============================================================================
# 引擎 D（優先權 2）：跨縣市公文公告欄「移動式測速」PDF 自動下載與表格解析
# =============================================================================
def _download_pdf_dedup(
    sess: requests.Session,
    pdf_url: str,
    prefix: str,
    seen_hashes: Set[str],
    seen_doc_nos: Set[str],
) -> Optional[Tuple[Path, str, str]]:
    """下載 PDF 並以 SHA-256 + 公文文號雙重去重，回傳 (檔案路徑, 辨識縣市, 發文字號)。"""
    PDF_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    try:
        time.sleep(0.5)
        r = sess.get(pdf_url, timeout=25, verify=False)
        if r.status_code != 200 or not r.content.startswith(b"%PDF"):
            return None
        sha = hashlib.sha256(r.content).hexdigest()
        if sha in seen_hashes:
            return None
        pdf_path = PDF_CACHE_DIR / f"{prefix}_{sha[:12]}.pdf"
        pdf_path.write_bytes(r.content)

        # 讀取前兩頁文字辨識實際發文機關與發文字號
        head_text = ""
        try:
            with pdfplumber.open(str(pdf_path)) as pdf:
                for p in pdf.pages[:2]:
                    head_text += "\n" + (p.extract_text() or "")
        except Exception:
            pass

        doc_no = ""
        m_doc = re.search(r"[\u4e00-\u9fff]{2,10}字第\s*\d{8,12}\s*號", head_text)
        if m_doc:
            doc_no = re.sub(r"\s+", "", m_doc.group(0))
            if doc_no in seen_doc_nos:
                return None
            seen_doc_nos.add(doc_no)

        seen_hashes.add(sha)
        detected_city = normalize_city(head_text[:400], "", head_text[:400])
        return pdf_path, detected_city, doc_no
    except Exception:
        return None


def _extract_tables_from_pdf(
    pdf_path: Path,
    default_city: str,
    default_cat: str,
    source_label: str,
    force_noise: bool = False,
) -> List[CameraRecord]:
    out: List[CameraRecord] = []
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
                        # 表頭偵測（支援跨頁延續）
                        if any(k in joined for k in ("地點", "路段", "設置位置", "執法路段", "測照位置", "地址")) and len(cells) >= 2:
                            new_map: Dict[str, int] = {}
                            for i, c in enumerate(cells):
                                if any(k in c for k in ("行政區", "分局", "轄區", "鄉鎮", "區別")):
                                    new_map["district"] = i
                                elif any(k in c for k in ("地點", "路段", "位置", "地址", "設置處")):
                                    new_map["address"] = i
                                elif any(k in c for k in ("方向", "行向")):
                                    new_map["direction"] = i
                                elif any(k in c for k in ("速限", "限速", "標準", "分貝")):
                                    new_map["limit"] = i
                                elif any(k in c for k in ("備註", "項目", "說明")):
                                    new_map["note"] = i
                            if "address" in new_map:
                                header_map = new_map
                            continue

                        if "address" not in header_map:
                            continue
                        idx_a = header_map["address"]
                        if idx_a >= len(cells):
                            continue
                        addr = cells[idx_a]
                        if len(addr) < 3 or any(k in addr for k in ("設置地點", "執法路段", "合計", "總計", "編號")):
                            continue
                        raw_dist = cells[header_map["district"]] if "district" in header_map and header_map["district"] < len(cells) else ""
                        raw_dir = cells[header_map["direction"]] if "direction" in header_map and header_map["direction"] < len(cells) else ""
                        raw_lim = cells[header_map["limit"]] if "limit" in header_map and header_map["limit"] < len(cells) else ""
                        raw_note = cells[header_map["note"]] if "note" in header_map and header_map["note"] < len(cells) else ""

                        city = normalize_city(default_city, raw_dist, addr)
                        dist = extract_district(addr, raw_dist)
                        direction, dir_note = normalize_direction(raw_dir, addr, city, dist)
                        raw_note = "、".join(x for x in (raw_note, dir_note) if x)
                        speed_limit = parse_speed_limit(raw_lim, f"{addr} {raw_note}")
                        if force_noise and not speed_limit:
                            speed_limit = "86/90 dB"
                        cat = CAT_NOISE if force_noise else default_cat
                        nflag = force_noise or detect_noise_flag(f"{addr} {raw_note}")

                        out.append(
                            CameraRecord(
                                uid=make_uid("pdf", f"{city}|{cat}|{addr}|{direction}"),
                                category=cat,
                                city=city,
                                district=dist,
                                address=addr,
                                direction=direction,
                                speed_limit=speed_limit,
                                noise_flag=nflag,
                                lat=None,
                                lon=None,
                                priority=2,
                                sources=[source_label],
                                raw_note=raw_note,
                                coord_origin="none",
                            )
                        )
    except Exception:
        pass
    return out


def run_engine_d() -> Tuple[List[CameraRecord], Dict[str, int]]:
    records: List[CameraRecord] = []
    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)

    detail_urls: List[Tuple[str, str]] = []  # (city_hint, detail_url)
    seen_details: Set[str] = set()

    # 1. 新北市交通警察大隊（前 5 頁）
    for page in range(1, 6):
        url = NTPC_NEWS_BASE if page == 1 else f"https://www.traffic.police.ntpc.gov.tw/lp-1431-26-xCat-00-{page}-20.html"
        try:
            time.sleep(0.5)
            r = sess.get(url, timeout=15, verify=False)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")
            for a in soup.find_all("a", href=True):
                title = clean_cell(a.get_text())
                if not title or not MOBILE_TITLE_REGEX.search(title):
                    continue
                if "固定式" in title and not any(k in title for k in ("移動式", "非固定式", "流動式")):
                    continue
                full_u = urljoin(url, a["href"])
                if full_u not in seen_details:
                    seen_details.add(full_u)
                    detail_urls.append(("新北市", full_u))
        except Exception:
            continue

    # 2. 臺北市交通警察大隊（前 5 頁）
    for page in range(1, 6):
        url = TPE_NEWS_BASE if page == 1 else f"{TPE_NEWS_BASE}&page={page}&PageSize=20"
        try:
            time.sleep(0.5)
            r = sess.get(url, timeout=15, verify=False)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")
            for a in soup.find_all("a", href=True):
                title = clean_cell(a.get_text())
                if not title or not MOBILE_TITLE_REGEX.search(title):
                    continue
                if "固定式" in title and not any(k in title for k in ("移動式", "非固定式", "流動式")):
                    continue
                full_u = urljoin(url, a["href"])
                if full_u not in seen_details:
                    seen_details.add(full_u)
                    detail_urls.append(("臺北市", full_u))
        except Exception:
            continue

    print(f"[引擎 D] 公告欄共篩選出 {len(detail_urls)} 篇移動式測速公文，開始下載與解析 PDF...")
    seen_hashes: Set[str] = set()
    seen_doc_nos: Set[str] = set()
    pdf_downloaded = 0

    for city_hint, durl in detail_urls[:25]:
        try:
            time.sleep(0.5)
            r = sess.get(durl, timeout=15, verify=False)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")
            for a in soup.find_all("a", href=True):
                href = a["href"]
                txt = clean_cell(a.get_text())
                if ".pdf" not in href.lower() and "pdf" not in txt.lower():
                    continue
                pdf_url = urljoin(durl, href)
                dl = _download_pdf_dedup(sess, pdf_url, "mobile", seen_hashes, seen_doc_nos)
                if dl:
                    pdf_path, detected_city, _ = dl
                    pdf_downloaded += 1
                    parsed = _extract_tables_from_pdf(
                        pdf_path,
                        default_city=detected_city or city_hint,
                        default_cat=CAT_MOBILE,
                        source_label=f"公文PDF({detected_city or city_hint})",
                    )
                    records.extend(parsed)
        except Exception:
            continue

    # 內建官方 .gov.tw 移動式測速一覽表 PDF 直連種子（確保公告欄翻頁改版時仍能穩定下載最新官方 PDF）
    direct_mobile_pdfs: List[Tuple[str, str]] = [
        (
            "臺北市",
            "https://www-ws.gov.taipei/Download.ashx?u=LzAwMS9VcGxvYWQvNDY3L3JlbGZpbGUvMTg5ODUvMTE4MjA1L2M3YWE4OTRjLTJhYWUtNGViMi05YmEwLTUwOTYyZDliYmRiNC5wZGY%3d&n=6Ie65YyX5biC5pS%2f5bqc6K2m5a%2bf5bGA56e75YuV5byP5ris6YCf54Wn55u45Z%2b35rOV5Zyw6bue5LiA6Ka96KGoLTExNTExMTAucGRm&icon=..pdf",
        ),
        (
            "臺中市",
            "https://www.traffic.police.ntpc.gov.tw/dl-43933-aa443064-b348-494f-99d6-dfd785e25aa9.html",
        ),
        (
            "新竹市",
            "https://www.traffic.police.ntpc.gov.tw/dl-43681-44b29046-d105-4632-b6d4-b59b9968d36f.html",
        ),
        (
            "基隆市",
            "https://www.traffic.police.ntpc.gov.tw/dl-43266-6d86cdf7-e597-4c14-9315-761118873579.html",
        ),
        (
            "高雄市",
            "https://www.traffic.police.ntpc.gov.tw/dl-41576-adcf56c0-6e31-435b-bb7c-97451c58a4ce.html",
        ),
    ]

    for city_hint, pdf_url in direct_mobile_pdfs:
        dl = _download_pdf_dedup(sess, pdf_url, "mobile", seen_hashes, seen_doc_nos)
        if dl:
            pdf_path, detected_city, _ = dl
            pdf_downloaded += 1
            parsed = _extract_tables_from_pdf(
                pdf_path,
                default_city=detected_city or city_hint,
                default_cat=CAT_MOBILE,
                source_label=f"公文PDF({detected_city or city_hint})",
            )
            records.extend(parsed)

    return records, {"D_Mobile_PDF_Files": pdf_downloaded, "D_Mobile_Records": len(records)}


# =============================================================================
# 引擎 E（優先權 2）：六都環保局「固定式／類固定式聲音照相」專區補齊
# =============================================================================
def run_engine_e() -> Tuple[List[CameraRecord], Dict[str, int]]:
    records: List[CameraRecord] = []
    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)
    seen_hashes: Set[str] = set()
    seen_docs: Set[str] = set()
    epb_count = 0

    for city_name, src_label, target_url in EPB_NOISE_TARGETS:
        try:
            time.sleep(0.4)
            if target_url.lower().endswith(".pdf"):
                dl = _download_pdf_dedup(sess, target_url, f"noise_{city_name}", seen_hashes, seen_docs)
                if dl:
                    pdf_path, _, _ = dl
                    parsed = _extract_tables_from_pdf(
                        pdf_path,
                        default_city=city_name,
                        default_cat=CAT_NOISE,
                        source_label=src_label,
                        force_noise=True,
                    )
                    records.extend(parsed)
                    epb_count += len(parsed)
                continue

            r = sess.get(target_url, timeout=12, verify=False)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")

            # 1. 解析網頁 HTML 表格中的聲音照相點位
            for tbl in soup.find_all("table"):
                rows = tbl.find_all("tr")
                if len(rows) < 2:
                    continue
                headers = [clean_cell(th.get_text()) for th in rows[0].find_all(["th", "td"])]
                if not any(k in "".join(headers) for k in ("地點", "路段", "位置", "地址")):
                    continue
                addr_idx = next((i for i, h in enumerate(headers) if any(k in h for k in ("地點", "路段", "位置", "地址"))), -1)
                dist_idx = next((i for i, h in enumerate(headers) if any(k in h for k in ("行政區", "區域", "鄉鎮"))), -1)
                if addr_idx < 0:
                    continue
                for tr in rows[1:]:
                    cols = [clean_cell(td.get_text()) for td in tr.find_all(["td", "th"])]
                    if addr_idx >= len(cols):
                        continue
                    addr = cols[addr_idx]
                    if len(addr) < 3 or any(k in addr for k in ("地點", "合計", "總計")):
                        continue
                    raw_dist = cols[dist_idx] if 0 <= dist_idx < len(cols) else ""
                    epb_dist = extract_district(addr, raw_dist)
                    epb_dir, epb_dnote = normalize_direction("", addr, city_name, epb_dist)
                    records.append(
                        CameraRecord(
                            uid=make_uid("epb", f"{city_name}|{addr}"),
                            category=CAT_NOISE,
                            city=city_name,
                            district=epb_dist,
                            address=addr,
                            direction=epb_dir,
                            speed_limit=parse_speed_limit("", addr) or "86/90 dB",
                            noise_flag=True,
                            lat=None,
                            lon=None,
                            priority=2,
                            sources=[src_label],
                            raw_note=epb_dnote,
                            coord_origin="none",
                        )
                    )
                    epb_count += 1

            # 2. 搜尋頁面內的聲音照相 PDF 附件（最多抓 2 份避免過久）
            pdf_found = 0
            for a in soup.find_all("a", href=True):
                href = a["href"]
                txt = clean_cell(a.get_text())
                if ".pdf" in href.lower() and any(k in (txt + href) for k in ("聲音", "噪音", "照相", "靜桃")):
                    dl = _download_pdf_dedup(sess, urljoin(target_url, href), f"noise_{city_name}", seen_hashes, seen_docs)
                    if dl:
                        pdf_path, _, _ = dl
                        parsed = _extract_tables_from_pdf(
                            pdf_path,
                            default_city=city_name,
                            default_cat=CAT_NOISE,
                            source_label=src_label,
                            force_noise=True,
                        )
                        records.extend(parsed)
                        epb_count += len(parsed)
                        pdf_found += 1
                        if pdf_found >= 2:
                            break
        except Exception:
            continue

    return records, {"E_EPB_Noise_Records": epb_count}


# =============================================================================
# 第二階段：Geopy 門牌／路口地理編碼（每秒節流 1 次，快取 ./cache/geocode_cache.json）
# =============================================================================
def geocode_missing_records(records: List[CameraRecord], max_live_queries: int = 50) -> int:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    geo_cache: Dict[str, Optional[List[float]]] = {}
    if GEOCODE_CACHE_FILE.exists():
        try:
            geo_cache = json.loads(GEOCODE_CACHE_FILE.read_text("utf-8"))
        except Exception:
            geo_cache = {}

    arcgis = ArcGIS(timeout=10)
    nominatim = Nominatim(user_agent="tw_complete_enforcement_db_v1", timeout=10)
    rate_arcgis = RateLimiter(arcgis.geocode, min_delay_seconds=1.0, swallow_exceptions=True)
    rate_nom = RateLimiter(nominatim.geocode, min_delay_seconds=1.0, swallow_exceptions=True)

    filled = 0
    live_queries = 0
    dirty = False

    # 優先順序：固定式聲音照相 -> 路口科技執法 -> 固定式測速 -> 區間測速 -> 流動式測速
    geo_priority = {CAT_NOISE: 0, CAT_TECH: 1, CAT_FIXED: 2, CAT_SECTION: 3, CAT_MOBILE: 4}
    ordered = sorted(
        [r for r in records if r.lat is None or r.lon is None],
        key=lambda r: (geo_priority.get(r.category, 9), r.priority),
    )

    for rec in ordered:
        q = f"台灣{rec.city}{rec.district}{rec.address}".replace("台灣國道", "台灣")
        q = re.sub(r"[（(][^）)]*[）)]", "", q).strip()
        if len(q) < 5:
            continue

        if q in geo_cache:
            cached = geo_cache[q]
            if cached and is_valid_tw_coord(cached[0], cached[1]):
                rec.lat, rec.lon = cached[0], cached[1]
                rec.coord_origin = "geocoded"
                filled += 1
            continue

        if live_queries >= max_live_queries:
            continue

        live_queries += 1
        loc = rate_arcgis(q)
        if not loc:
            loc = rate_nom(q)
        if loc and is_valid_tw_coord(loc.latitude, loc.longitude):
            rec.lat = round(float(loc.latitude), 6)
            rec.lon = round(float(loc.longitude), 6)
            rec.coord_origin = "geocoded"
            geo_cache[q] = [rec.lat, rec.lon]
            filled += 1
        else:
            geo_cache[q] = None
        dirty = True

    if dirty or not GEOCODE_CACHE_FILE.exists():
        GEOCODE_CACHE_FILE.write_text(
            json.dumps(geo_cache, ensure_ascii=False, indent=2), encoding="utf-8"
        )
    return filled


# =============================================================================
# 第二階段：50 公尺 Haversine 球面距離空間聚類去重與複合設備整併
# =============================================================================
def _coord_rank(rec: CameraRecord) -> int:
    return {"streetview": 4, "official": 3, "osm": 2, "geocoded": 1, "none": 0}.get(
        rec.coord_origin, 0
    )


def _should_merge_spatial(a: CameraRecord, b: CameraRecord) -> bool:
    if a.lat is None or a.lon is None or b.lat is None or b.lon is None:
        return False
    if directions_conflict(a.direction, b.direction):
        return False
    if haversine_m(a.lat, a.lon, b.lat, b.lon) >= 50.0:
        return False

    if a.category == b.category:
        return True
    pair = {a.category, b.category}
    if pair == {CAT_FIXED, CAT_TECH}:
        return True
    if CAT_NOISE in pair and (CAT_FIXED in pair or CAT_TECH in pair):
        return True
    return False


def _merge_records(base: CameraRecord, other: CameraRecord) -> CameraRecord:
    if _coord_rank(other) > _coord_rank(base):
        lat, lon, coord_origin = other.lat, other.lon, other.coord_origin
    else:
        lat, lon, coord_origin = base.lat, base.lon, base.coord_origin

    primary, secondary = (base, other) if base.priority <= other.priority else (other, base)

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

    speed_limit = primary.speed_limit or secondary.speed_limit
    direction = merge_directions(primary.direction, secondary.direction)
    address = (
        secondary.address
        if secondary.address and (primary.address.startswith("OSM 測速點") or len(primary.address) < 4)
        else primary.address
    )
    district = primary.district or secondary.district
    city = primary.city if primary.priority == 1 else (primary.city or secondary.city)

    notes: List[str] = []
    for n in (primary.raw_note, secondary.raw_note):
        if n:
            for item in re.split(r"[、,，;；]", n):
                item = item.strip()
                if item and item not in notes:
                    notes.append(item)
    raw_note = "、".join(notes)
    if noise_flag and category != CAT_NOISE and "[附掛聲音偵測]" not in raw_note:
        raw_note = f"[附掛聲音偵測] {raw_note}".strip()

    return CameraRecord(
        uid=primary.uid,
        category=category,
        city=city,
        district=district,
        address=address,
        direction=direction,
        speed_limit=speed_limit,
        noise_flag=noise_flag,
        lat=lat,
        lon=lon,
        priority=min(base.priority, other.priority),
        sources=list(dict.fromkeys(base.sources + other.sources)),
        raw_note=raw_note,
        coord_origin=coord_origin,
    )


def deduplicate_and_merge(records: List[CameraRecord]) -> Tuple[List[CameraRecord], int]:
    # 預先為原本就同時有 noise_flag=True 的非純聲音照相點位補上 [附掛聲音偵測]
    for r in records:
        if r.noise_flag and r.category != CAT_NOISE and "[附掛聲音偵測]" not in r.raw_note:
            r.raw_note = f"[附掛聲音偵測] {r.raw_note}".strip()

    with_gps = [r for r in records if r.lat is not None and r.lon is not None]
    without_gps = [r for r in records if r.lat is None or r.lon is None]

    with_gps.sort(key=lambda c: (c.priority, CATEGORY_RANK.get(c.category, 9), c.uid))

    grid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    clusters: List[CameraRecord] = []
    merged_count = 0
    cell_size = 0.0005  # ~55m

    for rec in with_gps:
        gx = int(math.floor(rec.lat / cell_size))
        gy = int(math.floor(rec.lon / cell_size))
        best_idx: Optional[int] = None
        best_d = 50.0
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for idx in grid.get((gx + dx, gy + dy), ()):
                    cand = clusters[idx]
                    if _should_merge_spatial(cand, rec):
                        d = haversine_m(cand.lat, cand.lon, rec.lat, rec.lon)
                        if d < best_d:
                            best_d = d
                            best_idx = idx
        if best_idx is not None:
            clusters[best_idx] = _merge_records(clusters[best_idx], rec)
            merged_count += 1
        else:
            idx = len(clusters)
            clusters.append(rec)
            grid[(gx, gy)].append(idx)

    # 無座標純文字點位依「縣市＋正規化路名＋方向＋類別」去重
    text_map: Dict[Tuple[str, str, str, str], CameraRecord] = {}
    for rec in without_gps:
        rkey = normalize_road_key(rec.address)
        if not rkey:
            continue
        tkey = (rec.city, rec.category, rkey, rec.direction)
        if tkey in text_map:
            text_map[tkey] = _merge_records(text_map[tkey], rec)
            merged_count += 1
        else:
            text_map[tkey] = rec

    final_list = clusters + list(text_map.values())
    final_list.sort(
        key=lambda c: (
            CITY_RANK.get(c.city, 99),
            CATEGORY_RANK.get(c.category, 9),
            c.district,
            c.address,
        )
    )
    return final_list, merged_count


# =============================================================================
# 第三階段：輸出 JSON 與 Markdown 總表
# =============================================================================
def export_outputs(
    cameras: List[CameraRecord],
    raw_total: int,
    merged_count: int,
    engine_stats: Dict[str, int],
    geocoded_count: int,
) -> None:
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    net_total = len(cameras)
    gps_count = sum(1 for c in cameras if c.lat is not None and c.lon is not None)
    composite_noise = sum(1 for c in cameras if c.noise_flag and c.category != CAT_NOISE)
    dedup_rate = (merged_count / raw_total * 100.0) if raw_total else 0.0

    cat_counts = Counter(c.category for c in cameras)
    by_city: Dict[str, List[CameraRecord]] = defaultdict(list)
    for c in cameras:
        by_city[c.city].append(c)

    # 1. 輸出 taiwan_master_enforcement.json
    json_payload = {
        "metadata": {
            "generated_at": now_str,
            "raw_total": raw_total,
            "merged_duplicates": merged_count,
            "dedup_rate_percent": round(dedup_rate, 2),
            "net_total": net_total,
            "with_gps_count": gps_count,
            "geocoded_filled_count": geocoded_count,
            "composite_noise_attached_count": composite_noise,
            "spatial_dedup_threshold_meters": 50,
            "engine_stats": engine_stats,
            "category_counts": {cat: cat_counts.get(cat, 0) for cat in CATEGORY_ORDER},
            "city_counts": {city: len(by_city.get(city, [])) for city in CITY_ORDER},
        },
        "records": [
            {
                **{k: v for k, v in asdict(c).items() if k != "coord_origin"},
                "lat": round(c.lat, 5) if c.lat is not None else None,
                "lon": round(c.lon, 5) if c.lon is not None else None,
            }
            for c in cameras
        ],
    }
    OUTPUT_JSON.write_text(
        json.dumps(json_payload, ensure_ascii=False, indent=2), encoding="utf-8"
    )

    # 2. 輸出 taiwan_master_enforcement.md
    lines: List[str] = []
    lines.append("# 全台交通與噪音科技執法統一資料庫總表")
    lines.append("")
    lines.append(
        f"> 產生時間：{now_str} ｜ 空間去重閾值：50 公尺（Haversine 球面距離，相反方向隔離）"
    )
    lines.append("")
    lines.append("## 全台資料庫統計儀表板")
    lines.append("")
    lines.append("| 指標項目 | 數值 |")
    lines.append("| :--- | ---: |")
    lines.append(f"| 原始採集總筆數（五大引擎合計） | {raw_total:,} |")
    lines.append(f"| 去重合併掉的重複筆數 | {merged_count:,}（重複率 {dedup_rate:.1f}%） |")
    lines.append(f"| **總淨點位數** | **{net_total:,}** |")
    lines.append(f"| 具備精確 WGS84 座標點位 | {gps_count:,}（{gps_count / max(1, net_total) * 100:.1f}%） |")
    lines.append(f"| Geopy 自動門牌地理編碼補全 | {geocoded_count:,} |")
    lines.append(f"| 複合設備整併 `[附掛聲音偵測]` 筆數 | {composite_noise:,} |")
    lines.append("")

    lines.append("### 五大採集引擎明細")
    lines.append("")
    lines.append("| 採集引擎項目 | 筆數 |")
    lines.append("| :--- | ---: |")
    for k, v in engine_stats.items():
        lines.append(f"| {clean_cell(k)} | {v:,} |")
    lines.append("")

    lines.append("### 五大執法類別統計")
    lines.append("")
    lines.append("| 執法類別 | 淨點位數 | 佔比 |")
    lines.append("| :--- | ---: | ---: |")
    for cat in CATEGORY_ORDER:
        cnt = cat_counts.get(cat, 0)
        lines.append(f"| {cat} | {cnt:,} | {cnt / max(1, net_total) * 100:.1f}% |")
    lines.append("")

    lines.append("### 全台 22 縣市＋國道各縣市點位數量對照表")
    lines.append("")
    lines.append(
        "| 縣市／國道 | 總計 | 固定式測速 | 區間測速 | 路口科技執法 | 固定式聲音照相 | 流動式測速 |"
    )
    lines.append("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for city in CITY_ORDER:
        items = by_city.get(city, [])
        sub = Counter(x.category for x in items)
        lines.append(
            f"| {city} | {len(items):,} | {sub[CAT_FIXED]:,} | {sub[CAT_SECTION]:,} "
            f"| {sub[CAT_TECH]:,} | {sub[CAT_NOISE]:,} | {sub[CAT_MOBILE]:,} |"
        )
    lines.append("")
    lines.append("---")
    lines.append("")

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
        for c in items:
            dist_s = clean_cell(c.district) or "-"
            cat_s = clean_cell(c.category)
            addr_s = clean_cell(c.address)
            dir_s = clean_cell(c.direction) or "-"
            lim_s = clean_cell(c.speed_limit) or "-"
            note_s = clean_cell(c.raw_note) or "-"
            if c.lat is not None and c.lon is not None:
                lat_s = f"{c.lat:.5f}"
                lon_s = f"{c.lon:.5f}"
                gmap_s = f"[地圖](https://www.google.com/maps/search/?api=1&query={lat_s},{lon_s})"
            else:
                lat_s = "-"
                lon_s = "-"
                gmap_s = "-"
            src_s = clean_cell("、".join(c.sources))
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
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    PDF_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    print("=== 全台交通與噪音科技執法統一資料庫建構專案啟動 ===")

    all_records: List[CameraRecord] = []
    engine_stats: Dict[str, int] = {}

    recs_a, st_a = run_engine_a()
    all_records.extend(recs_a)
    engine_stats.update(st_a)
    print(f"[完成] 引擎 A（官方開放資料）：{len(recs_a)} 筆 {st_a}")

    recs_b, st_b = run_engine_b()
    all_records.extend(recs_b)
    engine_stats.update(st_b)
    print(f"[完成] 引擎 B（cctvs.doitwell.tw）：{len(recs_b)} 筆")

    recs_c, st_c = run_engine_c()
    all_records.extend(recs_c)
    engine_stats.update(st_c)
    print(f"[完成] 引擎 C（OSM Overpass）：{len(recs_c)} 筆")

    recs_d, st_d = run_engine_d()
    all_records.extend(recs_d)
    engine_stats.update(st_d)
    print(f"[完成] 引擎 D（跨縣市公文移動式 PDF）：{len(recs_d)} 筆 {st_d}")

    recs_e, st_e = run_engine_e()
    all_records.extend(recs_e)
    engine_stats.update(st_e)
    print(f"[完成] 引擎 E（六都環保局聲音照相）：{len(recs_e)} 筆 {st_e}")

    raw_total = len(all_records)
    print(f"\n[第二階段] 地理編碼補全與 50m Haversine 空間聚類去重（原始合計：{raw_total}）...")
    geocoded_count = geocode_missing_records(all_records, max_live_queries=50)
    print(f"  -> Geopy 補全座標：{geocoded_count} 筆")

    clean_cameras, merged_count = deduplicate_and_merge(all_records)
    print(f"  -> 去重合併：{merged_count} 筆 | 淨點位數：{len(clean_cameras)} 筆")

    print("\n[第三階段] 輸出 JSON 與 Markdown 總表...")
    export_outputs(
        clean_cameras,
        raw_total=raw_total,
        merged_count=merged_count,
        engine_stats=engine_stats,
        geocoded_count=geocoded_count,
    )
    print(
        f"=== 全部完成！耗時 {time.time() - t0:.1f} 秒 ===\n"
        f"  JSON: {OUTPUT_JSON}\n"
        f"  MD  : {OUTPUT_MD}"
    )


if __name__ == "__main__":
    main()
