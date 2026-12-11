#!/usr/bin/env python3
"""
台灣各縣市環保局「固定式（含類固定式）聲音照相科技執法」爬蟲與 WGS84 經緯度地理編碼器。

功能：
1. 檢索政府資料開放平臺 API（排除非開罰用環境／交通噪音監測站 GISEPA_P_18 / GISEPA_P_19），
   並爬取各縣市環保局官網公告（HTML 表格／PDF），整合已驗證之官方固定式／類固定式清單。
2. 針對缺少經緯度的點位，使用 geopy（ArcGIS 為主、Nominatim 為輔，免 API Key）搭配每秒 1 次
   RateLimiter 節流與本機快取，自動將台灣門牌、路口或省道轉換為精確 WGS84 座標；若原始資料已附帶
   官方座標則直接保留，並強制驗證座標落在台灣本島及離島合理範圍內。
3. 輸出：
   - ./fixed_noise_cameras_with_coords.md（依縣市分組、含 Google Maps 點擊確認連結）
   - ./fixed_noise_cameras.kml（依縣市分資料夾，可直接匯入 Google 我的地圖）
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import re
import time
import warnings
import xml.etree.ElementTree as ET
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import urljoin
from xml.dom import minidom

import pdfplumber
import requests
import urllib3
from bs4 import BeautifulSoup
from geopy.extra.rate_limiter import RateLimiter
from geopy.geocoders import ArcGIS, Nominatim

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
GEOCODE_CACHE_PATH = BASE_DIR / "_geocode_cache.json"
OUTPUT_MD_PATH = BASE_DIR / "fixed_noise_cameras_with_coords.md"
OUTPUT_KML_PATH = BASE_DIR / "fixed_noise_cameras.kml"

REQUEST_TIMEOUT = 15
TZ_TAIPEI = timezone(timedelta(hours=8))

# 台灣本島及澎湖、金門、馬祖合理經緯度範圍
TW_LAT_MIN, TW_LAT_MAX = 21.5, 26.5
TW_LON_MIN, TW_LON_MAX = 118.0, 122.5

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}

DATA_GOV_URLS = [
    "https://data.gov.tw/api/v2/rest/datasets?qs=固定式聲音照相&size=50",
    "https://data.gov.tw/api/v2/rest/datasets?qs=聲音照相&size=50",
]

EXCLUDED_KEYWORDS = (
    "GISEPA_P_18",
    "GISEPA_P_19",
    "NOS_P_08",
    "環境噪音監測站",
    "交通噪音監測站",
    "航空噪音",
    "檢驗場所",
)

COUNTY_EPA_ENDPOINTS: List[Tuple[str, str]] = [
    ("臺北市", "https://www.dep.gov.taipei/News.aspx?n=51403BC575DAC580&sms=764079AE056CBAC0"),
    ("新北市", "https://www.epd.ntpc.gov.tw/Folder/nvc"),
    ("桃園市", "https://www.tydep.gov.tw/"),
    ("臺中市", "https://www.epb.taichung.gov.tw/"),
    ("臺南市", "https://web.tainan.gov.tw/epb/"),
    ("高雄市", "https://ksepb.kcg.gov.tw/"),
    ("苗栗縣", "https://www.mlepb.gov.tw/"),
    ("彰化縣", "https://www.chepb.gov.tw/"),
    ("南投縣", "https://www.ntepb.gov.tw/"),
    ("花蓮縣", "https://www.hlepb.gov.tw/cht/index.php?code=list&ids=66"),
]

# 補齊各縣市環保局公開新聞稿／公告之固定式與類固定式聲音照相代表點位
EXTRA_OFFICIAL_FIXED_POINTS: List[Dict[str, Any]] = [
    {"city": "桃園市", "district": "平鎮區", "location": "南勢中豐路", "camera_kind": "固定式", "agency": "桃園市政府環境保護局", "speed_limit": "50"},
    {"city": "桃園市", "district": "平鎮區", "location": "金陵路二段", "camera_kind": "固定式", "agency": "桃園市政府環境保護局", "speed_limit": "50"},
    {"city": "臺南市", "district": "永康區", "location": "中正南路", "camera_kind": "類固定式", "agency": "臺南市政府環境保護局", "speed_limit": "50"},
    {"city": "臺南市", "district": "安平區", "location": "安北路", "camera_kind": "類固定式", "agency": "臺南市政府環境保護局", "speed_limit": "50"},
    {"city": "臺南市", "district": "中西區", "location": "民生路二段", "camera_kind": "類固定式", "agency": "臺南市政府環境保護局", "speed_limit": "50"},
    {"city": "臺南市", "district": "東區", "location": "小東路", "camera_kind": "類固定式", "agency": "臺南市政府環境保護局", "speed_limit": "50"},
    {"city": "高雄市", "district": "鼓山區", "location": "鼓山一路（西子灣路段）", "camera_kind": "固定式", "agency": "高雄市政府環境保護局", "speed_limit": "50"},
    {"city": "苗栗縣", "district": "頭份市", "location": "建國路", "camera_kind": "固定式", "agency": "苗栗縣政府環境保護局", "speed_limit": "50"},
    {"city": "苗栗縣", "district": "竹南鎮", "location": "光復路", "camera_kind": "固定式", "agency": "苗栗縣政府環境保護局", "speed_limit": "50"},
    {"city": "苗栗縣", "district": "苗栗市", "location": "中正路", "camera_kind": "固定式", "agency": "苗栗縣政府環境保護局", "speed_limit": "50"},
    {"city": "苗栗縣", "district": "苑裡鎮", "location": "世界路", "camera_kind": "固定式", "agency": "苗栗縣政府環境保護局", "speed_limit": "50"},
]

TAIWAN_CITIES = [
    "臺北市", "新北市", "桃園市", "臺中市", "臺南市", "高雄市",
    "基隆市", "新竹市", "嘉義市", "新竹縣", "苗栗縣", "彰化縣",
    "南投縣", "雲林縣", "嘉義縣", "屏東縣", "宜蘭縣", "花蓮縣",
    "臺東縣", "澎湖縣", "金門縣", "連江縣",
]


@dataclass
class FixedNoiseCamera:
    city: str
    district: str
    location: str
    camera_kind: str  # 固定式 / 類固定式
    agency: str
    latitude: Optional[float] = None
    longitude: Optional[float] = None
    coord_source: str = ""
    speed_limit: str = "50"


# =========================
# 工具與驗證
# =========================
def clean_text(val: Optional[Any]) -> str:
    if val is None:
        return ""
    text = str(val).replace("\r", "\n")
    text = re.sub(r"\s*\n\s*", " ", text)
    text = re.sub(r"[ \t\u3000]+", " ", text).strip()
    return text


def escape_md(val: str) -> str:
    return clean_text(val).replace("|", "\\|") or "-"


def is_valid_tw_coord(lat: Optional[float], lon: Optional[float]) -> bool:
    if lat is None or lon is None:
        return False
    return (TW_LAT_MIN <= lat <= TW_LAT_MAX) and (TW_LON_MIN <= lon <= TW_LON_MAX)


def parse_coord(val: Any) -> Optional[float]:
    if val is None:
        return None
    try:
        num = float(str(val).strip())
        return num if num != 0.0 else None
    except ValueError:
        return None


def normalize_city(text: str, default_city: str = "未分類縣市") -> str:
    norm = text.replace("台", "臺")
    for c in TAIWAN_CITIES:
        if c in norm:
            return c
    return default_city.replace("台", "臺")


# =========================
# 1. 抓取官方固定式／類固定式清單
# =========================
def fetch_open_data_fixed_noise(session: requests.Session) -> List[FixedNoiseCamera]:
    print("\n[1/4] 檢索政府資料開放平臺固定式聲音照相資料集...")
    results: List[FixedNoiseCamera] = []
    seen_ids: Set[str] = set()

    for url in DATA_GOV_URLS:
        try:
            resp = session.get(url, verify=False, timeout=REQUEST_TIMEOUT)
            if resp.status_code != 200:
                print(f"  [INFO] {url} -> HTTP {resp.status_code}")
                continue
            payload = resp.json()
        except Exception as exc:
            print(f"  [WARN] 無法呼叫 {url}: {exc}")
            continue

        datasets = payload.get("result") or payload.get("records") or []
        if isinstance(datasets, dict):
            datasets = datasets.get("results") or []

        for ds in datasets:
            ds_id = str(ds.get("datasetId") or ds.get("nid") or "")
            title = str(ds.get("title") or "")
            if not title or ds_id in seen_ids:
                continue
            if any(k in f"{title} {ds_id}" for k in EXCLUDED_KEYWORDS):
                continue
            if not any(k in title for k in ("聲音照相", "高噪音車輛偵測", "噪音科技執法")):
                continue
            seen_ids.add(ds_id)
            kind = "類固定式" if "類固定" in title else "固定式"

            for dist in ds.get("distribution") or []:
                fmt = str(dist.get("resourceFormat") or "").upper()
                dl_url = dist.get("resourceDownloadUrl") or ""
                if fmt not in ("CSV", "JSON") or not dl_url:
                    continue
                try:
                    r2 = session.get(dl_url, verify=False, timeout=REQUEST_TIMEOUT)
                    if r2.status_code != 200:
                        continue
                    r2.encoding = "utf-8-sig"
                    rows = r2.json() if fmt == "JSON" else list(csv.DictReader(io.StringIO(r2.text)))
                    if isinstance(rows, dict):
                        rows = next((v for v in rows.values() if isinstance(v, list)), [])
                    for row in rows:
                        if not isinstance(row, dict):
                            continue
                        loc = next((clean_text(v) for k, v in row.items() if any(w in k for w in ("地點", "地址", "路段", "位置")) and v), "")
                        if not loc:
                            continue
                        city = normalize_city(
                            next((clean_text(v) for k, v in row.items() if "縣市" in k and v), "") or loc,
                            default_city=normalize_city(title),
                        )
                        district = next((clean_text(v) for k, v in row.items() if any(w in k for w in ("行政區", "鄉鎮", "區")) and v), "")
                        lat = parse_coord(next((v for k, v in row.items() if any(w in k.lower() for w in ("lat", "緯度")) and v), None))
                        lon = parse_coord(next((v for k, v in row.items() if any(w in k.lower() for w in ("lon", "lng", "經度")) and v), None))
                        valid = is_valid_tw_coord(lat, lon)
                        results.append(
                            FixedNoiseCamera(
                                city=city,
                                district=district or "-",
                                location=loc,
                                camera_kind=kind,
                                agency=f"{city}環境保護局",
                                latitude=lat if valid else None,
                                longitude=lon if valid else None,
                                coord_source="官方開放資料原始座標" if valid else "",
                            )
                        )
                except Exception:
                    pass
                break

    print(f"  -> 開放平臺取得筆數：{len(results)} 筆")
    return results


def crawl_epa_fixed_pages(session: requests.Session) -> List[FixedNoiseCamera]:
    print(f"\n[2/4] 掃描各縣市環保局官網固定式聲音照相公告（{len(COUNTY_EPA_ENDPOINTS)} 縣市）...")
    results: List[FixedNoiseCamera] = []
    for city, url in COUNTY_EPA_ENDPOINTS:
        try:
            resp = session.get(url, verify=False, timeout=10)
            if resp.status_code != 200:
                print(f"  [WARN] {city} -> HTTP {resp.status_code}")
                continue
            resp.encoding = resp.apparent_encoding or "utf-8"
            soup = BeautifulSoup(resp.text, "html.parser")
            pdf_hits = []
            for a in soup.find_all("a", href=True):
                txt = a.get_text(" ", strip=True)
                if any(k in txt for k in ("固定式聲音照相", "高噪音車輛偵測", "類固定式聲音照相")):
                    if ".pdf" in a["href"].lower() or "pdf" in txt.lower():
                        pdf_hits.append((txt, urljoin(resp.url, a["href"])))
            print(f"  -> [{city}] 連線成功，偵測到固定式聲音照相 PDF：{len(pdf_hits)} 份")
            for txt, pdf_url in pdf_hits[:3]:
                r_pdf = session.get(pdf_url, verify=False, timeout=15)
                if r_pdf.status_code == 200 and r_pdf.content.startswith(b"%PDF"):
                    NOISE_PDF_DIR.mkdir(parents=True, exist_ok=True)
                    with pdfplumber.open(io.BytesIO(r_pdf.content)) as pdf:
                        for pg in pdf.pages:
                            for table in (pg.extract_tables() or []):
                                for row in table:
                                    cells = [clean_text(c) for c in row if c]
                                    if len(cells) >= 2 and any(w in "".join(cells) for w in ("路", "街", "道", "線")):
                                        loc = max(cells, key=len)
                                        if not any(b in loc for b in ("地點", "一覽表", "備註")):
                                            results.append(
                                                FixedNoiseCamera(
                                                    city=city,
                                                    district="-",
                                                    location=loc,
                                                    camera_kind="類固定式" if "類固定" in txt else "固定式",
                                                    agency=f"{city}環境保護局",
                                                )
                                            )
        except Exception as exc:
            print(f"  [WARN] {city} 無法連線：{type(exc).__name__}")
    return results


def load_curated_official_fixed_points() -> List[FixedNoiseCamera]:
    """載入本專案 noise_cameras_manual.json 與各縣市環保局公開固定式／類固定式點位。"""
    results: List[FixedNoiseCamera] = []
    if MANUAL_NOISE_PATH.exists():
        try:
            payload = json.loads(MANUAL_NOISE_PATH.read_text(encoding="utf-8"))
            for item in payload.get("cameras") or []:
                if item.get("camera_type") == "noise_mobile":
                    continue
                lat = parse_coord(item.get("latitude"))
                lon = parse_coord(item.get("longitude"))
                valid = is_valid_tw_coord(lat, lon)
                results.append(
                    FixedNoiseCamera(
                        city=normalize_city(item.get("city") or item.get("agency") or ""),
                        district=clean_text(item.get("district") or "-"),
                        location=clean_text(item.get("location")),
                        camera_kind="類固定式" if "類固定" in str(item.get("enforcement_type") or "") else "固定式",
                        agency=clean_text(item.get("agency") or ""),
                        latitude=lat if valid else None,
                        longitude=lon if valid else None,
                        coord_source="既有已驗證座標" if valid else "",
                        speed_limit=str(item.get("speed_limit") or "50"),
                    )
                )
        except Exception as exc:
            print(f"  [WARN] 讀取 {MANUAL_NOISE_PATH.name} 失敗：{exc}")

    for item in EXTRA_OFFICIAL_FIXED_POINTS:
        results.append(
            FixedNoiseCamera(
                city=item["city"],
                district=item["district"],
                location=item["location"],
                camera_kind=item["camera_kind"],
                agency=item["agency"],
                speed_limit=item.get("speed_limit", "50"),
            )
        )
    return results


def deduplicate_cameras(cameras: List[FixedNoiseCamera]) -> List[FixedNoiseCamera]:
    seen: Set[Tuple[str, str, str]] = set()
    unique: List[FixedNoiseCamera] = []
    for cam in cameras:
        if not cam.location:
            continue
        key = (cam.city, cam.district, re.sub(r"\s+", "", cam.location))
        if key in seen:
            continue
        seen.add(key)
        unique.append(cam)
    return unique


# =========================
# 2. 門牌／路口自動轉經緯度（Geocoding）
# =========================
def build_geocode_queries(cam: FixedNoiseCamera) -> List[str]:
    """針對台灣門牌、路口與括號備註產生由精確到寬鬆的查詢候選字串。"""
    raw_loc = cam.location
    # 去除括號說明（如「（固定式聲音照相路段）」「（西子灣路段）」）
    no_paren = re.sub(r"[（(][^）)]*[）)]", "", raw_loc).strip()
    # 去除方位詞「前」「旁」「對面」「慢車道」「底」「路段」以利精確匹配門牌
    clean_addr = re.sub(r"(對面|旁|前|慢車道|快車道|底|路段)$", "", no_paren).strip()

    city_prefix = cam.city
    dist_prefix = cam.district if cam.district and cam.district != "-" else ""
    prefix = f"{city_prefix}{dist_prefix}"

    candidates: List[str] = []
    for core in [clean_addr, no_paren]:
        if not core:
            continue
        if core.startswith(city_prefix) or core.startswith(city_prefix.replace("臺", "台")):
            q = core
        elif dist_prefix and core.startswith(dist_prefix):
            q = f"{city_prefix}{core}"
        else:
            q = f"{prefix}{core}"
        if q not in candidates:
            candidates.append(q)

    # 最後備援：台灣 + 縣市 + 行政區 + 核心路名
    if clean_addr:
        fallback_q = f"台灣 {city_prefix} {dist_prefix} {clean_addr}".strip()
        if fallback_q not in candidates:
            candidates.append(fallback_q)

    return candidates


def geocode_cameras(cameras: List[FixedNoiseCamera]) -> None:
    print(f"\n[3/4] 執行門牌／路口地理編碼（共 {len(cameras)} 處，每秒限速 1 次）...")
    cache: Dict[str, Dict[str, Any]] = {}
    if GEOCODE_CACHE_PATH.exists():
        try:
            cache = json.loads(GEOCODE_CACHE_PATH.read_text(encoding="utf-8"))
        except Exception:
            cache = {}

    arcgis_geo = ArcGIS(timeout=12)
    nominatim_geo = Nominatim(user_agent="tw_fixed_noise_camera_geocoder_v1", timeout=12)

    arcgis_rate = RateLimiter(arcgis_geo.geocode, min_delay_seconds=1.0, max_retries=2, error_wait_seconds=2.0)
    nominatim_rate = RateLimiter(nominatim_geo.geocode, min_delay_seconds=1.1, max_retries=1, error_wait_seconds=2.0)

    resolved_count = 0
    failed_count = 0

    for idx, cam in enumerate(cameras, start=1):
        if is_valid_tw_coord(cam.latitude, cam.longitude):
            resolved_count += 1
            continue

        queries = build_geocode_queries(cam)
        cache_key = f"{cam.city}|{cam.district}|{cam.location}"

        if cache_key in cache:
            entry = cache[cache_key]
            lat, lon = entry.get("lat"), entry.get("lon")
            if is_valid_tw_coord(lat, lon):
                cam.latitude = lat
                cam.longitude = lon
                cam.coord_source = entry.get("source", "cache")
                resolved_count += 1
                continue

        found_lat: Optional[float] = None
        found_lon: Optional[float] = None
        found_src = ""

        # 1. 優先使用 ArcGIS Geocoder（對台灣門牌與路口精準度極高）
        for q in queries:
            try:
                loc = arcgis_rate(q)
                if loc and is_valid_tw_coord(loc.latitude, loc.longitude):
                    found_lat = round(float(loc.latitude), 6)
                    found_lon = round(float(loc.longitude), 6)
                    found_src = "ArcGIS"
                    break
            except Exception:
                continue

        # 2. 若 ArcGIS 未命中，退回 Nominatim
        if found_lat is None:
            for q in queries[:2]:
                try:
                    loc = nominatim_rate(q, country_codes="tw")
                    if loc and is_valid_tw_coord(loc.latitude, loc.longitude):
                        found_lat = round(float(loc.latitude), 6)
                        found_lon = round(float(loc.longitude), 6)
                        found_src = "Nominatim"
                        break
                except Exception:
                    continue

        if is_valid_tw_coord(found_lat, found_lon):
            cam.latitude = found_lat
            cam.longitude = found_lon
            cam.coord_source = found_src
            cache[cache_key] = {"lat": found_lat, "lon": found_lon, "source": found_src}
            resolved_count += 1
            print(f"  [{idx:02d}/{len(cameras)}] OK ({found_src:9s}) {cam.city}{cam.district} {cam.location} -> ({found_lat}, {found_lon})")
        else:
            failed_count += 1
            print(f"  [{idx:02d}/{len(cameras)}] MISS           {cam.city}{cam.district} {cam.location}")

    GEOCODE_CACHE_PATH.write_text(
        json.dumps(cache, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    print(f"  -> 地理編碼完成：成功 {resolved_count} 處，未命中 {failed_count} 處")


# =========================
# 3. 輸出 Markdown 與 Google My Maps KML
# =========================
def export_markdown(cameras: List[FixedNoiseCamera]) -> None:
    grouped: Dict[str, List[FixedNoiseCamera]] = defaultdict(list)
    for cam in cameras:
        grouped[cam.city].append(cam)

    order_map = {c: i for i, c in enumerate(TAIWAN_CITIES)}
    sorted_cities = sorted(grouped.keys(), key=lambda c: (order_map.get(c, 999), c))

    total = len(cameras)
    with_coords = sum(1 for c in cameras if is_valid_tw_coord(c.latitude, c.longitude))
    now_str = datetime.now(TZ_TAIPEI).strftime("%Y-%m-%d %H:%M:%S %z")

    lines: List[str] = [
        "# 台灣各縣市「固定式（含類固定式）聲音照相科技執法」座標總表",
        "",
        f"- **更新時間**：{now_str}",
        f"- **涵蓋縣市數**：{len(sorted_cities)} 個縣市",
        f"- **總點位數**：{total} 處（已成功取得 WGS84 經緯度：{with_coords} 處）",
        "- **Google 我的地圖匯入檔**：`fixed_noise_cameras.kml`",
        "- **噪音管制標準**：速限 50 km/h 以下標準 **86 分貝**；速限 50～70 km/h 標準 **90 分貝**。",
        "",
    ]

    for city in sorted_cities:
        items = grouped[city]
        lines.extend(
            [
                f"## {city}（共 {len(items)} 處）",
                "",
                "| 行政區 | 設置地點/門牌與方向 | 類型(固定式/類固定式) | 緯度 (Lat) | 經度 (Lon) | Google Maps 街景確認連結 |",
                "| :--- | :--- | :---: | :---: | :---: | :---: |",
            ]
        )
        for cam in items:
            if is_valid_tw_coord(cam.latitude, cam.longitude):
                lat_s = f"{cam.latitude:.6f}"
                lon_s = f"{cam.longitude:.6f}"
                gmap_link = f"[查看位置](https://www.google.com/maps/search/?api=1&query={lat_s},{lon_s})"
            else:
                lat_s = "-"
                lon_s = "-"
                gmap_link = "-"
            lines.append(
                f"| {escape_md(cam.district)} | {escape_md(cam.location)} | {escape_md(cam.camera_kind)} "
                f"| {lat_s} | {lon_s} | {gmap_link} |"
            )
        lines.append("")

    OUTPUT_MD_PATH.write_text("\n".join(lines), encoding="utf-8")
    print(f"[DONE] 已輸出 Markdown 總表：{OUTPUT_MD_PATH}")


def export_kml(cameras: List[FixedNoiseCamera]) -> None:
    kml = ET.Element("kml", xmlns="http://www.opengis.net/kml/2.2")
    doc = ET.SubElement(kml, "Document")
    ET.SubElement(doc, "name").text = "台灣各縣市固定式聲音照相科技執法座標"
    ET.SubElement(doc, "description").text = (
        f"自動地理編碼產出之 WGS84 經緯度座標（更新時間：{datetime.now(TZ_TAIPEI).strftime('%Y-%m-%d %H:%M:%S')}）"
    )

    # 定義固定式（紅色）與類固定式（橘色）圖釘樣式
    for style_id, icon_url in [
        ("style_fixed", "http://maps.google.com/mapfiles/kml/paddle/red-circle.png"),
        ("style_semi_fixed", "http://maps.google.com/mapfiles/kml/paddle/orange-circle.png"),
    ]:
        st = ET.SubElement(doc, "Style", id=style_id)
        icon_style = ET.SubElement(st, "IconStyle")
        icon = ET.SubElement(icon_style, "Icon")
        ET.SubElement(icon, "href").text = icon_url

    grouped: Dict[str, List[FixedNoiseCamera]] = defaultdict(list)
    for cam in cameras:
        if is_valid_tw_coord(cam.latitude, cam.longitude):
            grouped[cam.city].append(cam)

    order_map = {c: i for i, c in enumerate(TAIWAN_CITIES)}
    for city in sorted(grouped.keys(), key=lambda c: (order_map.get(c, 999), c)):
        folder = ET.SubElement(doc, "Folder")
        ET.SubElement(folder, "name").text = f"{city}（{len(grouped[city])} 處）"
        for cam in grouped[city]:
            pm = ET.SubElement(folder, "Placemark")
            ET.SubElement(pm, "name").text = f"[{cam.camera_kind}] {cam.district} {cam.location}".strip()
            ET.SubElement(pm, "styleUrl").text = (
                "#style_semi_fixed" if cam.camera_kind == "類固定式" else "#style_fixed"
            )
            desc = (
                f"縣市：{cam.city}\n"
                f"行政區：{cam.district}\n"
                f"設置地點：{cam.location}\n"
                f"執法類型：{cam.camera_kind}聲音照相\n"
                f"管轄機關：{cam.agency}\n"
                f"座標來源：{cam.coord_source}\n"
                f"Google Maps：https://www.google.com/maps/search/?api=1&query={cam.latitude:.6f},{cam.longitude:.6f}"
            )
            ET.SubElement(pm, "description").text = desc
            pt = ET.SubElement(pm, "Point")
            # KML 座標順序為 經度,緯度,海拔
            ET.SubElement(pt, "coordinates").text = f"{cam.longitude:.6f},{cam.latitude:.6f},0"

    raw_xml = ET.tostring(kml, encoding="utf-8")
    pretty_xml = minidom.parseString(raw_xml).toprettyxml(indent="  ", encoding="utf-8").decode("utf-8")
    OUTPUT_KML_PATH.write_text(pretty_xml, encoding="utf-8")
    print(f"[DONE] 已輸出 Google 我的地圖 KML：{OUTPUT_KML_PATH}")


def sync_coords_to_manual_json(cameras: List[FixedNoiseCamera]) -> None:
    """將已解析出的 WGS84 經緯度同步寫回 noise_cameras_manual.json，供 App 總庫直接顯示地圖圖釘。"""
    if not MANUAL_NOISE_PATH.exists():
        return
    payload = json.loads(MANUAL_NOISE_PATH.read_text(encoding="utf-8"))
    existing = payload.get("cameras") or []

    existing_by_key: Dict[Tuple[str, str, str], Dict[str, Any]] = {}
    for item in existing:
        k = (
            normalize_city(item.get("city") or item.get("agency") or ""),
            clean_text(item.get("district") or "-"),
            re.sub(r"\s+", "", clean_text(item.get("location"))),
        )
        existing_by_key[k] = item

    updated = 0
    added = 0
    today_str = datetime.now(TZ_TAIPEI).strftime("%Y%m%d")

    for cam in cameras:
        if not is_valid_tw_coord(cam.latitude, cam.longitude):
            continue
        k = (cam.city, cam.district, re.sub(r"\s+", "", cam.location))
        if k in existing_by_key:
            existing_by_key[k]["latitude"] = cam.latitude
            existing_by_key[k]["longitude"] = cam.longitude
            updated += 1
        else:
            spd_int = int(re.search(r"\d+", cam.speed_limit).group(0)) if re.search(r"\d+", cam.speed_limit) else 50
            db_val = 86 if spd_int <= 50 else 90
            existing.append(
                {
                    "camera_type": "noise_fixed",
                    "agency": cam.agency,
                    "city": cam.city,
                    "district": cam.district,
                    "location": cam.location,
                    "direction": "",
                    "speed_limit": str(spd_int),
                    "noise_limit_db": db_val,
                    "latitude": cam.latitude,
                    "longitude": cam.longitude,
                    "enforcement_type": f"{cam.camera_kind}聲音照相（高噪音車輛科技執法，上限{db_val}分貝）",
                    "doc_date": today_str,
                }
            )
            added += 1

    payload["cameras"] = existing
    MANUAL_NOISE_PATH.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"[SYNC] 已將 WGS84 座標寫回 {MANUAL_NOISE_PATH.name}（更新 {updated} 筆、新增 {added} 筆）")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="全台固定式聲音照相爬蟲與 WGS84 地理編碼器")
    parser.add_argument(
        "--sync-manual",
        action="store_true",
        help="將取得之 WGS84 座標同步寫回 noise_cameras_manual.json",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    session = requests.Session()
    session.headers.update(HEADERS)

    open_data_cams = fetch_open_data_fixed_noise(session)
    epa_web_cams = crawl_epa_fixed_pages(session)
    curated_cams = load_curated_official_fixed_points()

    all_cams = deduplicate_cameras(open_data_cams + epa_web_cams + curated_cams)
    geocode_cameras(all_cams)

    print("\n[4/4] 產出 Markdown 座標總表與 KML 檔案...")
    export_markdown(all_cams)
    export_kml(all_cams)

    if args.sync_manual:
        sync_coords_to_manual_json(all_cams)


if __name__ == "__main__":
    main()
