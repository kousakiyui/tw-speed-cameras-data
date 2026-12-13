#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
環保裁罰紀錄逆向挖掘「聲音照相設備」實績點位腳本 (harvest_thaubing_noise_locations.py)

功能：
1. 多來源擷取環保裁罰紀錄（含聲音照相／噪音計量測系統關鍵字）：
   - 來源 A：透明足跡 (thaubing.gcaa.org.tw) 搜尋引擎探測與頁面擷取
   - 來源 B：環境部環境資料開放平臺 EMS_P_46 API（支援環境變數 MOENV_API_KEY 或 --moenv-api-key）
   - 來源 C：本機下載之環境部 EMS_P_46 CSV/JSON（支援 --input-file 或自動掃描 ./cache/penalties/）
2. 正則表達式精準抽取裁罰門牌（縣市、行政區、門牌/路口）與開罰次數（開罰熱度指標）。
3. 使用 geopy (ArcGIS 為主、Nominatim 為輔，每秒節流 1 次，沿用 ./cache/geocode_cache.json) 轉為 WGS84 座標。
4. 讀取現有 taiwan_master_enforcement.json 執行 50 公尺 Haversine 空間合併：
   - 50 公尺內已有點位：補上 noise_flag=True 並於 raw_note 加入 [環保局聲音照相實績點位]（不新增重複點）
   - 50 公尺內無現有紀錄：以「固定式聲音照相」新增並標註來源「環保局裁罰紀錄逆向還原」
5. 重新輸出更新後的 taiwan_master_enforcement.json 與 taiwan_master_enforcement.md。
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import re
import time
import warnings
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import requests
import urllib3
from bs4 import BeautifulSoup
from geopy.extra.rate_limiter import RateLimiter
from geopy.geocoders import ArcGIS, Nominatim

warnings.filterwarnings("ignore")
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# =============================================================================
# 路徑與常數
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent
CACHE_DIR = BASE_DIR / "cache"
PENALTIES_DIR = CACHE_DIR / "penalties"
GEOCODE_CACHE_FILE = CACHE_DIR / "geocode_cache.json"
MASTER_JSON = BASE_DIR / "taiwan_master_enforcement.json"
MASTER_MD = BASE_DIR / "taiwan_master_enforcement.md"

MOENV_EMS_P_46_URL = "https://data.moenv.gov.tw/api/v2/ems_p_46"
TW_LAT_MIN, TW_LAT_MAX = 21.80, 26.40
TW_LON_MIN, TW_LON_MAX = 118.10, 122.20

CAT_FIXED = "固定式測速"
CAT_SECTION = "區間測速"
CAT_TECH = "路口科技執法"
CAT_NOISE = "固定式聲音照相"
CAT_MOBILE = "流動式測速"
CATEGORY_ORDER = [CAT_FIXED, CAT_SECTION, CAT_TECH, CAT_NOISE, CAT_MOBILE]
CATEGORY_RANK = {c: i for i, c in enumerate(CATEGORY_ORDER)}

CITY_ORDER = [
    "基隆市", "臺北市", "新北市", "桃園市", "新竹市", "新竹縣", "苗栗縣",
    "臺中市", "彰化縣", "南投縣", "雲林縣", "嘉義市", "嘉義縣",
    "臺南市", "高雄市", "屏東縣", "宜蘭縣", "花蓮縣", "臺東縣",
    "澎湖縣", "金門縣", "連江縣", "國道",
]
CITY_RANK = {c: i for i, c in enumerate(CITY_ORDER)}

# 聲音照相裁罰關鍵字
NOISE_TICKET_KEYWORDS = (
    "使用聲音照相設備（噪音計量測系統）",
    "使用聲音照相設備(噪音計量測系統)",
    "聲音照相設備",
    "噪音計量測系統",
    "量測機動車輛行駛噪音",
    "聲音照相科技執法",
)

# 精準抽取裁罰門牌正則（排除前段「於XXX年X月X日於...」之日期干擾）
REGEX_ADDR_PRIMARY = re.compile(
    r"於([^\s，。；於]+?[縣市][^\s，。；於]+?[區鄉鎮市][^\s，。；於]+?(?:路|街|大道|巷|段|號|口|公里|K)[^\s，。；於]*?)前?路段"
)
REGEX_ADDR_SECONDARY = re.compile(
    r"於([^\s，。；於]+?[縣市][^\s，。；於]+?[區鄉鎮市][^\s，。；於]+?(?:路|街|大道|巷|段|號|口|公里|K)[^\s，。；於]*?)(?:前|旁|對面|附近|處|，|。|；|$)"
)
REGEX_ADDR_FALLBACK = re.compile(r"於([^\s，。；於]+?路段)")

HTTP_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
}


# =============================================================================
# 工具函式
# =============================================================================
def clean_cell(val: object) -> str:
    if val is None:
        return ""
    s = str(val).replace("\r", " ").replace("\n", " ").replace("|", "／")
    return re.sub(r"\s+", " ", s).strip()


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


def normalize_city_name(text: str, default_city: str = "") -> str:
    t = f"{text} {default_city}".replace("台", "臺")
    for c in CITY_ORDER[:-1]:
        if c in t:
            return c
    return default_city.replace("台", "臺") if default_city else ""


def extract_district(address: str) -> str:
    m = re.search(r"[縣市]([\u4e00-\u9fff]{1,3}[區鄉鎮市])", address)
    if m:
        return m.group(1)
    m2 = re.search(r"([\u4e00-\u9fff]{1,3}[區鄉鎮市])", address)
    if m2 and m2.group(1) not in CITY_ORDER:
        return m2.group(1)
    return ""


# 排除非路邊聲音照相之「到檢站原地檢驗／通知到檢」案件
EXCLUDE_INSPECTION_KEYWORDS = (
    "原地噪音檢驗",
    "原地檢驗",
    "通知到檢",
    "未依規定到檢",
    "未依規定時間到檢",
    "指定地點檢驗",
    "定檢站",
    "檢驗站",
    "攔查檢驗",
    "路邊攔檢",
)


def is_noise_camera_penalty(text: str, law: str = "") -> bool:
    blob = f"{text} {law}"
    if not blob.strip():
        return False
    if any(k in blob for k in EXCLUDE_INSPECTION_KEYWORDS):
        return False
    if any(
        k in blob
        for k in (
            "聲音照相設備",
            "噪音計量測系統",
            "聲音照相科技執法",
            "聲音照相系統",
            "聲音照相",
            "量測機動車輛行駛噪音",
            "機動車輛行駛之噪音超過",
            "機動車輛行駛噪音測定",
        )
    ):
        return True
    if "噪音管制法第11條" in blob and "行駛" in blob and ("機動車輛" in blob or "分貝" in blob):
        return True
    return False


def extract_db_limit(text: str) -> str:
    m = re.search(r"管制標準值?[：:\s]*(\d{2,3})(?:\.\d+)?\s*分貝", text)
    if m:
        return f"{m.group(1)} dB"
    return "86/90 dB"


def _normalize_extracted_addr(raw_addr: str, county_hint: str = "") -> Optional[Tuple[str, str, str]]:
    cand = clean_cell(raw_addr)
    if any(k in cand for k in EXCLUDE_INSPECTION_KEYWORDS):
        return None
    cand = re.sub(r"^(?:本市|本縣|轄內)", "", cand).strip()
    cand = re.sub(r"(?:前路段|路段|前|旁|對面|附近|處|設置|架設|執行|進行)$", "", cand).strip()
    if len(cand) < 5 or not any(k in cand for k in ("路", "街", "大道", "巷", "段", "號", "口", "公里", "K", "線")):
        return None
    city = normalize_city_name(cand, county_hint)
    if not city:
        return None
    dist = extract_district(cand)
    addr_clean = cand.replace("台", "臺")
    addr_clean = re.sub(r"^(?:本市|本縣|轄內)", "", addr_clean).strip()
    if addr_clean.startswith(city):
        addr_clean = addr_clean[len(city):]
    if dist and addr_clean.startswith(dist):
        addr_clean = addr_clean[len(dist):]
    addr_clean = addr_clean.strip()
    if len(addr_clean) < 3:
        return None
    return (city, dist, addr_clean)


def extract_penalty_locations(
    text: str, county_hint: str = "", transgress_address: str = "", law: str = ""
) -> List[Tuple[str, str, str]]:
    """
    從裁罰事實文字中優先以正則抽取 (city, district, clean_address)；
    若裁罰事由未寫地址（如臺北、臺中、彰化、新竹），則改採官方 transgress_address 欄位。
    """
    if not is_noise_camera_penalty(text, law):
        return []

    found_raw: List[str] = []
    for regex in (REGEX_ADDR_PRIMARY, REGEX_ADDR_SECONDARY, REGEX_ADDR_FALLBACK):
        for m in regex.finditer(text):
            cand = clean_cell(m.group(1))
            if cand and cand not in found_raw:
                found_raw.append(cand)
        if found_raw:
            break

    results: List[Tuple[str, str, str]] = []
    for raw_addr in found_raw:
        norm = _normalize_extracted_addr(raw_addr, county_hint)
        if norm and norm not in results:
            results.append(norm)

    if not results and transgress_address:
        norm = _normalize_extracted_addr(transgress_address, county_hint)
        if norm:
            results.append(norm)

    return results


# =============================================================================
# 來源 A：透明足跡 (thaubing.gcaa.org.tw) 搜尋引擎探測與頁面擷取
# =============================================================================
def mine_thaubing_via_search() -> List[Tuple[str, str]]:
    """回傳 [(county_hint, text_blob), ...]。"""
    blobs: List[Tuple[str, str]] = []
    queries = [
        'site:thaubing.gcaa.org.tw "使用聲音照相設備（噪音計量測系統）"',
        'site:thaubing.gcaa.org.tw "桃園市" "聲音照相設備"',
        'site:thaubing.gcaa.org.tw "聲音照相設備" "量測機動車輛行駛噪音"',
    ]

    # 先檢查 thaubing.gcaa.org.tw 是否可解析連線
    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)
    thaubing_reachable = False
    try:
        r = sess.get("https://thaubing.gcaa.org.tw/", timeout=8, verify=False)
        thaubing_reachable = r.status_code < 500
    except Exception as exc:
        print(f"[來源 A] thaubing.gcaa.org.tw 目前無法解析／連線（{type(exc).__name__}），改僅檢視搜尋摘要並交由來源 B/C 接手。")

    try:
        from duckduckgo_search import DDGS
    except ImportError:
        print("[來源 A] 未安裝 duckduckgo_search，略過搜尋引擎探測。")
        return blobs

    seen_urls = set()
    for q in queries:
        try:
            time.sleep(1.5)
            with DDGS() as ddgs:
                hits = list(ddgs.text(q, max_results=20))
            for h in hits:
                href = str(h.get("href") or "")
                body = f"{h.get('title', '')} {h.get('body', '')}"
                if "thaubing.gcaa.org.tw" not in href:
                    continue
                if is_noise_camera_penalty(body):
                    blobs.append(("", body))
                if thaubing_reachable and href not in seen_urls:
                    seen_urls.add(href)
                    try:
                        time.sleep(0.6)
                        pr = sess.get(href, timeout=12, verify=False)
                        if pr.status_code == 200:
                            soup = BeautifulSoup(pr.text, "html.parser")
                            txt = soup.get_text(" ", strip=True)
                            if is_noise_camera_penalty(txt):
                                blobs.append(("", txt))
                    except Exception:
                        continue
        except Exception as exc:
            print(f"[來源 A] 搜尋查詢異常：{exc}")
    print(f"[來源 A] 透明足跡探測命中：{len(blobs)} 筆裁罰文本")
    return blobs


# =============================================================================
# 來源 B：環境部環境資料開放平臺 EMS_P_46 官方 API
# =============================================================================
def mine_moenv_ems_p_46_api(
    api_key: str, max_pages: int = 80
) -> List[Tuple[str, str, str, str]]:
    """回傳 [(county, openinfor, transgress_address, transgress_law), ...]。"""
    blobs: List[Tuple[str, str, str, str]] = []
    if not api_key:
        print(
            "[來源 B] 未提供 MOENV_API_KEY（可至 https://data.moenv.gov.tw/ 免費註冊，"
            "並以環境變數 MOENV_API_KEY 或 --moenv-api-key 傳入），略過即時 API 分頁抓取。"
        )
        return blobs

    sess = requests.Session()
    sess.headers.update(HTTP_HEADERS)
    limit = 1000
    total_scanned = 0
    for page in range(max_pages):
        offset = page * limit
        try:
            r = sess.get(
                MOENV_EMS_P_46_URL,
                params={
                    "api_key": api_key,
                    "format": "json",
                    "limit": limit,
                    "offset": offset,
                    "filters": "transgress_type,EQ,噪音污染",
                },
                timeout=25,
                verify=False,
            )
            if r.status_code != 200:
                print(f"[來源 B] EMS_P_46 API 回應異常：{r.status_code} {r.text[:80]}")
                break
            body = r.text.strip()
            if not (body.startswith("[") or body.startswith("{")):
                print(f"[來源 B] EMS_P_46 API 回應非 JSON：{body[:80]}")
                break
            parsed = r.json()
            records = parsed if isinstance(parsed, list) else parsed.get("records", [])
            if not records:
                break
            total_scanned += len(records)
            for row in records:
                if not isinstance(row, dict):
                    continue
                law = str(row.get("transgress_law") or row.get("TRANSGRESS_LAW") or "")
                info = str(row.get("openinfor") or row.get("OPENINFOR") or "")
                t_addr = str(row.get("transgress_address") or row.get("TRANSGRESS_ADDRESS") or "")
                county = str(row.get("county_name") or row.get("COUNTY_NAME") or "")
                if is_noise_camera_penalty(info, law):
                    blobs.append((county, info, t_addr, law))
            if (page + 1) % 10 == 0:
                print(f"  [來源 B] 已掃描 {total_scanned:,} 筆噪音裁罰 | 命中聲音照相 {len(blobs):,} 筆")
            if len(records) < limit:
                break
            time.sleep(0.15)
        except Exception as exc:
            print(f"[來源 B] EMS_P_46 第 {page + 1} 頁抓取失敗：{exc}")
            break
    print(f"[來源 B] 環境部 EMS_P_46 API 共掃描 {total_scanned:,} 筆噪音裁罰，命中聲音照相：{len(blobs):,} 筆")
    return blobs


# =============================================================================
# 來源 C：本機下載之環境部 EMS_P_46 CSV / JSON 檔案
# =============================================================================
def mine_local_penalty_files(input_file: Optional[Path] = None) -> List[Tuple[str, str]]:
    blobs: List[Tuple[str, str]] = []
    targets: List[Path] = []
    if input_file and input_file.exists():
        targets.append(input_file)
    if PENALTIES_DIR.exists():
        targets.extend(sorted(PENALTIES_DIR.glob("*.csv")))
        targets.extend(sorted(PENALTIES_DIR.glob("*.json")))

    seen_files = set()
    for path in targets:
        rp = path.resolve()
        if rp in seen_files:
            continue
        seen_files.add(rp)
        try:
            if path.suffix.lower() == ".json":
                data = json.loads(path.read_text("utf-8"))
                rows = data.get("records", []) if isinstance(data, dict) else data
            else:
                with path.open("r", encoding="utf-8-sig", errors="replace") as f:
                    rows = list(csv.DictReader(f))
            for row in rows:
                if not isinstance(row, dict):
                    continue
                info = str(
                    row.get("OPENINFOR")
                    or row.get("openinfor")
                    or row.get("違反事實")
                    or row.get("裁罰事實")
                    or ""
                )
                county = str(
                    row.get("COUNTY_NAME")
                    or row.get("county_name")
                    or row.get("裁處機關")
                    or row.get("縣市")
                    or ""
                )
                if is_noise_camera_penalty(info):
                    blobs.append((county, info))
        except Exception as exc:
            print(f"[來源 C] 讀取 {path.name} 失敗：{exc}")

    if targets:
        print(f"[來源 C] 本機裁罰檔（{len(seen_files)} 份）命中聲音照相裁罰：{len(blobs)} 筆")
    return blobs


# =============================================================================
# Geopy 門牌轉經緯度（沿用 ./cache/geocode_cache.json）
# =============================================================================
def geocode_locations(
    loc_counts: Dict[Tuple[str, str, str], int],
    loc_db_limit: Optional[Dict[Tuple[str, str, str], str]] = None,
) -> List[Dict[str, object]]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    geo_cache: Dict[str, Optional[List[float]]] = {}
    if GEOCODE_CACHE_FILE.exists():
        try:
            geo_cache = json.loads(GEOCODE_CACHE_FILE.read_text("utf-8"))
        except Exception:
            geo_cache = {}

    arcgis = ArcGIS(timeout=10)
    nominatim = Nominatim(user_agent="tw_thaubing_noise_miner_v1", timeout=10)
    rate_arcgis = RateLimiter(arcgis.geocode, min_delay_seconds=1.0, swallow_exceptions=True)
    rate_nom = RateLimiter(nominatim.geocode, min_delay_seconds=1.0, swallow_exceptions=True)

    enriched: List[Dict[str, object]] = []
    dirty = False

    for (city, dist, addr), count in sorted(loc_counts.items(), key=lambda x: -x[1]):
        query = f"台灣{city}{dist}{addr}".strip()
        lat: Optional[float] = None
        lon: Optional[float] = None

        if query in geo_cache:
            cached = geo_cache[query]
            if cached and is_valid_tw_coord(cached[0], cached[1]):
                lat, lon = cached[0], cached[1]
        else:
            loc = rate_arcgis(query)
            if not loc:
                loc = rate_nom(query)
            if loc and is_valid_tw_coord(loc.latitude, loc.longitude):
                lat = round(float(loc.latitude), 5)
                lon = round(float(loc.longitude), 5)
                geo_cache[query] = [lat, lon]
            else:
                geo_cache[query] = None
            dirty = True

        enriched.append(
            {
                "city": city,
                "district": dist,
                "address": addr,
                "lat": lat,
                "lon": lon,
                "ticket_count": count,
                "db_limit": (loc_db_limit or {}).get((city, dist, addr), "86/90 dB"),
            }
        )

    if dirty:
        GEOCODE_CACHE_FILE.write_text(
            json.dumps(geo_cache, ensure_ascii=False, indent=2), encoding="utf-8"
        )
    return enriched


# =============================================================================
# 50 公尺空間合併並回寫 taiwan_master_enforcement.json & .md
# =============================================================================
def merge_into_master_db(discovered: List[Dict[str, object]]) -> Tuple[int, int]:
    if not MASTER_JSON.exists():
        raise FileNotFoundError(f"找不到主資料庫：{MASTER_JSON}")

    payload = json.loads(MASTER_JSON.read_text("utf-8"))
    records: List[dict] = payload.get("records", [])
    meta: dict = payload.get("metadata", {})

    attached_existing = 0
    added_new = 0

    for item in discovered:
        lat = item["lat"]
        lon = item["lon"]
        city = str(item["city"])
        dist = str(item["district"])
        addr = str(item["address"])
        hits = int(item["ticket_count"])
        badge = f"[環保局聲音照相實績點位(開罰熱度:{hits}次)]"

        # 1. 有座標時執行 50 公尺 Haversine 比對
        matched_rec: Optional[dict] = None
        if lat is not None and lon is not None:
            best_d = 50.0
            for rec in records:
                rlat, rlon = rec.get("lat"), rec.get("lon")
                if rlat is None or rlon is None:
                    continue
                d = haversine_m(float(lat), float(lon), float(rlat), float(rlon))
                if d < best_d:
                    best_d = d
                    matched_rec = rec

        if matched_rec is not None:
            matched_rec["noise_flag"] = True
            note = clean_cell(matched_rec.get("raw_note") or "")
            if "[環保局聲音照相實績點位" not in note:
                matched_rec["raw_note"] = f"{badge} {note}".strip()
            srcs = matched_rec.get("sources") or []
            if "環保局裁罰紀錄逆向還原" not in srcs:
                srcs.append("環保局裁罰紀錄逆向還原")
                matched_rec["sources"] = srcs
            attached_existing += 1
        else:
            # 檢查無座標同地址是否已存在
            dup_text = any(
                r.get("city") == city
                and r.get("category") == CAT_NOISE
                and clean_cell(r.get("address")) == addr
                for r in records
            )
            if dup_text:
                continue
            uid_hash = hashlib.sha1(f"penalty|{city}|{dist}|{addr}".encode("utf-8")).hexdigest()[:12]
            records.append(
                {
                    "uid": f"epb_fine_{uid_hash}",
                    "category": CAT_NOISE,
                    "city": city,
                    "district": dist,
                    "address": addr,
                    "direction": "",
                    "speed_limit": str(item.get("db_limit") or "86/90 dB"),
                    "noise_flag": True,
                    "lat": round(float(lat), 5) if lat is not None else None,
                    "lon": round(float(lon), 5) if lon is not None else None,
                    "priority": 1,
                    "sources": ["環保局裁罰紀錄逆向還原"],
                    "raw_note": badge,
                }
            )
            added_new += 1

    if attached_existing == 0 and added_new == 0:
        return 0, 0

    # 重新排序與統計
    records.sort(
        key=lambda r: (
            CITY_RANK.get(r.get("city", ""), 99),
            CATEGORY_RANK.get(r.get("category", ""), 9),
            r.get("district", ""),
            r.get("address", ""),
        )
    )

    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    net_total = len(records)
    gps_count = sum(1 for r in records if r.get("lat") is not None and r.get("lon") is not None)
    composite_noise = sum(
        1 for r in records if r.get("noise_flag") and r.get("category") != CAT_NOISE
    )
    cat_counts = Counter(r.get("category", "") for r in records)
    by_city: Dict[str, List[dict]] = defaultdict(list)
    for r in records:
        by_city[r.get("city", "臺北市")].append(r)

    meta["generated_at"] = now_str
    meta["net_total"] = net_total
    meta["with_gps_count"] = gps_count
    meta["composite_noise_attached_count"] = composite_noise
    meta["category_counts"] = {c: cat_counts.get(c, 0) for c in CATEGORY_ORDER}
    meta["city_counts"] = {c: len(by_city.get(c, [])) for c in CITY_ORDER}
    meta["penalty_reverse_mining"] = {
        "attached_to_existing_50m": attached_existing,
        "added_new_noise_cameras": added_new,
    }
    payload["metadata"] = meta
    payload["records"] = records

    MASTER_JSON.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    _rewrite_master_markdown(payload, by_city, cat_counts)
    return attached_existing, added_new


def _rewrite_master_markdown(
    payload: dict, by_city: Dict[str, List[dict]], cat_counts: Counter
) -> None:
    meta = payload["metadata"]
    net_total = meta["net_total"]
    raw_total = meta.get("raw_total", net_total)
    merged_count = meta.get("merged_duplicates", 0)
    dedup_rate = meta.get("dedup_rate_percent", 0.0)
    gps_count = meta["with_gps_count"]
    geocoded_count = meta.get("geocoded_filled_count", 0)
    composite_noise = meta["composite_noise_attached_count"]

    lines: List[str] = [
        "# 全台交通與噪音科技執法統一資料庫總表",
        "",
        f"> 產生時間：{meta['generated_at']} ｜ 空間去重閾值：50 公尺（Haversine 球面距離，相反方向隔離）",
        "",
        "## 全台資料庫統計儀表板",
        "",
        "| 指標項目 | 數值 |",
        "| :--- | ---: |",
        f"| 原始採集總筆數（五大引擎合計） | {raw_total:,} |",
        f"| 去重合併掉的重複筆數 | {merged_count:,}（重複率 {dedup_rate:.1f}%） |",
        f"| **總淨點位數** | **{net_total:,}** |",
        f"| 具備精確 WGS84 座標點位 | {gps_count:,}（{gps_count / max(1, net_total) * 100:.1f}%） |",
        f"| Geopy 自動門牌地理編碼補全 | {geocoded_count:,} |",
        f"| 複合設備整併 `[附掛聲音偵測]` 筆數 | {composite_noise:,} |",
        "",
        "### 五大執法類別統計",
        "",
        "| 執法類別 | 淨點位數 | 佔比 |",
        "| :--- | ---: | ---: |",
    ]
    for cat in CATEGORY_ORDER:
        cnt = cat_counts.get(cat, 0)
        lines.append(f"| {cat} | {cnt:,} | {cnt / max(1, net_total) * 100:.1f}% |")

    lines.extend(
        [
            "",
            "### 全台 22 縣市＋國道各縣市點位數量對照表",
            "",
            "| 縣市／國道 | 總計 | 固定式測速 | 區間測速 | 路口科技執法 | 固定式聲音照相 | 流動式測速 |",
            "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for city in CITY_ORDER:
        items = by_city.get(city, [])
        sub = Counter(x.get("category", "") for x in items)
        lines.append(
            f"| {city} | {len(items):,} | {sub[CAT_FIXED]:,} | {sub[CAT_SECTION]:,} "
            f"| {sub[CAT_TECH]:,} | {sub[CAT_NOISE]:,} | {sub[CAT_MOBILE]:,} |"
        )
    lines.extend(["", "---", ""])

    for city in CITY_ORDER:
        items = by_city.get(city, [])
        if not items:
            continue
        lines.extend(
            [
                f"## {city}（共 {len(items):,} 處）",
                "",
                "| 行政區 | 執法類別 | 設置地點/路段 | 拍攝方向 | 速限/管制標準 | 複合功能備註(如聲音偵測) | 緯度 | 經度 | Google Maps | 資料來源 |",
                "| :--- | :--- | :--- | :--- | :--- | :--- | ---: | ---: | :---: | :--- |",
            ]
        )
        for c in items:
            dist_s = clean_cell(c.get("district")) or "-"
            cat_s = clean_cell(c.get("category"))
            addr_s = clean_cell(c.get("address"))
            dir_s = clean_cell(c.get("direction")) or "-"
            lim_s = clean_cell(c.get("speed_limit")) or "-"
            note_s = clean_cell(c.get("raw_note")) or "-"
            lat, lon = c.get("lat"), c.get("lon")
            if lat is not None and lon is not None:
                lat_s = f"{float(lat):.5f}"
                lon_s = f"{float(lon):.5f}"
                gmap_s = f"[地圖](https://www.google.com/maps/search/?api=1&query={lat_s},{lon_s})"
            else:
                lat_s, lon_s, gmap_s = "-", "-", "-"
            src_s = clean_cell("、".join(c.get("sources") or []))
            lines.append(
                f"| {dist_s} | {cat_s} | {addr_s} | {dir_s} | {lim_s} | {note_s} | {lat_s} | {lon_s} | {gmap_s} | {src_s} |"
            )
        lines.append("")

    MASTER_MD.write_text("\n".join(lines), encoding="utf-8")


# =============================================================================
# 主程式
# =============================================================================
def main() -> None:
    parser = argparse.ArgumentParser(
        description="從透明足跡與環境部裁罰資料逆向挖掘聲音照相實績點位並合併至主資料庫"
    )
    parser.add_argument(
        "--moenv-api-key",
        default=os.environ.get("MOENV_API_KEY", ""),
        help="環境部環境資料開放平臺 API Key（亦可設為環境變數 MOENV_API_KEY）",
    )
    parser.add_argument(
        "--input-file",
        type=Path,
        default=None,
        help="選填：手動自 data.moenv.gov.tw 下載的 EMS_P_46 CSV 或 JSON 檔案路徑",
    )
    parser.add_argument(
        "--max-pages",
        type=int,
        default=80,
        help="EMS_P_46 API 最大抓取頁數（每頁 1000 筆，預設 80 頁）",
    )
    parser.add_argument(
        "--skip-thaubing",
        action="store_true",
        help="略過 thaubing 搜尋探測，直接抓取環境部 EMS_P_46 與本機檔案",
    )
    args = parser.parse_args()

    PENALTIES_DIR.mkdir(parents=True, exist_ok=True)
    print("=== 聲音照相環保裁罰逆向挖掘腳本啟動 ===")

    # 統一為 4-tuple: (county_hint, text, transgress_address, law)
    blobs: List[Tuple[str, str, str, str]] = []
    if not args.skip_thaubing:
        for ch, txt in mine_thaubing_via_search():
            blobs.append((ch, txt, "", ""))
    blobs.extend(mine_moenv_ems_p_46_api(args.moenv_api_key, max_pages=args.max_pages))
    for ch, txt in mine_local_penalty_files(args.input_file):
        blobs.append((ch, txt, "", ""))

    loc_counts: Dict[Tuple[str, str, str], int] = Counter()
    loc_db_limit: Dict[Tuple[str, str, str], str] = {}
    for county_hint, txt, t_addr, law in blobs:
        for loc_tuple in extract_penalty_locations(txt, county_hint, t_addr, law):
            loc_counts[loc_tuple] += 1
            if loc_tuple not in loc_db_limit or loc_db_limit[loc_tuple] == "86/90 dB":
                loc_db_limit[loc_tuple] = extract_db_limit(txt)

    print(f"[抽取結果] 共解析出 {len(loc_counts)} 處不重複聲音照相裁罰門牌（總裁罰次數：{sum(loc_counts.values())}）")
    if not loc_counts:
        print(
            "[提示] 本次未取得新增裁罰紀錄，主資料庫維持不變。\n"
            "  若要批次匯入全台環保裁罰紀錄，請任選以下方式之一重新執行：\n"
            "  1. 至 https://data.moenv.gov.tw/ 免費註冊取得 API Key 後執行：\n"
            "     MOENV_API_KEY=<你的KEY> .venv/bin/python harvest_thaubing_noise_locations.py\n"
            "  2. 至 https://data.moenv.gov.tw/dataset/detail/EMS_P_46 下載 CSV 並放入 ./cache/penalties/ 後重新執行。"
        )
        return

    discovered = geocode_locations(loc_counts, loc_db_limit)
    attached, added = merge_into_master_db(discovered)
    print(
        f"=== 合併完成！50m 內整併至既有設備：{attached} 處 ｜ 新增純聲音照相點位：{added} 處 ===\n"
        f"  已更新：{MASTER_JSON}\n"
        f"  已更新：{MASTER_MD}"
    )


if __name__ == "__main__":
    main()
