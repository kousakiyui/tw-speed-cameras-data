#!/usr/bin/env python3
"""
台灣全區測速、區間測速、科技執法與聲音照相高效併發挖掘引擎（v3.1）。

特性：
- 全來源 ThreadPoolExecutor 併發抓取（警政署 7320、交通部 Digiroad、縣市移動式 PDF、
  已地理編碼聲音照相、GitHub 開源圖資、OSM Overpass），無重複 API 請求。
- SHA-256 PDF 解析快取：未變更 PDF 零延遲跳過 pdfplumber。
- 雙階段去重：同類別 30m 空間＋括號正規化文字去重 → 跨類別 30m 複合點位合併（is_composite / all_types）。
- 單次產出 taiwan_all_enforcement_master.json/.md 與相容檔 all_speed_cameras.json / all_mobile_speed_cameras.md。
"""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import os
import re
import time
import warnings
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import unquote, urljoin, urlparse

import pdfplumber
import requests
import urllib3
from bs4 import BeautifulSoup
from requests.adapters import HTTPAdapter

warnings.filterwarnings("ignore")
urllib3.disable_warnings()

BASE_DIR = Path(__file__).resolve().parent
PDF_DIR = BASE_DIR / "mobile_speed_camera_pdfs"
PDF_CACHE_PATH = PDF_DIR / "_pdf_parse_cache.json"
NOISE_MANUAL_PATH = BASE_DIR / "noise_cameras_manual.json"
OUT_MASTER_MD = BASE_DIR / "taiwan_all_enforcement_master.md"
OUT_MASTER_JSON = BASE_DIR / "taiwan_all_enforcement_master.json"
OUT_COMPAT_ALL_JSON = PDF_DIR / "all_speed_cameras.json"
OUT_COMPAT_MOB_MD = PDF_DIR / "all_mobile_speed_cameras.md"

TZ_TW = timezone(timedelta(hours=8))
TW_BOUNDS = (21.5, 26.5, 118.0, 122.5)
CATEGORIES = ["固定測速", "流動測速", "科技執法", "區間測速", "聲音照相", "高取締熱點"]
CAT_TO_KEY = {
    "固定測速": "fixed", "流動測速": "mobile", "科技執法": "tech_enforcement",
    "區間測速": "section_speed", "聲音照相": "noise_fixed", "高取締熱點": "hotspot",
}
CITIES = [
    "臺北市", "新北市", "基隆市", "桃園市", "新竹市", "新竹縣", "苗栗縣", "臺中市",
    "彰化縣", "南投縣", "雲林縣", "嘉義市", "嘉義縣", "臺南市", "高雄市", "屏東縣",
    "宜蘭縣", "花蓮縣", "臺東縣", "澎湖縣", "金門縣", "連江縣", "國道", "未分類",
]
CENTROIDS = [
    ("臺北市", 25.0478, 121.5319), ("新北市", 25.0120, 121.4657), ("基隆市", 25.1283, 121.7419),
    ("桃園市", 24.9936, 121.3010), ("新竹市", 24.8039, 120.9647), ("新竹縣", 24.8387, 121.0177),
    ("苗栗縣", 24.5602, 120.8214), ("臺中市", 24.1477, 120.6736), ("彰化縣", 24.0518, 120.5161),
    ("南投縣", 23.9609, 120.9719), ("雲林縣", 23.7092, 120.4313), ("嘉義市", 23.4801, 120.4491),
    ("嘉義縣", 23.4518, 120.2555), ("臺南市", 22.9997, 120.2270), ("高雄市", 22.6273, 120.3014),
    ("屏東縣", 22.5519, 120.5488), ("宜蘭縣", 24.7021, 121.7377), ("花蓮縣", 23.9872, 121.6015),
    ("臺東縣", 22.7583, 121.1444), ("澎湖縣", 23.5711, 119.5793), ("金門縣", 24.4493, 118.3767),
    ("連江縣", 26.1505, 119.9499),
]
NPA_API = "https://data.gov.tw/api/v2/rest/dataset/7320"
NPA_FALLBACK = (
    "https://opdadm.moi.gov.tw/api/v1/no-auth/resource/api/dataset/"
    "EA5E6FCD-B82D-43B7-A5CF-E9893253187E/resource/63C8A4CE-6A7D-49F8-8D3F-CE4F791941C6/download"
)
MOTC_API = "https://digiroad.transportdata.tw/api/v1/Digiroad/Facility/TrafficEnforcementCamera"
NTPC_BOARD = "https://www.traffic.police.ntpc.gov.tw/lp-1084-27-{p}-60.html"
TAIPEI_MOBILE_PAGE = "https://td.police.gov.taipei/cp.aspx?n=B9ECC8F49C36FDEC"
TITLE_RE = re.compile(r"(移動式|非固定式|科學儀器|固定式).*(測速|測照|執法).*(地點|路段|一覽表|公告)")
GITHUB_RAW_SOURCES = [
    ("binomial0418/RoadRadar", "https://raw.githubusercontent.com/binomial0418/RoadRadar/main/camera_data.csv"),
    ("alan30678/tw-speed-cameras", "https://raw.githubusercontent.com/alan30678/tw-speed-cameras/main/cameras.json"),
    ("kao273183/taiwan-speed-cameras", "https://raw.githubusercontent.com/kao273183/taiwan-speed-cameras/main/all_speed_cameras.csv"),
]


@dataclass
class Record:
    category: str
    city: str
    district: str
    location: str
    direction: str
    limit_std: str
    lat: Optional[float]
    lon: Optional[float]
    source: str
    enforcement_detail: str = ""
    doc_date: str = ""
    all_categories: List[str] = field(default_factory=list)

    def __post_init__(self) -> None:
        if not self.all_categories:
            self.all_categories = [self.category]


def make_session() -> requests.Session:
    s = requests.Session()
    adapter = HTTPAdapter(pool_connections=24, pool_maxsize=24)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    s.headers.update({"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) Chrome/124.0.0.0"})
    return s


def clean(val: Any) -> str:
    return re.sub(r"[ \t\u3000\r\n]+", " ", str(val or "")).strip()


def esc_md(val: Any) -> str:
    return clean(val).replace("|", "\\|") or "-"


def parse_coord(val: Any) -> Optional[float]:
    try:
        v = float(str(val).strip())
        return v if v != 0.0 else None
    except (ValueError, TypeError):
        return None


def valid_tw(lat: Optional[float], lon: Optional[float]) -> bool:
    return (
        lat is not None and lon is not None
        and TW_BOUNDS[0] <= lat <= TW_BOUNDS[1]
        and TW_BOUNDS[2] <= lon <= TW_BOUNDS[3]
    )


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    p1, p2 = math.radians(lat1), math.radians(lat2)
    a = math.sin(math.radians(lat2 - lat1) / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(math.radians(lon2 - lon1) / 2) ** 2
    return 12742000.0 * math.asin(math.sqrt(a))


def norm_city(text: str, lat: Optional[float] = None, lon: Optional[float] = None) -> str:
    t = clean(text).replace("台", "臺")
    if "國道" in t:
        return "國道"
    for c in CITIES[:-2]:
        if c in t:
            return c
    if valid_tw(lat, lon):
        return min(CENTROIDS, key=lambda x: (lat - x[1]) ** 2 + (lon - x[2]) ** 2)[0]  # type: ignore[operator]
    return "未分類"


def extract_dist(loc: str, exp: str = "") -> str:
    e = clean(exp)
    if e and e != "-":
        return e
    m = re.match(r"^(?:[臺台]?[\u4e00-\u9fff]{1,2}[市縣])?([\u4e00-\u9fff]{1,3}(?:區|鄉|鎮|市|分局))", loc)
    return m.group(1) if (m and m.group(1) not in ("市區", "工業區", "園區", "學區")) else ""


def classify(text: str, default: str = "固定測速") -> str:
    t = clean(text)
    if any(k in t for k in ("聲音照相", "噪音照相", "高噪音", "噪音科技執法", "分貝")):
        return "聲音照相"
    if any(k in t for k in ("區間測速", "區間平均速率", "average_speed")):
        return "區間測速"
    if any(k in t for k in ("移動式", "非固定式", "流動測速", "機動測速")):
        return "流動測速"
    if any(k in t for k in ("科技執法", "闖紅燈", "不停讓行人", "違規停車", "多功能執法", "traffic_signals")):
        return "科技執法"
    return default


def fmt_limit(spd: str = "", db: Any = None, cat: str = "") -> str:
    m = re.search(r"(\d{2,3}(?:/\d{2,3})?)", clean(spd))
    s = f"{m.group(1)} km/h" if m else ""
    if cat == "聲音照相":
        m_db = re.search(r"\d+", str(db or ""))
        db_v = int(m_db.group(0)) if m_db else (86 if (not m or int(m.group(1).split("/")[0]) <= 50) else 90)
        return f"{s} / {db_v} dB" if s else f"{db_v} dB"
    return s or clean(spd)


# =========================
# 併發資料擷取管線
# =========================
def fetch_npa_fixed(session: requests.Session) -> List[Record]:
    dl_url, doc_date = NPA_FALLBACK, datetime.now(TZ_TW).strftime("%Y%m%d")
    try:
        r = session.get(NPA_API, verify=False, timeout=8)
        if r.status_code == 200:
            res = r.json().get("result") or {}
            m = re.search(r"(\d{4})-(\d{2})-(\d{2})", str(res.get("modifiedDate") or ""))
            if m:
                doc_date = "".join(m.groups())
            for d in res.get("distribution") or []:
                if str(d.get("resourceFormat", "")).upper() == "CSV" and d.get("resourceDownloadUrl"):
                    dl_url = d["resourceDownloadUrl"]
                    break
    except Exception:
        pass
    try:
        r2 = session.get(dl_url, verify=False, timeout=12)
        if r2.status_code != 200:
            return []
        r2.encoding = "utf-8-sig"
        recs: List[Record] = []
        for row in csv.DictReader(io.StringIO(r2.text)):
            addr, c_raw = clean(row.get("Address")), clean(row.get("CityName"))
            if not addr or c_raw == "設置縣市" or addr == "設置地址":
                continue
            lat, lon = parse_coord(row.get("Latitude")), parse_coord(row.get("Longitude"))
            ok = valid_tw(lat, lon)
            cat = classify(addr, "固定測速")
            recs.append(Record(
                cat, norm_city(f"{c_raw} {row.get('DeptNm', '')} {addr}", lat if ok else None, lon if ok else None),
                clean(row.get("RegionName") or row.get("BranchNm")), addr, clean(row.get("direct")),
                fmt_limit(clean(row.get("limit")), cat=cat),
                round(lat, 6) if ok else None, round(lon, 6) if ok else None,  # type: ignore[arg-type]
                "警政署 OpenData (7320)", "固定式測速照相", doc_date,
            ))
        return recs
    except Exception:
        return []


def fetch_motc_tech(session: requests.Session) -> List[Record]:
    recs: List[Record] = []
    skip = 0
    while True:
        try:
            r = session.get(MOTC_API, params={"$top": 1000, "$skip": skip, "$format": "JSON"}, verify=False, timeout=12)
            if r.status_code != 200:
                break
            facs = (r.json().get("FacilityList") or {}).get("Facilities") or []
            if not facs:
                break
            for it in facs:
                loc, desc = clean(it.get("Location")), clean(it.get("Description"))
                if not loc and not desc:
                    continue
                full_loc = f"{loc}（{desc}）" if (loc and desc and desc not in loc) else (loc or desc)
                lat, lon = parse_coord(it.get("Lat")), parse_coord(it.get("Lon"))
                ok = valid_tw(lat, lon)
                kind, enf = clean(it.get("FacilityKind")), clean(it.get("EnforcementTypes"))
                cat = classify(f"{kind} {enf}", "科技執法")
                m_d = re.search(r"(\d{4})-(\d{2})-(\d{2})", str(it.get("LastUpdateTime") or ""))
                recs.append(Record(
                    cat, norm_city(f"{it.get('CityName', '')} {it.get('Authority', '')}", lat if ok else None, lon if ok else None),
                    clean(it.get("TownName") or it.get("Authority")), full_loc, clean(it.get("Bearing")),
                    fmt_limit(clean(it.get("SpeedLimit")), cat=cat) or enf[:24],
                    round(lat, 6) if ok else None, round(lon, 6) if ok else None,  # type: ignore[arg-type]
                    "交通部 Digiroad API", " / ".join(p for p in (kind, enf) if p) or "科技執法",
                    "".join(m_d.groups()) if m_d else "",
                ))
            if len(facs) < 1000:
                break
            skip += 1000
        except Exception:
            break
    return recs


def fetch_osm_overpass(session: requests.Session) -> List[Record]:
    ql = '[out:json][timeout:4];(node["highway"="speed_camera"](21.8,119.3,25.4,122.1);node["enforcement"~"maxspeed|traffic_signals|average_speed"](21.8,119.3,25.4,122.1););out;'
    try:
        r = session.post("https://overpass-api.de/api/interpreter", data={"data": ql}, headers={"Accept": "application/json", "User-Agent": "TWSpeedHarvester/3.1"}, verify=False, timeout=5)
        if r.status_code != 200:
            return []
        recs: List[Record] = []
        for el in r.json().get("elements") or []:
            lat, lon = parse_coord(el.get("lat")), parse_coord(el.get("lon"))
            if not valid_tw(lat, lon):
                continue
            t = el.get("tags") or {}
            name = clean(t.get("name") or t.get("name:zh") or t.get("description") or f"OSM node/{el.get('id')}")
            cat = classify(f"{t.get('enforcement', '')} {name}", "固定測速")
            recs.append(Record(
                cat, norm_city(f"{t.get('addr:city', '')} {name}", lat, lon),
                extract_dist(name, t.get("addr:district") or ""), name, clean(t.get("direction")),
                fmt_limit(clean(t.get("maxspeed")), cat=cat),
                round(lat, 6), round(lon, 6), "OpenStreetMap",  # type: ignore[arg-type]
            ))
        return recs
    except Exception:
        return []


def fetch_sahsu_geofence(session: requests.Session) -> List[Record]:
    recs: List[Record] = []
    base = "https://raw.githubusercontent.com/sahsu/op-geofence-data-public/main/zones/v2"
    # 1. points.jsonl.gz (地方科技執法 + 租賃式多功能 + 固定測速)
    try:
        r = session.get(f"{base}/points.jsonl.gz", verify=False, timeout=12)
        if r.status_code == 200:
            for line in gzip.decompress(r.content).decode("utf-8").splitlines():
                if not line.strip():
                    continue
                o = json.loads(line)
                lat, lon = parse_coord(o.get("lat")), parse_coord(o.get("lon"))
                if not valid_tw(lat, lon):
                    continue
                raw_cat = clean(o.get("category") or "")
                cat = classify(raw_cat, "固定測速")
                loc = clean(o.get("location") or o.get("road_ref") or raw_cat or o.get("zone_id"))
                city = norm_city(loc, lat, lon)
                lim = fmt_limit(str(o.get("limit_kph") or ""), cat=cat)
                recs.append(Record(
                    cat, city, extract_dist(loc), loc, clean(o.get("bearing_hint") or ""),
                    lim, round(lat, 6), round(lon, 6), "GitHub (sahsu/op-geofence)", raw_cat or cat,  # type: ignore[arg-type]
                ))
    except Exception:
        pass
    # 2. hotspots.jsonl.gz (全台高取締件數熱點路段)
    try:
        r2 = session.get(f"{base}/hotspots.jsonl.gz", verify=False, timeout=12)
        if r2.status_code == 200:
            for line in gzip.decompress(r2.content).decode("utf-8").splitlines():
                if not line.strip():
                    continue
                o = json.loads(line)
                lat, lon = parse_coord(o.get("lat")), parse_coord(o.get("lon"))
                if not valid_tw(lat, lon):
                    continue
                loc = clean(o.get("location") or o.get("road_ref") or o.get("hotspot_id"))
                dept = clean(o.get("dept") or "")
                city = norm_city(f"{dept} {loc}", lat, lon)
                peak = o.get("peak_per_day")
                latest = o.get("latest_count")
                detail = f"高取締熱點（峰值日均 {peak} 件，近期年開單 {latest} 件）" if peak else "高取締熱點路段"
                recs.append(Record(
                    "高取締熱點", city, extract_dist(loc), loc, "",
                    f"日均 {peak} 件" if peak else "高風險熱點",
                    round(lat, 6), round(lon, 6), "GitHub (sahsu/hotspots)", detail,  # type: ignore[arg-type]
                ))
    except Exception:
        pass
    return recs


def fetch_github_source(session: requests.Session, repo: str, url: str) -> List[Record]:
    try:
        r = session.get(url, verify=False, timeout=10)
        if r.status_code != 200:
            return []
        text = r.text.lstrip("\ufeff")
        rows = json.loads(text) if url.endswith(".json") else list(csv.DictReader(io.StringIO(text)))
        if isinstance(rows, dict):
            rows = next((v for v in rows.values() if isinstance(v, list)), [])
        recs: List[Record] = []
        for row in rows[:3000]:
            if not isinstance(row, dict):
                continue
            nr = {str(k).strip().lower(): clean(v) for k, v in row.items() if k}
            lat = parse_coord(next((v for k, v in nr.items() if k in ("lat", "latitude", "緯度", "y") and v), None))
            lon = parse_coord(next((v for k, v in nr.items() if k in ("lon", "lng", "longitude", "經度", "x") and v), None))
            if not valid_tw(lat, lon):
                continue
            loc = next((v for k, v in nr.items() if any(w in k for w in ("address", "location", "road", "地點", "地址", "路段")) and v), "") or f"GitHub ({lat:.5f},{lon:.5f})"
            cat = classify(f"{nr.get('type', '')} {nr.get('kind', '')} {loc}", "固定測速")
            city = norm_city(f"{nr.get('city', '')} {nr.get('cityname', '')} {nr.get('county', '')} {loc}", lat, lon)
            dist = extract_dist(loc, nr.get("district") or nr.get("regionname") or nr.get("region") or "")
            direc = next((v for k, v in nr.items() if any(w in k for w in ("dir", "方向")) and v), "")
            lim = next((v for k, v in nr.items() if any(w in k for w in ("limit", "speed", "速限")) and v), "")
            recs.append(Record(cat, city, dist, loc, direc, fmt_limit(lim, cat=cat), round(lat, 6), round(lon, 6), f"GitHub ({repo})"))  # type: ignore[arg-type]
        return recs
    except Exception:
        return []


def parse_single_pdf(pdf_path: Path, city_hint: str, doc_date: str) -> List[Dict[str, str]]:
    rows_out: List[Dict[str, str]] = []
    col_map: Optional[Dict[int, str]] = None
    last_dist = ""
    try:
        with pdfplumber.open(str(pdf_path)) as pdf:
            for pg in pdf.pages:
                tables = pg.extract_tables({"vertical_strategy": "lines", "horizontal_strategy": "lines"}) or pg.extract_tables() or []
                for tbl in tables:
                    for raw in tbl:
                        row = [clean(c) for c in (raw or [])]
                        non_empty = [c for c in row if c]
                        if not non_empty:
                            continue
                        if len(non_empty) == 1 and re.fullmatch(r"[\u4e00-\u9fff]{2,5}(?:區|鄉|鎮|市|分局)", non_empty[0]):
                            last_dist = non_empty[0]
                            continue
                        hdr: Dict[int, str] = {}
                        has_no = False
                        for i, c in enumerate(row):
                            if re.fullmatch(r"(編號|項次|序號|No\.?)", c):
                                has_no = True
                            elif len(c) <= 18:
                                if any(k in c for k in ("地點", "路段", "位置", "路口", "處所")):
                                    hdr[i] = "loc"
                                elif any(k in c for k in ("行政區", "分局", "鄉鎮", "轄區")):
                                    hdr[i] = "dist"
                                elif "方向" in c or "向別" in c:
                                    hdr[i] = "dir"
                                elif "速限" in c or "限速" in c:
                                    hdr[i] = "spd"
                        if "loc" in hdr.values() and (len(hdr) >= 2 or has_no or len(row) == 1):
                            col_map = hdr
                            continue
                        if not col_map:
                            continue
                        v = {f: (row[i] if i < len(row) else "") for i, f in col_map.items()}
                        loc = v.get("loc", "")
                        if len(loc) < 3 or any(b in loc for b in ("一覽表", "警察局", "取締地點", "設置地點", "合計", "總計", "備註")):
                            continue
                        dist = extract_dist(loc, v.get("dist", "")) or last_dist
                        if dist:
                            last_dist = dist
                        direc = v.get("dir", "")
                        if not direc:
                            m_d = re.search(r"[（(﹝]([^（）()﹝﹞]{1,12}(?:往|向|南下|北上|雙向)[^（）()﹝﹞]{0,8})[）)﹞]", loc)
                            if m_d:
                                direc = m_d.group(1)
                        rows_out.append({
                            "city": norm_city(f"{city_hint} {loc}"), "district": dist, "location": loc,
                            "direction": direc, "limit": fmt_limit(v.get("spd", ""), cat="流動測速"), "doc_date": doc_date,
                        })
    except Exception:
        pass
    return rows_out


def fetch_mobile_pdfs_cached(session: requests.Session, refresh_web: bool) -> List[Record]:
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    cache: Dict[str, List[Dict[str, str]]] = json.loads(PDF_CACHE_PATH.read_text("utf-8")) if PDF_CACHE_PATH.exists() else {}
    cache_dirty = False

    if refresh_web:
        # 併發快速檢查臺北市移動式專頁與新北市警政公告前 5 頁（每頁 60 筆 = 300 則最新公告）
        def grab_links(url: str) -> List[Tuple[str, str]]:
            try:
                r = session.get(url, verify=False, timeout=8)
                if r.status_code != 200:
                    return []
                r.encoding = r.apparent_encoding or "utf-8"
                soup = BeautifulSoup(r.text, "html.parser")
                out = []
                for a in soup.find_all("a", href=True):
                    txt = clean(a.get_text(" ", strip=True) or a.get("title"))
                    href = urljoin(r.url, a["href"].strip())
                    if ("cp-1084-" in href and TITLE_RE.search(txt) and not ("固定式" in txt and "移動式" not in txt and "非固定式" not in txt)) or ("Download.ashx" in href and "pdf" in (href + txt).lower()):
                        out.append((txt, href))
                return out
            except Exception:
                return []

        check_urls = [TAIPEI_MOBILE_PAGE] + [NTPC_BOARD.format(p=p) for p in range(1, 6)]
        with ThreadPoolExecutor(max_workers=6) as ex:
            for links in ex.map(grab_links, check_urls):
                for txt, u in links:
                    if "Download.ashx" in u:
                        try:
                            rp = session.get(u, verify=False, timeout=10)
                            if rp.status_code == 200 and rp.content.startswith(b"%PDF"):
                                sha = hashlib.sha256(rp.content).hexdigest()
                                if sha not in cache:
                                    d = PDF_DIR / "臺北市政府警察局"
                                    d.mkdir(parents=True, exist_ok=True)
                                    (d / f"latest_{sha[:8]}.pdf").write_bytes(rp.content)
                        except Exception:
                            pass

    # 讀取本機已歸檔之所有移動式相關 PDF（同機關僅取最新日期，並走 SHA-256 解析快取）
    pdf_files = [
        p for p in PDF_DIR.rglob("*.pdf")
        if not (any(k in p.name for k in ("固定式", "區間平均速率", "區間測速", "科技執法", "公告", "字第")) and "移動式" not in p.name and "非固定式" not in p.name)
    ]
    by_agency: Dict[str, List[Tuple[str, Path]]] = defaultdict(list)
    for p in pdf_files:
        m_date = re.match(r"(\d{8})_", p.name)
        by_agency[p.parent.name].append((m_date.group(1) if m_date else "00000000", p))

    latest_pdfs: List[Tuple[str, str, Path]] = []
    for ag, items in by_agency.items():
        items.sort(key=lambda x: x[0], reverse=True)
        top_date = items[0][0]
        for d, p in items:
            if d == top_date:
                latest_pdfs.append((ag, d, p))

    recs: List[Record] = []
    for ag, doc_date, p in latest_pdfs:
        sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if sha not in cache:
            cache[sha] = parse_single_pdf(p, ag, doc_date)
            cache_dirty = True
        for row in cache[sha]:
            recs.append(Record(
                "流動測速", row["city"], row["district"], row["location"],
                row["direction"], row["limit"], None, None, "縣市警局公告 PDF",
                "移動式測速照相", row.get("doc_date", doc_date),
            ))

    if cache_dirty:
        PDF_CACHE_PATH.write_text(json.dumps(cache, ensure_ascii=False), encoding="utf-8")
    return recs


def load_noise_cameras() -> List[Record]:
    if not NOISE_MANUAL_PATH.exists():
        return []
    recs: List[Record] = []
    for it in json.loads(NOISE_MANUAL_PATH.read_text("utf-8")).get("cameras") or []:
        loc = clean(it.get("location"))
        if not loc:
            continue
        lat, lon = parse_coord(it.get("latitude")), parse_coord(it.get("longitude"))
        ok = valid_tw(lat, lon)
        recs.append(Record(
            "聲音照相", norm_city(f"{it.get('city', '')} {it.get('agency', '')} {loc}", lat if ok else None, lon if ok else None),
            clean(it.get("district")), loc, clean(it.get("direction")),
            fmt_limit(clean(it.get("speed_limit")), it.get("noise_limit_db"), "聲音照相"),
            round(lat, 6) if ok else None, round(lon, 6) if ok else None,  # type: ignore[arg-type]
            "環保局公告＋WGS84編碼", clean(it.get("enforcement_type")) or "固定式聲音照相",
            clean(it.get("doc_date")),
        ))
    return recs


# =========================
# 雙階段去重（同類別去重 ＋ 跨類別 30m 複合點位合併）
# =========================
def score_rec(r: Record) -> int:
    s = (10 if valid_tw(r.lat, r.lon) else 0) + (4 if r.limit_std else 0) + (3 if r.direction else 0) + (2 if r.district else 0)
    s += 5 if (r.location and not r.location.startswith(("OSM", "GitHub"))) else 0
    s += 4 if any(k in r.source for k in ("警政署", "交通部", "縣市警局", "環保局")) else 0
    return s


def norm_road(loc: str) -> str:
    s = re.sub(r"[（(﹝\[][^）)﹞\]]*[）)﹞\]]", "", loc)
    return re.sub(r"[\s\-_、,，.。/「」﹝﹞（）()]+", "", s).replace("台", "臺")


def merge_pair(a: Record, b: Record, composite: bool = False) -> Record:
    if score_rec(b) > score_rec(a):
        a, b = b, a
    srcs = list(dict.fromkeys(p.strip() for p in f"{a.source} / {b.source}".split(" / ") if p.strip()))
    cats = list(dict.fromkeys(a.all_categories + b.all_categories)) if composite else a.all_categories
    details = list(dict.fromkeys(p.strip() for p in [a.enforcement_detail, b.enforcement_detail] if p.strip()))
    return Record(
        a.category, a.city if a.city != "未分類" else b.city, a.district or b.district,
        a.location if not a.location.startswith(("OSM", "GitHub")) else (b.location or a.location),
        a.direction or b.direction, a.limit_std or b.limit_std,
        a.lat if a.lat is not None else b.lat, a.lon if a.lon is not None else b.lon,
        " / ".join(srcs[:3]), "；".join(details[:2]), max(a.doc_date, b.doc_date), cats,
    )


def deduplicate_all(raw: List[Record]) -> Tuple[List[Record], int]:
    # 階段 1：同類別 30m 空間 ＋ 括號正規化文字去重
    stage1: List[Record] = []
    by_cat: Dict[str, List[Record]] = defaultdict(list)
    for r in raw:
        by_cat[r.category].append(r)

    gsize = 0.0005
    for cat, items in by_cat.items():
        items.sort(key=score_rec, reverse=True)
        kept: List[Record] = []
        sgrid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        tidx: Dict[str, List[int]] = defaultdict(list)
        for rec in items:
            hit: Optional[int] = None
            if valid_tw(rec.lat, rec.lon):
                gx, gy = int(rec.lat / gsize), int(rec.lon / gsize)  # type: ignore[operator]
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        for i in sgrid.get((gx + dx, gy + dy), []):
                            c = kept[i]
                            if valid_tw(c.lat, c.lon) and haversine_m(rec.lat, rec.lon, c.lat, c.lon) < 30.0:  # type: ignore[arg-type]
                                hit = i
                                break
                        if hit is not None:
                            break
                    if hit is not None:
                        break
            if hit is None:
                nk = norm_road(rec.location)
                if len(nk) >= 3 and not nk.startswith(("OSM", "GitHub")):
                    for i in tidx.get(f"{rec.city}|{nk[:4]}", []):
                        c = kept[i]
                        if (nk == norm_road(c.location) or SequenceMatcher(None, nk, norm_road(c.location)).ratio() >= 0.86) and not (rec.direction and c.direction and rec.direction != c.direction):
                            hit = i
                            break
            if hit is not None:
                kept[hit] = merge_pair(kept[hit], rec, composite=False)
            else:
                idx = len(kept)
                kept.append(rec)
                if valid_tw(rec.lat, rec.lon):
                    sgrid[(int(rec.lat / gsize), int(rec.lon / gsize))].append(idx)  # type: ignore[operator]
                nk = norm_road(rec.location)
                if len(nk) >= 3:
                    tidx[f"{rec.city}|{nk[:4]}"].append(idx)
        stage1.extend(kept)

    # 階段 2：跨類別 30m 空間複合合併（避免同路口固定測速＋科技執法重複播報）
    stage1.sort(key=score_rec, reverse=True)
    final: List[Record] = []
    cgrid: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    merged_cross = 0
    for rec in stage1:
        hit = None
        if valid_tw(rec.lat, rec.lon):
            gx, gy = int(rec.lat / gsize), int(rec.lon / gsize)  # type: ignore[operator]
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    for i in cgrid.get((gx + dx, gy + dy), []):
                        c = final[i]
                        if c.category != rec.category and valid_tw(c.lat, c.lon) and haversine_m(rec.lat, rec.lon, c.lat, c.lon) < 30.0:  # type: ignore[arg-type]
                            hit = i
                            break
                    if hit is not None:
                        break
                if hit is not None:
                    break
        if hit is not None:
            final[hit] = merge_pair(final[hit], rec, composite=True)
            merged_cross += 1
        else:
            idx = len(final)
            final.append(rec)
            if valid_tw(rec.lat, rec.lon):
                cgrid[(int(rec.lat / gsize), int(rec.lon / gsize))].append(idx)  # type: ignore[operator]
    return final, merged_cross


# =========================
# 統一輸出（Master JSON/MD + 相容檔）
# =========================
def export_all(records: List[Record], raw_counts: Dict[str, int], merged_cross: int, elapsed: float) -> None:
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    now = datetime.now(TZ_TW)
    now_str, now_iso = now.strftime("%Y-%m-%d %H:%M:%S %z"), now.isoformat(timespec="seconds")
    total = len(records)
    with_gps = sum(1 for r in records if valid_tw(r.lat, r.lon))
    comp_cnt = sum(1 for r in records if len(r.all_categories) > 1)

    cat_counts = {c: 0 for c in CATEGORIES}
    city_counts: Dict[str, Dict[str, int]] = defaultdict(lambda: {c: 0 for c in CATEGORIES})
    grouped: Dict[str, Dict[str, List[Record]]] = defaultdict(lambda: defaultdict(list))
    cams_json: List[Dict[str, Any]] = []

    for r in records:
        cat_counts[r.category] = cat_counts.get(r.category, 0) + 1
        city_counts[r.city][r.category] += 1
        grouped[r.city][r.category].append(r)

        all_types = [CAT_TO_KEY.get(c, "fixed") for c in r.all_categories]
        m_s = re.search(r"(\d{2,3})", r.limit_std)
        spd = int(m_s.group(1)) if (m_s and 20 <= int(m_s.group(1)) <= 120) else None
        m_db = re.search(r"(\d{2,3})\s*(?:dB|分貝)", r.limit_std, re.I)
        db = int(m_db.group(1)) if m_db else (86 if ("聲音照相" in r.all_categories and (spd or 50) <= 50) else (90 if "聲音照相" in r.all_categories else None))
        cid = hashlib.sha1(f"{all_types[0]}|{r.city}|{norm_road(r.location)}|{r.direction}".encode()).hexdigest()[:12]
        cams_json.append({
            "id": cid, "camera_type": all_types[0], "all_types": all_types,
            "is_composite": len(all_types) > 1, "category_zh": "＋".join(r.all_categories),
            "city": r.city, "district": r.district, "location": r.location, "direction": r.direction,
            "limit_std": r.limit_std, "speed_limit_kmh": spd, "noise_limit_db": db,
            "enforcement_type": r.enforcement_detail or "＋".join(r.all_categories),
            "latitude": r.lat, "longitude": r.lon, "doc_date": r.doc_date, "source": r.source,
        })

    payload = {
        "schema_version": "3.2", "updated_at": now_iso,
        "update_schedule": "Every Monday & Thursday 03:00 Asia/Taipei (GitHub Actions)",
        "total_count": total, "with_gps_count": with_gps, "composite_count": comp_cnt,
        "counts_by_type": {CAT_TO_KEY[c]: cat_counts[c] for c in CATEGORIES},
        "pipeline_raw_counts": raw_counts, "cameras": cams_json,
    }
    json_str = json.dumps(payload, ensure_ascii=False, indent=2)
    OUT_MASTER_JSON.write_text(json_str, encoding="utf-8")
    OUT_COMPAT_ALL_JSON.write_text(json_str, encoding="utf-8")

    order = {c: i for i, c in enumerate(CITIES)}
    sorted_cities = sorted(grouped.keys(), key=lambda c: (order.get(c, 99), c))
    md = [
        "# 台灣全區執法點位大彙整總表（固定測速／流動測速／科技執法／區間測速／聲音照相）", "",
        "## 總覽儀表板", "",
        f"- **資料彙整時間**：{now_str}（本次執行耗時：**{elapsed:.2f} 秒**）",
        f"- **全台唯一執法點位總數**：**{total} 筆**（含 GPS 座標：{with_gps} 筆；跨類別複合執法路口：{comp_cnt} 處，已合併 {merged_cross} 筆重疊）",
        "", "| 執法類別 | 唯一點位數 | 占比 |", "| :--- | ---: | ---: |",
    ] + [f"| {c} | {cat_counts[c]} | {(cat_counts[c] / total * 100 if total else 0):.1f}% |" for c in CATEGORIES] + [
        "", "| 縣市 | 固定測速 | 流動測速 | 科技執法 | 區間測速 | 聲音照相 | 高取締熱點 | 合計 |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ] + [
        f"| {ct} | {city_counts[ct]['固定測速']} | {city_counts[ct]['流動測速']} | {city_counts[ct]['科技執法']} | {city_counts[ct]['區間測速']} | {city_counts[ct]['聲音照相']} | {city_counts[ct]['高取締熱點']} | {sum(city_counts[ct].values())} |"
        for ct in sorted_cities
    ] + ["", "---", ""]

    for ct in sorted_cities:
        md.extend([f"## {ct}（共 {sum(city_counts[ct].values())} 筆）", ""])
        for cat in CATEGORIES:
            items = grouped[ct].get(cat)
            if not items:
                continue
            md.extend([
                f"### {ct} - {cat}（共 {len(items)} 筆）", "",
                "| 執法類別 | 縣市 | 行政區 | 設置地點/路段 | 拍攝方向 | 速限/分貝標準 | 緯度(Lat) | 經度(Lon) | 資料來源 |",
                "| :---: | :---: | :--- | :--- | :--- | :---: | :---: | :---: | :--- |",
            ])
            for r in items:
                lat_s = f"{r.lat:.6f}" if valid_tw(r.lat, r.lon) else "-"
                lon_s = f"[{r.lon:.6f}](https://www.google.com/maps/search/?api=1&query={r.lat:.6f},{r.lon:.6f})" if valid_tw(r.lat, r.lon) else "-"
                md.append(f"| {esc_md('＋'.join(r.all_categories))} | {esc_md(r.city)} | {esc_md(r.district)} | {esc_md(r.location)} | {esc_md(r.direction)} | {esc_md(r.limit_std)} | {lat_s} | {lon_s} | {esc_md(r.source)} |")
            md.append("")
    OUT_MASTER_MD.write_text("\n".join(md), encoding="utf-8")

    # 同步輸出移動式相容 MD
    mob = [r for r in records if r.category == "流動測速"]
    mob_lines = [f"# 台灣各縣市「移動式測速照相」總表（共 {len(mob)} 筆，更新：{now_str}）", "", "| 縣市 | 行政區/分局 | 設置地點/路段 | 取締方向 | 速限 | 公文日期 |", "| :--- | :--- | :--- | :--- | :---: | :---: |"]
    mob_lines.extend(f"| {esc_md(r.city)} | {esc_md(r.district)} | {esc_md(r.location)} | {esc_md(r.direction)} | {esc_md(r.limit_std)} | {esc_md(r.doc_date)} |" for r in mob)
    OUT_COMPAT_MOB_MD.write_text("\n".join(mob_lines), encoding="utf-8")


def main() -> None:
    t0 = time.perf_counter()
    ap = argparse.ArgumentParser(description="台灣全區測速與科技執法高效併發挖掘引擎")
    ap.add_argument("--skip-web-pdf", action="store_true", help="僅使用本機已歸檔 PDF（跳過公告頁掃描）")
    ap.add_argument("--skip-osm", action="store_true", help="跳過 OSM Overpass 查詢")
    args = ap.parse_args()

    session = make_session()
    raw_counts: Dict[str, int] = {}
    all_raw: List[Record] = []

    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = {
            ex.submit(fetch_npa_fixed, session): "警政署 Dataset 7320",
            ex.submit(fetch_motc_tech, session): "交通部 Digiroad API",
            ex.submit(fetch_mobile_pdfs_cached, session, not args.skip_web_pdf): "縣市移動式 PDF（含快取）",
            ex.submit(load_noise_cameras): "聲音照相（WGS84編碼）",
            ex.submit(fetch_sahsu_geofence, session): "GitHub (sahsu/op-geofence + hotspots)",
        }
        if not args.skip_osm:
            futs[ex.submit(fetch_osm_overpass, session)] = "OpenStreetMap Overpass"
        for repo, u in GITHUB_RAW_SOURCES:
            futs[ex.submit(fetch_github_source, session, repo, u)] = f"GitHub ({repo})"

        for fut in as_completed(futs):
            name = futs[fut]
            try:
                res = fut.result()
            except Exception:
                res = []
            raw_counts[name] = raw_counts.get(name, 0) + len(res)
            all_raw.extend(res)
            print(f"  [OK] {name}: {len(res)} 筆")

    deduped, merged_cross = deduplicate_all(all_raw)
    elapsed = time.perf_counter() - t0
    export_all(deduped, raw_counts, merged_cross, elapsed)
    print(f"\n[DONE] 總耗時 {elapsed:.2f} 秒 | 原始 {len(all_raw)} 筆 -> 去重後 {len(deduped)} 筆（跨類別複合合併 {merged_cross} 筆）")


if __name__ == "__main__":
    main()
