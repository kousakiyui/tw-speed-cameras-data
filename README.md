# 台灣移動式測速照相資料爬蟲與 App 自動更新管線

自動爬取台灣各縣市「移動式／非固定式測速照相」官方公告 PDF，去重解析後同步產出：
- **`mobile_speed_camera_pdfs/all_mobile_speed_cameras.md`**：排版乾淨的 Markdown 總表（依管轄機關分組）
- **`mobile_speed_camera_pdfs/all_mobile_speed_cameras.json`**：專為測速照相 App 設計的結構化 JSON

## 資料來源涵蓋

1. **新北市交通警察大隊「警政公告」**：每頁 60 筆，預設翻查前 15 頁（900 則跨縣市轉載公文，自動擷取臺中市、新竹市、基隆市、高雄市等各縣市公告）。
2. **新北市交通警察大隊「科技執法宣導專區」**：直連抓取新北市移動式科學儀器執法設備設置地點。
3. **臺北市交通警察大隊「移動式測速照相地點專頁」**：直連抓取臺北市最新移動式測速照相執法地點一覽表。
4. **臺北市交通警察大隊「電子公告欄」**：預設翻查前 15 頁跨縣市公文轉載。

## 本機執行

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python fetch_and_export_md.py
```

可透過參數調整翻頁深度：

```bash
.venv/bin/python fetch_and_export_md.py --ntpc-pages 20 --taipei-pages 15
```

## GitHub Actions 定時自動更新（供 App 免費抓取）

專案已內建 `.github/workflows/update-speed-cameras.yml`，推上 GitHub 後會自動啟用：
- **每週一台灣時間 10:00（02:00 UTC）** 自動執行爬蟲並 commit 最新資料。
- 亦可在 GitHub Repository 的 **Actions** 頁籤手動點選 **Run workflow** 立即更新。

### App 抓取網址（GitHub Raw URL）

將本專案推上你的 GitHub（例如 `https://github.com/<你的帳號>/<Repo名稱>`）後，你的測速照相 App 可直接用 HTTP GET 抓取最新資料：

- **JSON（推薦給 App 直接解析）**：
  ```
  https://raw.githubusercontent.com/<你的帳號>/<Repo名稱>/main/mobile_speed_camera_pdfs/all_mobile_speed_cameras.json
  ```
- **Markdown 總表**：
  ```
  https://raw.githubusercontent.com/<你的帳號>/<Repo名稱>/main/mobile_speed_camera_pdfs/all_mobile_speed_cameras.md
  ```

### JSON 資料結構範例

```json
{
  "schema_version": "1.0",
  "updated_at": "2026-12-11T19:25:00+08:00",
  "agency_count": 6,
  "total_count": 1000,
  "agencies": [
    {
      "name": "臺北市政府警察局",
      "count": 120,
      "latest_doc_date": "20261110"
    }
  ],
  "cameras": [
    {
      "id": "a1b2c3d4e5f6",
      "agency": "臺中市政府警察局",
      "district": "第一分局",
      "location": "臺灣大道二段近中興街口(機/慢車道限速40公里)",
      "direction": "雙向",
      "speed_limit": "60/40",
      "speed_limit_kmh": 60,
      "enforcement_type": "移動式測速照相",
      "doc_date": "20261007"
    }
  ]
}
```
