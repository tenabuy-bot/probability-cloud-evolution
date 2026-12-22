# GitHub · Zenodo · ORCID · Lean 4 终版上传与绑定实操清单（`v1.0.0`）

本清单专为最终定版（Final Archival Release `v1.0.0`）设计，无论你通过 **DeepSeek harness** 自动推送，还是手动发布，只需完成以下 **4 步**，即可让四大平台自动联动闭环。

---

## 第一步：填入你的 3 项真实身份标识（全局替换，耗时 1 分钟）

在上传前，将以下 3 处标准占位符替换为你已注册的真实信息（涉及文件：`README.md`、`CITATION.cff`、`.zenodo.json`、`paper/Theory_of_Probability_Cloud_Evolution_v1.0_EN.tex`、`paper/概率云演化论_学术预印本定版_v1.0_ZH.md`）：

| 占位符 | 替换为 | 说明 |
|---|---|---|
| `0009-0003-1484-4984` | 你的真实 16 位 ORCID（如 `0009-000X-XXXX-XXXX`） | Zenodo 解析 `.zenodo.json` 与 `CITATION.cff` 后会自动关联你的 ORCID 档案 |
| `tenabuy-bot/probability-cloud-evolution` | 你的真实 GitHub 仓库路径 | 让 CI 徽章与源码链接指向真实仓库 |
| `10.5281/zenodo.24454845` | *(第二步由 Zenodo 签发 DOI 后再回填，或填写你此前版本已拿到的 **Concept DOI**)* | 若是给已有 Zenodo 记录发新版本，直接填旧记录的 **Concept DOI** 即可自动挂接为最新定版！ |

---

## 第二步：推送到 GitHub 并触发 Lean 4 云端绿标（CI）

把 `Academic_Release_v1.0_GitHub_Zenodo_ORCID_Lean4/` 目录内的全部文件同步到你的 GitHub 仓库根路径：

```bash
git add .
git commit -m "Release v1.0.0: Final Archival Academic Preprints (EN/ZH) + 80/80 Lean 4 Verified Proofs"
git push origin main
```

1. 推送后，打开 GitHub 仓库的 **Actions** 页签，`.github/workflows/lean_ci.yml` 会自动拉取官方 `mathlib4 v4.14.0` 预编译缓存、编译全部 9 个 `.lean` 模块，并对全部 **80 条定理**运行 `#print axioms` 审计（若出现任何 `sorryAx` 或自定义 `axiom` 会自动报错）。
2. 待 Actions 显示绿色对勾 `PASS (80/80)` 后，在 GitHub 创建正式 Release：
   - Tag: `v1.0.0`
   - Title: `v1.0.0 — Final Archival Academic Release (EN/ZH Preprints + 80/80 Lean 4 Proofs)`
   - 附件（Release Assets）可直接附加 `paper/Theory_of_Probability_Cloud_Evolution_v1.0_EN.pdf` 与 `paper/概率云演化论_学术预印本定版_v1.0_ZH.pdf`。

---

## 第三步：Zenodo 归档并生成最终定版永久 DOI

有两种方式（任选其一，推荐 **方式 A** 与已有 Zenodo 记录衔接）：

- **方式 A（在已有 Zenodo 记录上发布 `New Version` · 最适合你已有旧版本）**：
  1. 登录 Zenodo，打开你之前通过 DeepSeek harness 上传的旧版记录，点击右上角 **`New version`**；
  2. 上传本发布包的核心学术文件：
     - `paper/Theory_of_Probability_Cloud_Evolution_v1.0_EN.pdf`（主英文学术预印本，设为首选预览）
     - `paper/Theory_of_Probability_Cloud_Evolution_v1.0_EN.tex`（LaTeX 源码）
     - `paper/概率云演化论_学术预印本定版_v1.0_ZH.pdf`（中文完整学术预印本）
     - `audit/lean4_axiom_audit_80_theorems.log` 与 `audit/theorem_to_lean4_map.csv`（80 条机检铁证）
     - `lean/ProbabilityCloudStrict/` 打包源码包（或直接关联 GitHub Release 压缩包）
  3. 核对 Version 为 `1.0.0`，Metadata 直接对照 `.zenodo.json` 更新标题、摘要、关键词与 ORCID，点击 **`Publish`** 签发定版 DOI！
- **方式 B（GitHub → Zenodo 自动同步）**：
  1. 在 Zenodo `Settings → GitHub` 中开启本仓库开关；
  2. GitHub 上点发布 `v1.0.0` Release 时，Zenodo 会自动读取仓库根目录的 `.zenodo.json` 和 `CITATION.cff` 抓取全套代码与论文并自动签发永久 DOI。

---

## 第四步：ORCID 学术成果永久挂载

1. 登录 [ORCID.org](https://orcid.org/)，在 **Works（著作） → Add → Search & Link → DataCite** 中授权连接 DataCite（一次授权，终身自动同步所有 Zenodo DOI）。
2. 只要 Zenodo 记录的 Creators 里填入了你的真实 ORCID，通常 10–30 分钟内 DataCite 就会把本定版论文连同永久 DOI 自动推送到你的 ORCID 学术履历中；也可以点击 **Add → Add DOI** 输入 Zenodo 签发的 `10.5281/zenodo.24454845` 秒级手动入库。
3. 最后把 Zenodo 签发的最终 DOI 回填到 GitHub 仓库的 `README.md` 与 `CITATION.cff` 中，形成 **GitHub ↔ Zenodo ↔ ORCID ↔ Lean 4** 永久互证闭环！
