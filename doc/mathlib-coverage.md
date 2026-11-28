# mathlib 覆蓋率表

這張表追蹤「mathlib 的數學內容被 rulean 驗證」的程度（見
[roadmap.md](roadmap.md) 的「通往 mathlib」一節）。

狀態說明：

| 狀態 | 意義 |
| --- | --- |
| ⬜ | 未移植 |
| 🟡 | 部分移植（證明可用，但與 mathlib 原文有出入） |
| ✅ | 已移植並由 rulean 的 kernel 檢查 |
| 📐 | 已移植，且證明項可由獨立檢查器交叉驗證 |

## 核心庫（`Std` 等價）

| mathlib 模組 | rulean 位置 | 狀態 | 備註 |
| --- | --- | --- | --- |
| `Init.Data.List.Basic` | `examples/natlib.lean`、`src/prelude.lean`（`List`） | 🟡 | 只有型別與最少的引理；`map`/`foldl`/`append` 的定理集待 v23–v26 |
| `Init.Data.Nat.Basic` | `examples/natlib.lean` | ✅ | 算術律以有序改寫自動證出（`Nat.add_*` 已進 prelude） |
| `Init.Data.Int.Basic` | `examples/quotient.lean` | ✅ | 以商建構整數；加法/負號的定律已證出 |
| `Init.Data.Fin.Basic` | — | ⬜ | v26 |
| `Init.Data.Vector.Basic` | — | ⬜ | v26 |
| `Init.Data.Prod` / `Sigma` | — | ⬜ | v26 |
| `Init.Logic` | `src/prelude.lean` | 🟡 | Church 編碼的 `And`/`Or`/`Not`/`Exists`/`Iff`；`Decidable` 待 v24 |

## 數學內容（`Mathlib`）

| mathlib 模組 | rulean 位置 | 狀態 | 備註 |
| --- | --- | --- | --- |
| `Mathlib.Algebra.Group.Basic` | `examples/group.lean` | 🟡 | 目前用 `section` 變數；改用 typeclass 是 v28 |
| `Mathlib.Algebra.Ring.Basic` | `examples/ring.lean` | 🟡 | 同上 |
| `Mathlib.Algebra.Order.Field.Basic` | — | ⬜ | v27–v28 |
| `Mathlib.Order.Basic` | — | ⬜ | v27 |
| `Mathlib.Data.Set.Basic` | — | ⬜ | v29 |
| `Mathlib.Data.Fintype.Basic` | — | ⬜ | v29 |
| `Mathlib.Analysis.SpecialFunctions.*` | — | ⬜ | v30（`Real` 為公理化的完备有序域） |
| `Mathlib.Topology.*` | — | ⬜ | v30 |
| `Mathlib.Analysis.InnerProductSpace.*` | `examples/pythagoras.lean` | 🟡 | 內積空間的代數部分已證出；拓撲/分析待 v30 |
| `Mathlib.Analysis.Calculus.*` | `examples/ftc.lean` | 🟡 | 假設為公理；v30 逐步降級 |
| `Mathlib.Analysis.Complex.*` | `examples/fta.lean` | 🟡 | 同上 |
| `Mathlib.LinearAlgebra.*` | — | ⬜ | v28 之後 |

## 稽核

| 項目 | 狀態 | 備註 |
| --- | --- | --- |
| 每個定理的公理依賴可稽核 | ⬜ | v31 |
| 證明項可匯出 | ⬜ | v31 |
| 獨立的第二檢查器 | ⬜ | v31 |
| 匯出的項被第二檢查器接受 | ⬜ | v31 |
