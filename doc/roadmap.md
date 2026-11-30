# 已知限制與後續工作

本文件列出 `rulean` 目前**沒有**實作的東西，以及若要把它推成真正的
mathlib 級系統，需要依序補上什麼。

## 目前的限制

### 型別系統

| 缺什麼 | 影響 |
| --- | --- |
| `Nat` 的 recursor | ✅ 已完成（`Nat.rec` / `Nat.recType`，且會在符號性後繼 `Nat.succ k` 上歸約）；`Nat` 仍不是真正的歸納型別（沒有建構子常數） |
| 宇宙多態 | recursor 分成 `Name.rec`（`Prop`）與 `Name.recType`（`Type`）兩個，而不是單一多態的 `Name.rec` |
| 隱含參數 / 推論變數 | ✅ 已完成（見里程碑 2） |
| typeclass / instance 搜尋 | ✅ 已完成（見里程碑 v21）；但 class 參數必須是隱含參數，且無 instance 優先序 |
| quotient type | ✅ 已完成 kernel 與 `Int`（見里程碑 3）；`Rat`、`Real`（Cauchy 序列取商）、多項式環仍待建 |
| 宇宙多態 | 只能用固定 `Type` / `Type n` |
| `Prop` 上的 proof irrelevance、function extensionality、quotient soundness | 只能以公理形式另外宣告 |
| heterogeneous equality（`HEq`） | 只能處理同型等式 |

### 邏輯與 tactic

| 缺什麼 | 影響 |
| --- | --- |
| `apply` / `have` / `calc` / `induction` / `cases` / `simp` / `intro` | ✅ 已完成 |
| `ring` / `linarith` / `field_simp` / `norm_num` | 多項式與不等式正規化要手寫 |
| `contradiction` / `by_contra` / `discriminate` | 反證與建構子衝突要手寫 `classical`、`Not` 與 no-confusion 證明 |

### 語法

* 沒有版面（layout）語意：命令以行末或關鍵字結尾，縮排不影響解析。
* `let` 必須寫成 `let x := e; body`。
* `structure` 的欄位以 `{ … }` 括住並用逗號分隔。
* `+ - * / ^` 固定為 `Nat` 運算，沒有 overloaded notation。

### 分析

* `Real`、`Complex`、`deriv`、`integral` 皆是公理，沒有從零建構的實數／複數。
* 沒有極限、連續、緊緻性、測度論。

## 後續工作（建議順序）

1. ~~**歸納型別 + recursor**~~ ✅ 已完成
   kernel 已支援 `Value::Induct` / `Value::Ctor` 與 `Inductive` / `Constructor` /
   `Recursor` 三種常數種類；`inductive` 指令會產生**可定義化計算**的 recursor
   （`Name.rec` 進入 `Prop`、`Name.recType` 進入 `Type`）；`structure` 已改為
   「單建構子的歸納型別」，因此投影是定義（`rfl` 可證），且支援依賴欄位；
   `match` 會編譯成 recursor 應用。
   尚未完成：陽性檢查、索引歸納型別、依賴比對、`Nat` 的 recursor。
2. **隱含參數 + typeclass** — 隱含參數 ✅ 已完成；typeclass 尚未實作
   已完成：`Term::Pi` / `Value::Pi` 帶隱含旗標；elaborator 有 metavariable 表
   與 unification（conv 時指派、occurs check、zonk）；隱含參數在應用位置自動
   插入並求解；`_` 洞；`apply` tactic；term 層級的型別檢查器
   （`check_core_term`）確保任何宣告進入環境前都通過 kernel 檢查。
   尚未完成：typeclass / instance 搜尋（需要 instance 登錄表 + 依目標型別
   搜尋與 backtracking）、命名參數（`(α := T)`）、`rw` 對隱含參數引理的
   高階匹配。
3. **quotient type** ✅ 已完成
   kernel 內建 `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind`（定義化歸約）與
   `Quot.sound` 公理；`examples/quotient.lean` 用它建構了整數（自然數對的
   商）並以 `Quot.lift` 定義了可計算的 negation。
   尚未完成：以 quotient 建構 `Rat`（有理數）與 `Real`（實數）的函式庫；
   `Int` 的運算與律已完成（見里程碑 v20）。
   阻塞點已排除：curried 二元 lift 已完成——prelude 內建 `Quot.lift₂`
   （以 `Quot.lift` + `Quot.ind` 組合而成的高階證明項，商上二元函數的
   well-definedness 機制；reflexivity 作為顯式參數），
   `examples/quotient.lean` 已用它定義整數加法並證明 well-definedness。
   另：`Nat` 的算術函式庫已從 `Nat.rec` + 定義方程起步
   （`examples/natlib.lean` 已證出 `add_zero` / `add_assoc` / `add_succ` /
   `add_comm` / `mul_zero` / `mul_succ` / `mul_comm` / `add_left_comm` /
   `add4_swap`——四項和的重排，商上 well-definedness 的關鍵引理；
   其中 AC 定律亦已收入 prelude，命名為 `Nat.add_*`）。
4. **戰術擴充**：`apply` ✅、`have` ✅、`induction` / `cases` ✅（編譯成
   recursor，含歸納假設；內建 `Nat` 也支援）、`simp` ✅、`calc` ✅（等式鏈 +
   `congrArg`）、**有序改寫** ✅（simp 對 permutative 規則——兩端在變數改名後
   相同的規則，如交換律——採用項序：只在重寫後目標嚴格變小時接受，並逐個
   出現位置嘗試；AC 重排全自動，`examples/natlib.lean` 的證明已縮短為每個
   歸納分支一行 `simp`）；尚缺：`ring`、`linarith`。
5. **從零建構分析**：極限與連續、`Real` 的完备性、導數、Riemann 積分，然後
   `examples/ftc.lean` 中的 `FTC_part1` 與 `deriv_sub_eq_zero_constant` 就能
   從公理降級為定理。
   前提：`Real` 需要 quotient（建構 Cauchy 序列的商）與完备性公理。
6. **從零建構複分析**：整函數、Cauchy 積分定理、Liouville 定理，然後
   `examples/fta.lean` 中的 `liouville` 與 `poly_inv_*` 也能降級為定理。
7. **效能**：快取正規化結果、`opaque` 宣告、heartbeat 限制、平行化。

## 通往 mathlib：總目標、驗收標準與兩條路線

**總目標**：讓 rulean 能夠「正確驗證 mathlib」。

「驗證 mathlib」有兩種意思，必須分開談，兩者的工作量差一個數量級：

* **(A) 驗證 mathlib 的數學內容**：在 rulean 裡重建一個 mathlib 等價的核心
  函式庫（`Std` + `Mathlib` 的一個子集），把 mathlib 的定理**移植**進來，
  由 rulean 的 kernel 檢查。數學內容確實被 rulean 驗證 ✓，但被檢查的原始碼
  是移植版本，不是 Lean 4 原始碼。
  → **這是接下來的主線（v23–v31）：可行、有價、每一步都有可驗證的產出。**
* **(B) 直接 typecheck Lean 4 mathlib 的原始碼**：需要一個 Lean 4 前端
  （`macro`/`macro_rules`、`notation`/`infix`、`syntax`、`elab`、`attribute`、
  `deriving`、`mutual`/`partial`/`unsafe`、module/`import` 系統）**加上**
  `Init`/`Std` 的重寫與移植。這是數年量級的工作。
  → **排在 (A) 之後**；只有在 kernel 與函式庫基礎穩固、且已證明 rulean 值得
  複刻 Lean 4 的投資之後才啟動（v32+）。

**「正確」的驗收標準**（本計畫以此為完成定義）：

1. 每個移植檔案都由 rulean 的 kernel（`src/core.rs`）逐項檢查 ✓；
2. 每個定理依賴的公理可稽核（`#print axioms` 類似的功能），只允許明列的
   公理（`classical`、`Quot.sound`、`propext`（若加入））✓；
3. 證明項可匯出，並由**獨立的第二個檢查器**重新檢查（交叉驗證 kernel）✓；
4. mathlib 原始檔與 rulean 移植檔之間有對照清單（覆蓋率表，見
   `doc/mathlib-coverage.md`）✓。

### 主線 (A) 的階段劃分

| 階段 | 里程碑 | 產出 | 為何 mathlib 需要它 |
| --- | --- | --- | --- |
| I. 語言地基 | v23–v25 | 遞迴定義、模式匹配、`intro`、Nat 序與 `Fin` | 任何函式庫都要能定義遞迴函式、寫 pattern match、做基本的序推理 |
| II. 核心庫 | v26–v27 | 決策程序型 tactic、`List`/`Order` 等價於 `Std` 的基礎庫 | mathlib 的每一個檔案都建立在這些之上 |
| III. 數學內容 | v28–v30 | 代數、集合/有限型、分析的移植檔案 | 這就是「驗證 mathlib 的數學內容」本身 |
| IV. 稽核 | v31 | 公理稽核、term 匯出、獨立檢查器、覆蓋率表 | 讓「正確驗證」可被外部檢查，而不只是自我宣稱 |

### 各階段的關鍵風險

* **移植成本**：mathlib 的證明大量使用 `omega`/`linarith`/`ring`/`simp`
  的自動化與 `calc`/`obtain`/`rcases` 的組合子。rulean 目前只有 `simp`、
  `rw`、`calc`、`induction`、`exact`；自動化不足會讓「移植」退化成
  「重寫證明」。→ v25 的 tactic 投資是槓桿最大的地方。
* **真實性**：mathlib 的 `Real` 是從 Cauchy 序列的商建構的（數千行）。
  rulean 應把 `Real` 當作**公理化的完备有序域**（如 `examples/ftc.lean`
  現況），並在文件中明確標示這是假設，而非「從零建構實數」。
  → 因此「mathlib 的分析部分」永遠是「在一個更強的公理基礎上」✓，誠實聲明
  要寫清楚。
* **(B) 路線的誘惑**：不要因為 (B) 才叫「mathlib」就去追 Lean 4 前端。
  先做 (A)——它是可控的，而且 (A) 的成果（kernel + 函式庫 + 稽核）本身就是
  有價值的交付物。

## 里程碑（依序）

1. ~~**v18：有序改寫**~~ ✅ 已完成——simp 對可交換律等 permutative 規則加入
   項序，AC 重排全自動；natlib 的證明大幅縮短。
   已知限制：項序不是 substitution-stable 的 reduction order，因此
   {assoc + gated 交換律} 在**複合原子**（如 `Pair.fst` 應用）上可能震盪；
   simp 已有循環偵測（重訪目標即停止），但此類目標可能停在非典範形式，
   需以 `calc` 明寫（見 `examples/quotient.lean` 的 `intAdd_respects`）。
   根治之道（v22 或之後）：改用真正的 reduction order，讓所有規則皆可
   有序閘門。
2. ~~**v19：Quot.lift₂ / curried lift**~~ ✅ 已完成——prelude 內建
   `Quot.lift₂`（`Quot.lift` + `Quot.ind` 組合的二元 lift；為讓 prelude
   內的定義能計算，`install_quot` 改為在每條 prelude 命令後即時安裝）。
   `examples/quotient.lean` 以它定義整數加法（計算 + well-definedness）。
3. ~~**v20：Int 函式庫**~~ ✅ 已完成——`examples/quotient.lean` 以商的形式
   建構整數，並證出加法與負號的定律：交換律、結合律、左右單位元、
   雙重否定、`x + (-x) = 0`、`neg` 對加法的分配。關鍵手法：`pairCong`
   （分量相等 ⇒ pair 相等）讓代表元層級的證明只需 Nat 的 AC 律，
   再用 `Quot.ind` 提升到商上。
4. ~~**v21：typeclass / instance 搜尋**~~ ✅ 已完成——class 以 `structure`
   宣告，`instance` 宣告把常數登記進 instance 表；隱含參數的型別是某個 class
   時即為 obligation，elaborator 以 unification 搜尋 instance（多個候選時
   會在型別檢查失敗後**回溯**改用下一個）。限制：class 的型別參數必須是
   隱含參數（`{α : Type}`），否則搜尋時無法由 instance 決定。
5. ~~**v22：效能**~~ ✅ 部分完成——kernel 對**無參數、無 section 變數**的
   `def` 的值做正規化快取（同一個值只算一次），並新增 `opaque` 宣告（值在
   宣告時算好、之後不再展開）。尚未完成：heartbeat／step 限制（目前只有
   `simp` 有步數上限）、平行化、以及針對**帶參數**常數的快取。

### 通往 mathlib 的里程碑

6. ~~**v23：遞迴定義**~~ ✅ 部分完成——`def` 可遞迴呼叫自己：遞迴呼叫必須在
   結構上更小的引數上，且其他引數必須是函式自己的參數（否則歸納假設不對應），
   然後編譯成該歸納型別的 recursor，因此定義既能檢查也能計算。
   驗收：`examples/listlib.lean`（`len`/`append`/`map`/`rev`/`sum` 與引理）✓。
   尚未完成：`mutual` 區塊、真正的 fixpoint（累加器式遞迴，如 `foldl`）、
   內建 `Nat` 上的遞迴（`Nat` 目前沒有建構子，只能用 `Nat.recType`）、
   每個建構子多個遞迴欄位（recursor 只有一個歸納假設）。
7. **v24：模式匹配擴充**——巢狀樣式、多重選擇（`| p | q`）、`if`/guard、
   `Option`/`List` 樣式、字面值樣式；`Decidable` 與 `if` 的編譯。
   驗收：同一個 `examples/listlib.lean` 用 idiomatic 樣式重寫。
8. ~~**v25：核心庫基礎（Nat 序與 Fin）**~~ ✅ 已完成——`Nat.lt` / `Nat.le`
   以存在量詞定義，證出 `le_refl`、`le_zero`、`lt_succ`、`le_succ`、
   `lt_irrefl`、`succ_le_succ`、`succ_lt_succ`、`le_trans`、`lt_trans`、
   `le_of_lt`、`lt_of_le_of_lt`、`lt_of_lt_of_le`、`le_of_eq`、`not_lt_zero`；
   `Fin` 與 `Fin.zero` / `Fin.succ` / `Fin.last` / `Fin.ofNat`。
   同時新增 `intro` tactic，並讓 `Nat.rec` 在符號性後繼 `Nat.succ k` 上歸約，
   於是 `Nat.succ_ne_zero` / `Nat.succ_inj` 等 no-confusion 事實可由 kernel
   導出（不需要新公理）。驗收：`examples/orderlib.lean` ✓。
   原定的決策程序型 tactic（`omega`/`ring`/`norm_num`/`field_simp`/
   `linarith`）順延，列為 v26 的第一部分。
9. ~~**v26：核心庫 II**~~ 🟡 部分完成——`examples/corelib.lean` 加入
   `Prod`/`Sigma`/`Subtype`/`Function`/`Equiv`/`Bool`/`Decidable`/
   `DecidableEq`；`examples/listlib.lean` 的 `append`/`map`/`rev`/`sum`
   定理集（`append_nil`、`append_assoc`、`map_append`、`map_id`、`map_map`、
   `len_rev`、`rev_append`、`rev_rev`、`sum_append`）✓。
   另修正 `#check` / `#eval` 把已解的隱含參數印成 `?m` 的 bug（zonk 現在會
   遞迴解析 metavariable 的解）。
   尚未完成：`List.foldl`/`filter`（需要真正的 fixpoint／更多遞迴支援）、
   `Decidable` 的具體 instance。
   驗收：`examples/corelib.lean` 與 `examples/listlib.lean` ✓。
9b. **v26b：決策程序型 tactic**——🟡 `ring` 與 `norm_num` 的第一個可用子集已完成：
    `norm_num` 以 kernel 計算關閉可計算成同一數值的 closed Nat 等式；`ring` 對
    `Nat` 使用 prelude 的加法／乘法交換、結合、分配律及單位元，以有序重寫
    驗證多項式等式；kernel 的轉換檢查也能在重寫時把數字字面值與 successor
    樣式相配，因此數字係數可展開成重複加法。驗收為 `examples/nat_ring.lean`
    與 `examples/norm_num.lean`。目前尚未合併同類項，亦未涵蓋一般環、`omega`、
    `field_simp`、`linarith`；後續應改用
    明確的多項式正規形，避免把完整決策程序建立在通用 `simp` 上。
10. **v27：順序與格**——🟡 基礎子目標已完成：`Preorder` / `PartialOrder` /
    `LinearOrder` / `Lattice` 以 typeclass 宣告；`Nat.le` 的反對稱性與全序性由
    算術及歸納引理證出，並提供 Nat 的 `PartialOrder` / `LinearOrder` instances；
    任意 preorder 的嚴格序有不可自反性與傳遞性。`Nat.lt` / `Nat.le` 的存在量詞
    定義、主要推理引理與 `Fin` 也保留在 `examples/orderlib.lean`。
    `Lattice.inf_comm`、`Lattice.sup_comm`、結合律、冪等律與吸收律已由格欄位
    推導。尚未完成：
    Nat 的 `inf` / `sup` instance、`CompleteLattice` 及其基本定理；`Real` 改為
    公理化的完備有序域（明確標示為假設）。驗收檔案：`examples/orderlib.lean`。
11. **v28：代數階層**——`Monoid`/`Group`/`Ring`/`Field`/`Module`，
    含 `extends`（superclass）與預設 instance；`Rat`、`Complex`。
    驗收：`examples/algebra.lean`（以 typeclass 取代 `examples/group.lean`
    的 section 變數寫法）。
12. **集合與有限型**——`Set α := α → Prop` 已有空集、全集、交集、聯集、補集、
    差集、包含/互斥、像/前像、基本成員律與逐點外延等式；交/聯集結合、冪等，
    前像分配於交/聯集，像交集有包含律。有限型 `Fintype` 以 `Subtype` 封裝
    無重複且完整的列舉；Bool、Unit、`Option Unit` 的基數已驗證為 2、1、2。
    list-backed `Finset` 已有空集、singleton、membership、proof-checked insert、
    membership 雙向刻畫、子集自反/遞移和插入基數律。直接用自訂 structure 封裝
    dependent proof 欄位仍會觸發 recursor 核心型別錯誤；Bool recursor 已修好，
    但一般 `match` 尚無 dependent motive。相關驗收檔：`examples/setlib.lean`、
    `examples/fintype.lean`。

    **後續逐版計畫（每版均更新版本、驗收並 commit）：**
    - **v0.41：List append 基礎**——已加入 append 與長度加法律；後續版本以此建構
      Finset 運算。
    - **v0.42：List membership append**——已證明 append 的 membership 雙向刻畫。
    - **v0.43：Nodup append**——已由兩側無重複及互斥條件推出拼接仍無重複。
    - **v0.44：不交 Finset union**——已用 append 定義有不交證明的聯集，證 membership
      刻畫和基數相加。
    - **v0.45：List.map**——補上映射與長度保持，作為 finite image 的列表基礎。
    - **v0.46：List.map laws**——已證明長度保持、分配於 append、identity 和
      composition。
    - **v0.47：List.map membership preservation**——已證明來源 membership 映射後
      仍成立。
    - **v0.48：injective map membership reflection**——已補上反向定理及雙向刻畫。
    - **v0.49：Finset image**——已用 injective map 保持無重複，並證 image membership
      刻畫與基數不變。
    - **v0.50：Fintype/Finset bridge**——已把完整枚舉轉成 Finset，證其所有元素
      都在其中且基數等於該 Fintype 列舉的長度。
    - **v0.51：DecidableEq foundation**——已提供 Decidable/DecidableEq、Bool、Unit、
      `Option Unit` 實例，並證通用 eq-or-ne 完備性。
    - **v0.52：List membership decision**——已以 DecidableEq 遞迴決定 List membership，
      並證每個 membership 命題或其否定成立。
    - **v0.53：Finset membership decision**——沿用 List 的 DecidableEq 遞迴判定，
      提供 Finset 層的決策值與完備性定理。
    - **v0.54：Decidable computation**——以 `Decidable.recType` 把決策值轉為 Bool，
      並驗證 Bool equality decision 的計算結果。
    - **v0.55：List dedup**——以 DecidableEq 移除 List 重複項，證結果無重複，並用
      Bool 範例驗證重複項實際移除。
    - **v0.56：Finset union construction**——以 list dedup 建立帶有 Nodup 證明的
      Finset union，並以 Bool 的基數等式驗證相同元素不重複計數。先前的失敗來自
      對隱含 α 的錯誤顯式傳參，並非 Subtype 投影限制。
    - **v0.57：Finset union laws I**——證 membership 雙向刻畫、交換律（以逐點等價
      表達）和對 subset 的單調性。
    - **v0.58：Finset union subset laws**——證兩側包含於聯集，以及聯集包含於目標
      當且僅當兩側都包含於目標。
    - **v0.59：Finset union associativity**——證聯集結合律的逐點 membership 等價。
    - **v0.60：Finset filter construction**——以 Bool predicate 遞迴過濾列表，證
      Nodup 保持，建立 Finset filter，並驗證 Bool true-only 的基數。
    - **v0.61：Finset filter subset**——證任意 Bool-predicate filter 都包含於來源
      Finset，並驗證 Bool true-only 的 membership 與基數。
    - **v0.62：Finset filter laws**——補上 `List.mem_filterBool_to_pred`（`x ∈ filterBool p xs → p x = true`）、
      `List.mem_filterBool_of_mem_and_pred`（backward 方向）以及 `List.mem_filterBool_iff`（完整雙向刻畫）；
      Finset 層的 `Finset.mem_filter_iff` 和 `Finset.filter_mono`（subset 單調性）。
    - **v0.63：Multiset**——✅ 以 permutation quotient（`Quot (List α) Perm`）
      表示，不能把有序 List 直接宣稱為 Multiset。以 Bool 相等測試定義出現次數
      `List.count`，並把 `List.Perm` 定義為「每個元素的出現次數相等」，因此
      `Perm` 的自反、插入與 append 相容性都能由 `count_append` 直接證出；在此
      之上以 `Quot.lift` / `Quot.lift₂` 定義 `Multiset.count`、`cons`、`append`，
      其 well-definedness 即代表元無關性，並以 Bool multiset 驗證計算結果。
      驗收：`examples/multiset.lean`；並以兩層 `Quot.ind` 證出 `append_comm`。
    - **v0.64：Multiset laws**——✅ `List.append_assoc` 與 `Perm.of_eq` /
      `Perm.append_assoc`；Multiset 的 `count_empty`、`count_cons`、
      `count_append`、`cons_eq_append_singleton`、`append_assoc`，皆以
      `Quot.ind` 把代表元層的等式提升到商上。尚未完成：membership
      （需以出現次數為正定義，並補 Nat 正性引理）與更完整的代數定律。
      驗收：`examples/multiset.lean`。
13. **分析（公理化的 `Real` 上）**——序數列、極限、級數、連續性、
    微積分的基本定理。驗收：`examples/analysis.lean`（把 `examples/ftc.lean`
    的假設逐步降級為定理，剩餘的公理明確列出）。
14. **稽核與交叉驗證**——公理稽核（`#print axioms` 類似功能）、
    證明項匯出、獨立的第二檢查器、mathlib 覆蓋率表。
    驗收：`doc/mathlib-coverage.md` 有實際覆蓋率，且匯出的項能被第二個
    檢查器接受。
15. **Lean 4 前端（路線 (B)）**——`notation`/`syntax`/`macro`/
    `macro_rules`/`elab`/`attribute`/`deriving`/`mutual`、module 系統、
    `Init`/`Std` 移植。**這是另一個量級的專案，須在 (A) 完成後重新評估。**

## 目前的「誠實聲明」

在 `examples/ftc.lean` 與 `examples/fta.lean` 中，被假設的部分正是分析裡最
困難的部分。要把這兩個檔案升級為「從公理基礎推出」，需要第 5、6 步的工作；
在那之前，這兩個檔案示範的是**推理結構**（proof architecture）而不是
從零建構的分析學。
