# 已知限制與後續工作

本文件列出 `rulean` 目前**沒有**實作的東西，以及若要把它推成真正的
mathlib 級系統，需要依序補上什麼。

## 目前的限制

### 型別系統

| 缺什麼 | 影響 |
| --- | --- |
| `Nat` 的 recursor | `Nat`/`Bool` 是內建常數（字面值會實際計算），因此無法對 Nat 做歸納證明 |
| 宇宙多態 | recursor 分成 `Name.rec`（`Prop`）與 `Name.recType`（`Type`）兩個，而不是單一多態的 `Name.rec` |
| 隱含參數 / 推論變數 | 每個引理都要手寫所有參數；`Pair.fst α β p` 這類呼叫冗長 |
| typeclass / instance 搜尋 | ✅ 已完成（見里程碑 v21）；但 class 參數必須是隱含參數，且無 instance 優先序 |
| quotient type | 無法用商建構 `Int`、`Rat`、`Real`（Cauchy 序列取商）、多項式環 |
| 宇宙多態 | 只能用固定 `Type` / `Type n` |
| `Prop` 上的 proof irrelevance、function extensionality、quotient soundness | 只能以公理形式另外宣告 |
| heterogeneous equality（`HEq`） | 只能處理同型等式 |

### 邏輯與 tactic

| 缺什麼 | 影響 |
| --- | --- |
| `apply` / `have` / `calc` / `induction` / `cases` / `simp` | 證明只能靠 `exact`、`rw`、`rfl`、`assumption` 拼出來 |
| `ring` / `linarith` / `field_simp` / `norm_num` | 多項式與不等式正規化要手寫 |
| `contradiction` / `by_contra` | 反證要手寫 `classical` 與 `Not` |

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

## 目前的「誠實聲明」

在 `examples/ftc.lean` 與 `examples/fta.lean` 中，被假設的部分正是分析裡最
困難的部分。要把這兩個檔案升級為「從公理基礎推出」，需要第 5、6 步的工作；
在那之前，這兩個檔案示範的是**推理結構**（proof architecture）而不是
從零建構的分析學。
