import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SharedRate
import SpinelSem.ClassValueLemmas
import SpinelSem.ErrinfoLemmas
import SpinelSem.AseqSizeLemmas

/-!
# tests/programs/shared_rate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SharedRate.Code.<メソッド名>`）と、
それが評価器と一致すること（`SharedRate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SharedRate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SharedRate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shared_rate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SharedRate.program =
      { stdout := "900\n25\n750\n360\n[100, 250]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 変数 `rate` の置き場所は、番地 `a` の、要素1つの配列。いまの値は `r`。 -/
structure Rate (h : Heap) (a : Nat) (r : Int) : Prop where
  cell : constGet h "$__sr_1_rate" = some (.ref "Array" a)
  val : arrGet h a = some [.int r]

/-- `rate` を書き換えた後のヒープでは、`rate` は新しい値になる。 -/
theorem Rate.set {h : Heap} {a : Nat} {r : Int} (hr : Rate h a r) (t : Int) : Rate (h.set a (.arr [.int t])) a t where
  cell := (constGet_set_arr hr.val _).trans hr.cell
  val := by
    refine arrGet_set_self (Nat.lt_of_not_le fun hl => ?_) _
    have := hr.val
    simp [arrGet, List.getElem?_eq_none hl] at this

/-- `rate` が `r` のときの、`yen` の割引後の値段。 -/
def priceAt (r yen : Int) : Int := yen - (yen * r).fdiv 100

/-- 割引は 0 以上で、値段を超えない。 -/
theorem fdiv_bounds {r yen : Int} (h0 : 0 ≤ r) (h1 : r ≤ 100) (hy : 0 ≤ yen) : 0 ≤ (yen * r).fdiv 100 ∧ (yen * r).fdiv 100 ≤ yen := by
  have hp : 0 ≤ yen * r := Int.mul_nonneg hy h0
  have hl : yen * r ≤ yen * 100 := Int.mul_le_mul_of_nonneg_left h1 hy
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  omega

/-- **割引後の値段の範囲**: 割引率が 0 から 100 までなら、0 以上、もとの値段以下。 -/
theorem priceAt_bounds {r yen : Int} (h0 : 0 ≤ r) (h1 : r ≤ 100) (hy : 0 ≤ yen) : 0 ≤ priceAt r yen ∧ priceAt r yen ≤ yen := by
  have := fdiv_bounds h0 h1 hy
  unfold priceAt
  omega

/-- 関数の表に、トップレベルの `define_method` で定義した2つのメソッドがある。 -/
structure Defs (ms : Methods) : Prop where
  discounted : ms.find? "__sr_Object_discounted" = some SharedRate.«__sr_Object_discounted»
  raise_rate : ms.find? "__sr_Object_raise_rate" = some SharedRate.«__sr_Object_raise_rate»

variable {ms : Methods} (hd : Defs ms) (k : Nat) {a : Nat} {r : Int} (c : Ctx) (st : St) (who : Value)

/-- 要素が1つの配列の `[0]`。 -/
theorem index_zero (v : Value) : arrIndex [v] 0 = v := by simp [arrIndex, normIndex]

include hd in
/-- **discounted の仕様**: どの値 `who` から呼んでも、呼んだときの `rate` で割り引いた値段を返す。何も変えない。
前提: 割引率は 0 から 100 まで、値段は 0 以上で、Spinel モードでは `yen` と `yen * rate` が int64 に収まること。 -/
theorem discounted_call (yen : Int) (hr : Rate st.heap a r) (h0 : 0 ≤ r) (h1 : r ≤ 100) (hy : 0 ≤ yen)
    (hf : Fits c.mode yen) (hm : Fits c.mode (yen * r)) :
    table ms (k + 1) "__sr_Object_discounted" [who, .int yen] c st = (.ok (.int (priceAt r yen)), st) := by
  let S : St := { st with env := [("__sr_self", who), ("yen", .int yen)] }
  rw [table_call (st2 := S) hd.discounted rfl ?_]
  rw [SharedRate.Code.«__sr_Object_discounted_eq»]
  have hc := hr.cell; have hi := hr.val
  obtain ⟨hb0, hb1⟩ := fdiv_bounds h0 h1 hy
  have hq : Fits c.mode ((yen * r).fdiv 100) := fits_of_le_fits hf hb0 hb1
  have hs : Fits c.mode (yen - (yen * r).fdiv 100) := fits_of_le_fits hf (priceAt_bounds h0 h1 hy).1 (priceAt_bounds h0 h1 hy).2
  have hz : SharedRate.«__sr_Object_discounted».params.zip [who, Value.int yen] = [("__sr_self", who), ("yen", .int yen)] := rfl
  simp [SharedRate.Code.«__sr_Object_discounted», S, hz, rubym, constM, constO, hc, hi, index_zero, Env.lookup_cons, dispatch_array, arraySendO,
    evalBinOp_mul hm, evalBinOp_div (by decide : (100 : Int) ≠ 0) hq, evalBinOp_sub hs, priceAt]

include hd in
/-- **raise_rate の仕様**: `raise_rate(n)` は `rate` に `n` を足し、足した後の率を返す。
前提: Spinel モードでは、足した後の率が int64 に収まること。 -/
theorem raise_rate_call (n : Int) (hr : Rate st.heap a r) (hm : Fits c.mode (r + n)) :
    table ms (k + 1) "__sr_Object_raise_rate" [who, .int n] c st = (.ok (.int (r + n)), st.setHeap a (.arr [.int (r + n)])) := by
  let S : St := { st with env := [("__sr_self", who), ("n", .int n)] }
  rw [table_call (st2 := S.setHeap a (.arr [.int (r + n)])) hd.raise_rate rfl ?_]
  · rfl
  rw [SharedRate.Code.«__sr_Object_raise_rate_eq»]
  have hc := hr.cell; have hi := hr.val
  have hz : SharedRate.«__sr_Object_raise_rate».params.zip [who, Value.int n] = [("__sr_self", who), ("n", .int n)] := rfl
  simp [SharedRate.Code.«__sr_Object_raise_rate», S, hz, rubym, constM, constO, hc, hi, index_zero, Env.lookup_cons, dispatch_array, arraySendO, arrSet,
    normIndex, evalBinOp_add hm, St.setHeap]

include hd in
/-- **変数は1つ**: `raise_rate(n)` の後に `discounted(yen)` を呼ぶと、上げた後の率 `r + n` で割り引く。 -/
theorem raise_then_discounted (n yen : Int) (hr : Rate st.heap a r) (h0 : 0 ≤ r + n) (h1 : r + n ≤ 100) (hy : 0 ≤ yen)
    (hm : Fits c.mode (r + n)) (hf : Fits c.mode yen) (hp : Fits c.mode (yen * (r + n))) :
    ∃ st1, table ms (k + 1) "__sr_Object_raise_rate" [who, .int n] c st = (.ok (.int (r + n)), st1) ∧
      table ms (k + 1) "__sr_Object_discounted" [who, .int yen] c st1 = (.ok (.int (priceAt (r + n) yen)), st1) :=
  ⟨_, raise_rate_call hd k c st who n hr hm, discounted_call hd k c _ who yen (hr.set _) h0 h1 hy hf hp⟩

end SpinelSem.Specs.SharedRate
