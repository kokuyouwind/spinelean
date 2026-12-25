import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SharedSales
import SpinelSem.ClassValueLemmas
import SpinelSem.ErrinfoLemmas

/-!
# tests/programs/shared_sales.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SharedSales.Code.<メソッド名>`）と、
それが評価器と一致すること（`SharedSales.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SharedSales.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SharedSales

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shared_sales.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SharedSales.program =
      { stdout := "120\n280\n-1\n280\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- クラス変数の置き場所。`@@sales` は番地 `a`、`@@report` は番地 `b`、`@@report` に値が入ったかの印は番地 `f` の、要素1つの配列。
`sales` は売り上げ、`report` は締めたときの売り上げ（まだ締めていなければ `none`）。 -/
structure Vars (h : Heap) (a b f : Nat) (sales : Int) (report : Option Int) : Prop where
  salesCell : constGet h "$__sr_1_sales" = some (.ref "Array" a)
  reportCell : constGet h "$__sr_2_report" = some (.ref "Array" b)
  flagCell : constGet h "$__sr_3" = some (.ref "Array" f)
  sales : arrGet h a = some [.int sales]
  reportVal : ∃ v, arrGet h b = some [v] ∧ ∀ n, report = some n → v = .int n
  flagVal : ∃ v, arrGet h f = some [v] ∧ v.truthy = report.isSome
  apart : a ≠ b ∧ a ≠ f ∧ b ≠ f

theorem lt_of_arrGet {h : Heap} {a : Nat} {xs : List Value} (ha : arrGet h a = some xs) : a < h.length := by
  refine Nat.lt_of_not_le fun hl => ?_
  simp [arrGet, List.getElem?_eq_none hl] at ha

/-- `@@sales` に書いても、`@@report` は変わらない。 -/
theorem Vars.sell {h : Heap} {a b f : Nat} {s : Int} {r : Option Int} (hv : Vars h a b f s r) (t : Int) :
    Vars (h.set a (.arr [.int t])) a b f t r where
  salesCell := (constGet_set_arr hv.sales _).trans hv.salesCell
  reportCell := (constGet_set_arr hv.sales _).trans hv.reportCell
  flagCell := (constGet_set_arr hv.sales _).trans hv.flagCell
  sales := arrGet_set_self (lt_of_arrGet hv.sales) _
  reportVal := by simpa [arrGet_set_ne hv.apart.1] using hv.reportVal
  flagVal := by simpa [arrGet_set_ne hv.apart.2.1] using hv.flagVal
  apart := hv.apart

/-- 締めた後のヒープ。 -/
def closed (h : Heap) (b f : Nat) (s : Int) : Heap := (h.set b (.arr [.int s])).set f (.arr [.bool true])

/-- 締めると、`@@report` が今の売り上げになる。 -/
theorem Vars.close {h : Heap} {a b f : Nat} {s : Int} {r : Option Int} (hv : Vars h a b f s r) :
    Vars (closed h b f s) a b f s (some s) := by
  obtain ⟨_, hb, _⟩ := hv.reportVal
  obtain ⟨_, hf, _⟩ := hv.flagVal
  obtain ⟨hab, haf, hbf⟩ := hv.apart
  have hf' : arrGet (h.set b (.arr [.int s])) f = _ := (arrGet_set_ne hbf _).trans hf
  have hc (x) : constGet (closed h b f s) x = constGet h x := (constGet_set_arr hf' x).trans (constGet_set_arr hb x)
  exact {
    salesCell := (hc _).trans hv.salesCell
    reportCell := (hc _).trans hv.reportCell
    flagCell := (hc _).trans hv.flagCell
    sales := by simpa [closed, arrGet_set_ne haf.symm, arrGet_set_ne hab.symm] using hv.sales
    reportVal := ⟨.int s, by simp [closed, arrGet_set_ne hbf.symm, arrGet_set_self (lt_of_arrGet hb)], by simp⟩
    flagVal := ⟨.bool true, arrGet_set_self (lt_of_arrGet hf') _, rfl⟩
    apart := hv.apart }

/-- 関数の表に `Shop` と `Stand` のメソッドがある。 -/
structure Defs (ms : Methods) : Prop where
  sell : ms.find? "Shop.sell" = some SharedSales.Shop.«self.sell»
  close : ms.find? "Shop.close" = some SharedSales.Shop.«self.close»
  report : ms.find? "Shop.report" = some SharedSales.Shop.«self.report»
  sell_pair : ms.find? "Stand.sell_pair" = some SharedSales.Stand.«self.sell_pair»

variable {ms : Methods} (hd : Defs ms) (k : Nat) {a b f : Nat} {s : Int} {r : Option Int} (c : Ctx) (st : St)

/-- 要素が1つの配列の `[0]`。 -/
theorem index_zero (v : Value) : arrIndex [v] 0 = v := by simp [arrIndex, normIndex]

include hd in
/-- **sell の仕様**: `Shop.sell(yen)` は売り上げに `yen` を足し、足した後の売り上げを返す。
前提: Spinel モードでは、足した後の売り上げが int64 に収まること。 -/
theorem sell_call (yen : Int) (hv : Vars st.heap a b f s r) (hm : Fits c.mode (s + yen)) :
    table ms (k + 1) "Shop.sell" [.int yen] c st = (.ok (.int (s + yen)), st.setHeap a (.arr [.int (s + yen)])) := by
  let S : St := { st with env := [("yen", .int yen)] }
  rw [table_call (st2 := S.setHeap a (.arr [.int (s + yen)])) hd.sell rfl ?_]
  · rfl
  rw [SharedSales.Code.Shop.«self.sell_eq»]
  have hc := hv.salesCell; have hi := hv.sales
  have hz : SharedSales.Shop.«self.sell».params.zip [Value.int yen] = [("yen", .int yen)] := rfl
  simp [SharedSales.Code.Shop.«self.sell», S, hz, rubym, constM, constO, hc, hi, index_zero, Env.lookup_cons, dispatch_array, arraySendO, arrSet,
    normIndex, evalBinOp_add hm, St.setHeap]

include hd in
/-- **sell_pair の仕様**: 継承した `Stand` の `sell_pair(yen)` は、`Shop` と同じ売り上げに `yen` を2回足す。
前提: Spinel モードでは、途中の和も int64 に収まること。 -/
theorem sell_pair_call (yen : Int) (hv : Vars st.heap a b f s r) (hm : Fits c.mode (s + yen)) (hm2 : Fits c.mode (s + yen + yen)) :
    table ms (k + 1) "Stand.sell_pair" [.int yen] c st =
      (.ok (.int (s + yen + yen)), st.setHeap a (.arr [.int (s + yen + yen)])) := by
  let S : St := { st with env := [("yen", .int yen)] }
  rw [table_call (st2 := S.setHeap a (.arr [.int (s + yen + yen)])) hd.sell_pair rfl ?_]
  · rfl
  rw [SharedSales.Code.Stand.«self.sell_pair_eq»]
  have hc := hv.salesCell; have hi := hv.sales
  have hz : SharedSales.Stand.«self.sell_pair».params.zip [Value.int yen] = [("yen", .int yen)] := rfl
  simp [SharedSales.Code.Stand.«self.sell_pair», S, hz, rubym, constM, constO, hc, hi, index_zero, Env.lookup_cons, dispatch_array, arraySendO, arrSet,
    normIndex, evalBinOp_add hm, evalBinOp_add hm2, St.setHeap]

include hd in
/-- **close の仕様**: `Shop.close` は今の売り上げを `@@report` に写し、それを返す。 -/
theorem close_call (hv : Vars st.heap a b f s r) :
    table ms (k + 1) "Shop.close" [] c st = (.ok (.int s), { st with heap := closed st.heap b f s }) := by
  let S : St := { st with env := [] }
  rw [table_call (st2 := { S with heap := closed st.heap b f s }) hd.close rfl ?_ rfl]
  rw [SharedSales.Code.Shop.«self.close_eq»]
  have hc := hv.salesCell; have hi := hv.sales
  obtain ⟨vb, hb, _⟩ := hv.reportVal
  obtain ⟨vf, hf, _⟩ := hv.flagVal
  obtain ⟨hab, haf, hbf⟩ := hv.apart
  have hf' : arrGet (st.heap.set b (.arr [.int s])) f = _ := (arrGet_set_ne hbf _).trans hf
  have hv' := hv.close
  have hcr := hv'.reportCell
  obtain ⟨w, hw, hws⟩ := hv'.reportVal
  have := hws s rfl
  subst this
  have hz : SharedSales.Shop.«self.close».params.zip ([] : List Value) = [] := rfl
  simp only [closed] at hcr hw
  simp [SharedSales.Code.Shop.«self.close», S, hz, rubym, constM, constO, hc, hi, hb, hf', hv.reportCell, hcr, hw,
    (constGet_set_arr hb "$__sr_3").trans hv.flagCell, index_zero, dispatch_array, arraySendO, arrSet, normIndex, St.setHeap, closed]

include hd in
/-- **report の仕様**: `Shop.report` は、締めたときの売り上げを返す。まだ締めていなければ -1 を返す。何も変えない。 -/
theorem report_call (hv : Vars st.heap a b f s r) :
    table ms (k + 1) "Shop.report" [] c st = (.ok (.int (r.getD (-1))), st) := by
  let S : St := { st with env := [] }
  rw [table_call (st2 := S) hd.report rfl ?_ rfl]
  rw [SharedSales.Code.Shop.«self.report_eq»]
  obtain ⟨vb, hb, hbr⟩ := hv.reportVal
  obtain ⟨vf, hf, hfr⟩ := hv.flagVal
  have hz : SharedSales.Shop.«self.report».params.zip ([] : List Value) = [] := rfl
  cases r with
  | none =>
    simp at hfr
    simp [SharedSales.Code.Shop.«self.report», S, hz, rubym, constM, constO, hf, hfr, hv.flagCell, index_zero, dispatch_array, arraySendO]
  | some n =>
    simp at hfr
    simp [SharedSales.Code.Shop.«self.report», S, hz, rubym, constM, constO, hf, hfr, hb, hbr n rfl, hv.flagCell, hv.reportCell, index_zero,
      dispatch_array, arraySendO]

include hd in
/-- **売り上げは1つ**: `Shop.sell(x)`、`Stand.sell_pair(y)`、`Shop.close`、`Shop.report` の順に呼ぶと、`report` は2つのクラスの売り上げの合計
`s + x + y + y` を返す。 -/
theorem report_total (x y : Int) (hv : Vars st.heap a b f s r) (h1 : Fits c.mode (s + x)) (h2 : Fits c.mode (s + x + y))
    (h3 : Fits c.mode (s + x + y + y)) :
    ∃ v1 v2 v3 st1 st2 st3, table ms (k + 1) "Shop.sell" [.int x] c st = (.ok v1, st1) ∧
      table ms (k + 1) "Stand.sell_pair" [.int y] c st1 = (.ok v2, st2) ∧
      table ms (k + 1) "Shop.close" [] c st2 = (.ok v3, st3) ∧
      table ms (k + 1) "Shop.report" [] c st3 = (.ok (.int (s + x + y + y)), st3) :=
  ⟨_, _, _, _, _, _, sell_call hd k c st x hv h1, sell_pair_call hd k c _ y (hv.sell _) h2 h3,
    close_call hd k c _ ((hv.sell _).sell _), report_call hd k (r := some (s + x + y + y)) c _ ((hv.sell _).sell _).close⟩

end SpinelSem.Specs.SharedSales
