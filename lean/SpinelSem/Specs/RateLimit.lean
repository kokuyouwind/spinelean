import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RateLimit
import SpinelSem.ErrinfoLemmas
import SpinelSem.KernelRfl
import SpinelSem.ObjectLemmas

/-!
# tests/programs/rate_limit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RateLimit.Code.<メソッド名>`）と、
それが評価器と一致すること（`RateLimit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RateLimit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RateLimit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rate_limit.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RateLimit.program =
      { stdout := "30\n30\n80\n50\ntrue\nfalse\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### クラス自身の代入のメソッドと、クラスが定義する `!`

`Rate.percent = n` は、読む前の書き換え（`harness/source_rewrite_class_writer.rb`、docs/decisions/2026-12-24-own-operators.md）で、
右辺を変数に入れてから関数 `Rate.__sr_set_percent` を呼ぶ形になる。`!stock` は、関数 `__sr_not` の呼び出しになる。

- `change_rate_call`: `change_rate(n)` は、代入のメソッドが返す `:stored` ではなく n を返す。割引率は n と 50 の小さいほうになる
- `percent_call`: `Rate.percent` は、いまの割引率を返す
- `sold_out_stock`: `sold_out?(stock)` は、残りが 0 のときだけ true
- `sold_out_nil`: nil は、ふつうの `!` と同じ true
-/

/-- すべての定義の後のメソッド表。 -/
abbrev methods : Methods :=
  RateLimit.«sold_out?» :: RateLimit.«change_rate» :: RateLimit.«__sr_not» :: (RateLimit.«Stock».methodsIn [] ++ RateLimit.«Rate».methodsIn [])

/-- いまの割引率が `i`。クラスのインスタンス変数は、番地 `a` の、要素1つの配列として読む。 -/
structure Percent (h : Heap) (a : Nat) (i : Value) : Prop where
  cell : constGet h "$__sr_si_Rate_percent" = some (.ref "Array" a)
  value : arrGet h a = some [i]

/-- 50 を超えない割引率。 -/
def capped (n : Int) : Int := if n > 50 then 50 else n

/-- 残りが `n` 個の在庫。 -/
abbrev stock (n : Int) : Value := .obj "Stock" [("@left", .int n)]

/-- `Rate.percent = n` が呼ぶメソッド。 -/
theorem set_call (n : Int) (i : Value) (a k : Nat) (c : Ctx) (st : St) (hp : Percent st.heap a i) :
    table methods (k + 1) "Rate.__sr_set_percent" [.int n] c st = (.ok (.sym "stored"), st.setHeap a (.arr [.int (capped n)])) := by
  let S : St := { st with env := [("value", .int n)] }
  rw [table_call (m := { RateLimit.Rate.«self.__sr_set_percent» with name := "Rate.__sr_set_percent" })
    (st2 := S.setHeap a (.arr [.int (capped n)])) (by kernel_rfl) rfl ?_ rfl]
  · rfl
  show denote (table methods k) RateLimit.Rate.«self.__sr_set_percent».body c S = _
  rw [RateLimit.Code.Rate.«self.__sr_set_percent_eq»]
  have hc := hp.cell; have hv := hp.value
  by_cases h : 50 < n
  · simp [RateLimit.Code.Rate.«self.__sr_set_percent», S, rubym, constM, constO, hc, hv, Env.lookup_cons, dispatch_array, arraySendO, arrSet, normIndex, symLit, St.setHeap, capped, evalBinOp, intBinOp, liftE, h]
  · simp [RateLimit.Code.Rate.«self.__sr_set_percent», S, rubym, constM, constO, hc, hv, Env.lookup_cons, dispatch_array, arraySendO, arrSet, normIndex, symLit, St.setHeap, capped, evalBinOp, intBinOp, liftE, h]

/-- **change_rate の仕様**: 渡した n をそのまま返し、割引率は n と 50 の小さいほうになる。ほかは変えない。 -/
theorem change_rate_call (n : Int) (i : Value) (a k : Nat) (c : Ctx) (st : St) (hp : Percent st.heap a i) :
    table methods (k + 2) "change_rate" [.int n] c st = (.ok (.int n), st.setHeap a (.arr [.int (capped n)])) := by
  let S : St := { st with env := [("__sr_1", .int n), ("n", .int n)] }
  rw [table_call (m := RateLimit.«change_rate») (st2 := S.setHeap a (.arr [.int (capped n)])) (by kernel_rfl) rfl ?_ rfl]
  · rfl
  show denote (table methods (k + 1)) RateLimit.«change_rate».body c { st with env := [("n", .int n)] } = _
  rw [RateLimit.Code.«change_rate_eq»]
  have hs := set_call n i a k c S hp
  simp [RateLimit.Code.«change_rate», rubym, Env.lookup_cons, Env.set, S] at hs ⊢
  simp [hs, St.setHeap, Env.lookup_cons]

/-- **Rate.percent の仕様**: いまの割引率を返し、何も変えない。 -/
theorem percent_call (i : Value) (a k : Nat) (c : Ctx) (st : St) (hp : Percent st.heap a i) :
    table methods (k + 1) "Rate.percent" [] c st = (.ok i, st) := by
  let S : St := { st with env := [] }
  rw [table_call (m := { RateLimit.Rate.«self.percent» with name := "Rate.percent" }) (st2 := S) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods k) RateLimit.Rate.«self.percent».body c S = _
  rw [RateLimit.Code.Rate.«self.percent_eq»]
  have hc := hp.cell; have hv := hp.value
  have h0 : arrIndex [i] 0 = i := by simp [arrIndex, normIndex]
  simp [RateLimit.Code.Rate.«self.percent», S, rubym, constM, constO, hc, hv, h0, dispatch_array, arraySendO]

/-- `!stock` が呼ぶメソッド: 残りが 0 か。 -/
theorem not_call (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Stock" "__sr_op_not") [stock n] c st = (.ok (.bool (n == 0)), st) := by
  let S : St := { st with env := [(selfKey, stock n)] }
  rw [table_call (m := ClassMember.toMethod "Stock" (.defn RateLimit.Stock.«__sr_op_not»)) (st2 := S) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods k) RateLimit.Stock.«__sr_op_not».body c S = _
  rw [RateLimit.Code.Stock.«__sr_op_not_eq»]
  simp [RateLimit.Code.Stock.«__sr_op_not», rubym, ivar_run_of (st := S) "@left" (fs := [("@left", .int n)]) rfl, Env.lookup_cons, evalBinOp, intBinOp, liftE]
  rfl

/-- `Stock` のオブジェクトの `is_a?(Stock)` は true。 -/
theorem stock_isA (H : Heap) (n : Int) : isAVH H (stock n) "Stock" = true := by
  have hr : reservedClassNames.contains "Stock" = false := by decide +kernel
  have he : isExcClass "Stock" = false := by decide +kernel
  have hc : (classAncestors "Stock") = "Stock" :: (classAncestors "Stock").tail := by decide +kernel
  have h : ∀ m, ∃ r, ancestorsH H m "Stock" = "Stock" :: r := by
    intro m
    cases m with
    | zero => exact ⟨_, hc⟩
    | succ m =>
      simp only [ancestorsH, hr, he, Bool.or_self, Bool.false_eq_true, ite_false]
      split <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | (rw [hc]; exact ⟨_, rfl⟩)
  obtain ⟨r, h⟩ := h H.length
  simp only [isAVH, classAncestorsH, Value.className, h, hr, Bool.false_and, Bool.false_eq_true, ite_false]
  simp

/-- nil の `is_a?(Stock)` は false。 -/
theorem nil_isA (H : Heap) : isAVH H .nil "Stock" = false := by
  have ha : reservedClassNames.contains "Stock" = false := by decide +kernel
  have hr : reservedClassNames.contains "NilClass" = true := by decide +kernel
  have hc : (classAncestors "NilClass").contains "Stock" = false := by decide +kernel
  have h : ∀ m, ancestorsH H m "NilClass" = classAncestors "NilClass" := by
    intro m
    cases m with
    | zero => rfl
    | succ m => simp only [ancestorsH, hr, Bool.true_or, ite_true]
  simp only [isAVH, ha, classAncestorsH, Value.className, h, hc, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **sold_out? の仕様**: 在庫の残りが 0 のときだけ true を返し、何も変えない。 -/
theorem sold_out_stock (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 3) "sold_out?" [stock n] c st = (.ok (.bool (n == 0)), st) := by
  let S : St := { st with env := [("stock", stock n)] }
  let T : St := { st with env := [("r", stock n)] }
  have h1 : table methods (k + 2) "__sr_not" [stock n] c S = (.ok (.bool (n == 0)), S) := by
    rw [table_call (m := RateLimit.«__sr_not») (st2 := T) (by kernel_rfl) rfl ?_ rfl]
    show denote (table methods (k + 1)) RateLimit.«__sr_not».body c T = _
    rw [RateLimit.Code.«__sr_not_eq»]
    have hn := not_call n k c T
    simp [RateLimit.Code.«__sr_not», T, rubym, Env.lookup_cons] at hn ⊢
    simp [isAM, stock_isA, dispatch_obj, Env.lookup_cons, hn]
  rw [table_call (m := RateLimit.«sold_out?») (st2 := S) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods (k + 2)) RateLimit.«sold_out?».body c S = _
  rw [RateLimit.Code.«sold_out?_eq»]
  simp [RateLimit.Code.«sold_out?», S, rubym, Env.lookup_cons] at h1 ⊢
  exact h1

/-- **sold_out?(nil)**: `!` を定義していない値では、ふつうの `!` になる。 -/
theorem sold_out_nil (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "sold_out?" [.nil] c st = (.ok (.bool true), st) := by
  let S : St := { st with env := [("stock", .nil)] }
  let T : St := { st with env := [("r", .nil)] }
  have h1 : table methods (k + 1) "__sr_not" [.nil] c S = (.ok (.bool true), S) := by
    rw [table_call (m := RateLimit.«__sr_not») (st2 := T) (by kernel_rfl) rfl ?_ rfl]
    show denote (table methods k) RateLimit.«__sr_not».body c T = _
    rw [RateLimit.Code.«__sr_not_eq»]
    simp [RateLimit.Code.«__sr_not», T, rubym, isAM, nil_isA, Env.lookup_cons]
  rw [table_call (m := RateLimit.«sold_out?») (st2 := S) (by kernel_rfl) rfl ?_ rfl]
  show denote (table methods (k + 1)) RateLimit.«sold_out?».body c S = _
  rw [RateLimit.Code.«sold_out?_eq»]
  simp [RateLimit.Code.«sold_out?», S, rubym, Env.lookup_cons] at h1 ⊢
  exact h1

end SpinelSem.Specs.RateLimit
