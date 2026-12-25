import SpinelSem.SpecSupport
import SpinelSem.DataLemmas
import SpinelSem.StructLemmas
import SpinelSem.FromRuby.AnonymousSpan

/-!
# tests/programs/anonymous_span.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AnonymousSpan.Code.<メソッド名>`）と、
それが評価器と一致すること（`AnonymousSpan.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AnonymousSpan.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AnonymousSpan

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/anonymous_span.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AnonymousSpan.program =
      { stdout := "7\n7\n8\n#<struct low=2, high=5>\n#<struct low=1, high=2>\n12\nnil\n#<struct w=3, h=4>\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 名前のない Struct で返す2つの値

`Struct.new(*EDGES)` は、読む前の書き換えで、トップレベルの定数に入れた Struct になる（`harness/source_rewrite_anonymous_records.rb`、
docs/decisions/2026-12-25-anonymous-records.md）。値はヒープに置き、メンバーはフィールド `@low`・`@high` にある。

- `ordered_call`: `ordered(a, b)` は、`low` が小さいほう、`high` が大きいほうの新しい Struct を返す
- `width_call`: `width(a, b)` は、大きいほうから小さいほうを引いた数を返す
- `width_comm`・`width_nonneg`: その数は、引数の順によらず、負にならない
-/

/-- 名前のない Struct の、書き換えた後の名前。 -/
local notation "span" => "Class__sr_3"

/-- `width` を定義した後のメソッド表。 -/
abbrev methods : Methods := AnonymousSpan.«width» :: AnonymousSpan.«ordered» :: AnonymousSpan.«Class__sr_3».methodsIn []

/-- メンバーが `low` と `high` の Struct。 -/
def pair (low high : Int) : HeapObj := .fields (recordFields ["low", "high"] [.int low, .int high])

/-- `Struct.new(…).new(low, high)` は、ヒープの末尾に新しい Struct を置く。 -/
theorem span_new (low high : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) span [.int low, .int high] c st =
      (.ok (.ref span st.heap.length), { st with heap := st.heap ++ [pair low high] }) :=
  record_new_call (xs := ["low", "high"]) (by with_unfolding_all rfl) rfl rfl rfl (by simp [ctorKey]) rfl

/-- **ordered の仕様**: `low` が小さいほう、`high` が大きいほうの、新しい Struct を返す。ほかは何も変えない。 -/
theorem ordered_call (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) "ordered" [.int a, .int b] c st =
      (.ok (.ref span st.heap.length), { st with heap := st.heap ++ [pair (min a b) (max a b)] }) := by
  have hv : ∀ S : St, dispatch (table methods (k + 1)) .nil "%conv" [.str "%class_const", .str "Class__sr_3"] c S = (.ok (classVal span), S) := by
    intro S; with_unfolding_all rfl
  let S : St := { st with env := ("span", classVal span) :: [("a", .int a), ("b", .int b)], heap := st.heap ++ [pair (min a b) (max a b)] }
  rw [table_call (m := AnonymousSpan.«ordered») (st2 := S) (by with_unfolding_all rfl) rfl ?_]
  show denote (table methods (k + 1)) AnonymousSpan.«ordered».body c { st with env := [("a", .int a), ("b", .int b)] } = _
  rw [AnonymousSpan.Code.«ordered_eq»]
  by_cases h : a < b
  · have h1 : min a b = a := by omega
    have h2 : max a b = b := by omega
    simp [AnonymousSpan.Code.«ordered», rubym, hv, S, h, h1, h2, Env.lookup_cons, Env.set, evalBinOp, intBinOp, liftE, span_new]
  · have h1 : min a b = b := by omega
    have h2 : max a b = a := by omega
    simp [AnonymousSpan.Code.«ordered», rubym, hv, S, h, h1, h2, Env.lookup_cons, Env.set, evalBinOp, intBinOp, liftE, span_new]

/-- **width の仕様**: 大きいほうから小さいほうを引いた数を返す。途中で作った Struct は、ヒープの末尾に残る
（Spinel モードでは差が 64 ビットに収まるとき）。 -/
theorem width_call (a b : Int) (k : Nat) (c : Ctx) (st : St) (hm : Fits c.mode (max a b - min a b)) :
    table methods (k + 3) "width" [.int a, .int b] c st =
      (.ok (.int (max a b - min a b)), { st with heap := st.heap ++ [pair (min a b) (max a b)] }) := by
  let S : St := { st with env := ("s", .ref span st.heap.length) :: [("a", .int a), ("b", .int b)], heap := st.heap ++ [pair (min a b) (max a b)] }
  have hg : fieldsGet S.heap st.heap.length = some (recordFields ["low", "high"] [.int (min a b), .int (max a b)]) := by
    simp [S, fieldsGet, pair]
  have h1 := struct_reader_call (ms := methods) (k := k + 1) (c := c) (cls := span) (x := "low") (by with_unfolding_all rfl) hg
  have h2 := struct_reader_call (ms := methods) (k := k + 1) (c := c) (cls := span) (x := "high") (by with_unfolding_all rfl) hg
  rw [show Env.lookup _ ("@" ++ "low") = .int (min a b) from rfl] at h1
  rw [show Env.lookup _ ("@" ++ "high") = .int (max a b) from rfl] at h2
  rw [table_call (m := AnonymousSpan.«width») (st2 := S) (by with_unfolding_all rfl) rfl ?_]
  show denote (table methods (k + 2)) AnonymousSpan.«width».body c { st with env := [("a", .int a), ("b", .int b)] } = _
  rw [AnonymousSpan.Code.«width_eq»]
  simp only [S] at h1 h2
  simp [AnonymousSpan.Code.«width», rubym, S, Env.lookup_cons, Env.set, ordered_call, h1, h2,
    dispatch_ref (cls := span) (f := "low") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := span) (f := "high") _ _ (by simp) (by simp) (by simp), evalBinOp_sub hm, liftE_ok]

/-- **引数の順によらない**。 -/
theorem width_comm (a b : Int) : max a b - min a b = max b a - min b a := by omega

/-- **負にならない**。0 になるのは、2つが等しいときだけ。 -/
theorem width_nonneg (a b : Int) : 0 ≤ max a b - min a b ∧ (max a b - min a b = 0 ↔ a = b) := by omega

end SpinelSem.Specs.AnonymousSpan
