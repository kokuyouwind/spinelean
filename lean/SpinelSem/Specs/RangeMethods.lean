import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeMethods
import SpinelSem.RangeMoreLemmas

/-!
# tests/programs/range_methods.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeMethods.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeMethods.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeMethods.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeMethods

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_methods.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeMethods.program =
      { stdout := "true\nfalse\n1\n0\ntrue\nfalse\n5\n[3, 4, 5]\ntrue\n[3, 4, 5]\n[10, 100]\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **clash? の仕様**: `clash?(a, b, c, d)` は、半開区間 `[a, b)` と `[c, d)` がどちらも空でなく、`a < d` かつ `c < b` のとき
（重なる整数があるとき）だけ true を返し、状態を変えない（どちらのモードでも）。 -/
theorem clash_call (ms : Methods) (hf : ms.find? "clash?" = some RangeMethods.«clash?») (a b c d : Int)
    (n : Nat) (cx : Ctx) (st : St) :
    table ms (n + 1) "clash?" [.int a, .int b, .int c, .int d] cx st =
      (.ok (.bool (decide (a < b ∧ c < d ∧ a < d ∧ c < b))), st) := by
  refine table_call_pure' hf rfl ⟨{ st with env := [("a", .int a), ("b", .int b), ("c", .int c), ("d", .int d)] }, ?_, rfl, rfl⟩
  rw [RangeMethods.Code.«clash?_eq»]
  simp only [RangeMethods.Code.«clash?», RubyM.bind_run, var_run, bindO_ok]
  simp [RangeMethods.«clash?», Env.lookup, List.lookup, rangeM_run, bindO]
  rw [dispatch_range _ _ _ _ _ _ (by simp)]
  simp [liftE, evalSend_range_overlap, rangeOverlapInt_excl]

/-- **clash? は重なる整数があるかと同じ**: `[a, b)` と `[c, d)` に共通の整数があることと、`clash?` の条件は同じ。 -/
theorem clash_iff (a b c d : Int) :
    (a < b ∧ c < d ∧ a < d ∧ c < b) ↔ ∃ t : Int, a ≤ t ∧ t < b ∧ c ≤ t ∧ t < d := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨max a c, by omega, by omega, by omega, by omega⟩
  · intro ⟨t, h1, h2, h3, h4⟩
    omega

/-- **hits の仕様**: `hits(n, k)` は、k が 1 から n までに入れば 1、入らなければ 0 を返し、状態を変えない（どちらのモードでも）。 -/
theorem hits_call (ms : Methods) (hf : ms.find? "hits" = some RangeMethods.«hits») (n k : Int)
    (fuel : Nat) (cx : Ctx) (st : St) :
    table ms (fuel + 1) "hits" [.int n, .int k] cx st = (.ok (.int (if 1 ≤ k ∧ k ≤ n then 1 else 0)), st) := by
  refine table_call_pure' hf rfl ⟨{ st with env := [("n", .int n), ("k", .int k)] }, ?_, rfl, rfl⟩
  rw [RangeMethods.Code.«hits_eq»]
  simp only [RangeMethods.Code.«hits», RubyM.bind_run, var_run, bindO_ok]
  simp [RangeMethods.«hits», Env.lookup, List.lookup, rangeM_run, lit_run (fits_of_nonneg (by decide) (by decide) : Fits cx.mode 1), bindO]
  rw [dispatch_range _ _ _ _ _ _ (by simp)]
  simp [liftE, evalSend_range_count_int]

/-- **same_span? の仕様**: `same_span?(a, b, c, d)` は、両端がそれぞれ等しいときだけ true を返し、状態を変えない。 -/
theorem same_span_call (ms : Methods) (hf : ms.find? "same_span?" = some RangeMethods.«same_span?») (a b c d : Int)
    (n : Nat) (cx : Ctx) (st : St) :
    table ms (n + 1) "same_span?" [.int a, .int b, .int c, .int d] cx st =
      (.ok (.bool (a == c && b == d)), st) := by
  refine table_call_pure' hf rfl ⟨{ st with env := [("a", .int a), ("b", .int b), ("c", .int c), ("d", .int d)] }, ?_, rfl, rfl⟩
  rw [RangeMethods.Code.«same_span?_eq»]
  simp only [RangeMethods.Code.«same_span?», RubyM.bind_run, var_run, bindO_ok]
  simp [RangeMethods.«same_span?», Env.lookup, List.lookup, rangeM_run, bindO]
  rw [dispatch_range _ _ _ _ _ _ (by simp)]
  simp [liftE, evalSend_range_eql]

end SpinelSem.Specs.RangeMethods
