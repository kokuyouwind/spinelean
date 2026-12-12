import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntMore
import SpinelSem.IntMoreLemmas

/-!
# tests/programs/int_more.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntMore.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntMore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntMore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntMore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_more.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntMore.program =
      { stdout := "7\n8\n7\n7\n7\n8\n49\n7\n1\ntrue\n7\n0\n7\n0\ntrue\nfalse\ntrue\nfalse\nfalse\n1\n3\n343\n4\n3.5\n\"21\"\n7\n-6\n-7\n-7\n-7\n8\n49\n-7\n1\ntrue\n-7\n0\n-7\n3.141592653589793\nfalse\nfalse\nfalse\ntrue\ntrue\n-1\n-7\n-343\n4\n-3.5\n\"-21\"\n0\n1\n0\n0\n0\n8\n0\n0\n1\ntrue\n0\n0\n0\n0\nfalse\nfalse\nfalse\nfalse\ntrue\n0\n0\n0\n0\n0.0\n\"0\"\n445\n3\n-1\n100\n0\n42\n3.5\n0.3333333333333333\n8\n9\n25\n1\n1\n-1\n-1\n\"ff\"\n\"z\"\n7\nInfinity\nmin argument must be less than or equal to max argument\ndivided by 0\nRangeError\ninvalid radix 1\nTypeError\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- **mod_pow の仕様**: e ≥ 0・m ≠ 0 で `mod_pow(b, e, m)`（`b.pow(e, m)`）は `b ** e % m`（Ruby の床除算の余り）を返し、
状態を変えない。大きな `b ** e` を作らずに計算しても、CRuby モードでも Spinel モードでも定義どおりの値になる。 -/
theorem mod_pow_call (ms : Methods) (hf : ms.find? "mod_pow" = some IntMore.«mod_pow») (b e m : Int) (k : Nat) (c : Ctx)
    (st : St) (he : 0 ≤ e) (hm : m ≠ 0) :
    table ms (k + 1) "mod_pow" [.int b, .int e, .int m] c st = (.ok (.int ((b ^ e.toNat).fmod m)), st) := by
  refine table_call_pure { st with env := [("b", .int b), ("e", .int e), ("m", .int m)] } hf rfl ?_ rfl
  rw [IntMore.Code.«mod_pow_eq»]
  simp only [IntMore.Code.«mod_pow», IntMore.«mod_pow», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, show ("e" == "b") = false by decide, show ("m" == "b") = false by decide,
    show ("m" == "e") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_pow_mod _ _ _ _ he hm]
  rfl

/-- **percent の仕様**: `percent(x)`（`x.clamp(0, 100)`）は x を 0 から 100 の間に収めた値を返し、状態を変えない。 -/
theorem percent_call (ms : Methods) (hf : ms.find? "percent" = some IntMore.«percent») (x : Int) (k : Nat) (c : Ctx)
    (st : St) :
    table ms (k + 1) "percent" [.int x] c st = (.ok (.int (max 0 (min x 100))), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } hf rfl ?_ rfl
  rw [IntMore.Code.«percent_eq»]
  simp only [IntMore.Code.«percent», IntMore.«percent», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, beq_self_eq_true,
    lit_run (fits_of_nonneg (m := c.mode) (n := 0) (by omega) (by omega)),
    lit_run (fits_of_nonneg (m := c.mode) (n := 100) (by omega) (by omega))]
  rw [dispatch_int (hb := by decide), evalSend_int_clamp _ _ _ (by omega)]
  rfl

end SpinelSem.Specs.IntMore
