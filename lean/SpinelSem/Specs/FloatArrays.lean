import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatArrays

/-!
# tests/programs/float_arrays.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatArrays.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatArrays.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatArrays.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatArrays

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_arrays.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatArrays.program =
      { stdout := "[3, 1.5]\n[-4, -0.5]\n[-4, 0.5]\n[9, 0.09999999999999995]\n[0, 5.0]\n[-1, Infinity]\n2:15.25\nZeroDivisionError: divided by 0\nZeroDivisionError: divided by 0\nFloatDomainError: NaN\nFloatDomainError: Infinity\nTypeError: String can't be coerced into Float\n[2.0, 1.5]\n[2.5, 1.5]\nTypeError: can't convert nil into Float\nTypeError: can't convert true into Float\n[1.5, 0]\n[-0.0, 0]\n[1.5, 0]\n[1.5, 3.141592653589793]\n[0.0, 3.141592653589793]\n[Infinity, 3.141592653589793]\n[3, 0]\n[-3, 0]\n[3, 0]\n[3, 3.141592653589793]\n[0, 0]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! ### Float の `divmod` の商（docs/decisions/2026-12-13-float-arrays.md）

`Float#divmod` の本体は `[self.%divmod_q(w), self.%divmod_r(w)]`。商は Integer#divmod の Float の商と同じ `floDivmodQ`、
余りは `floatMod` で、どちらもモードによらず CRuby の符号の合わせ方で求める（Spinel の `sp_flo_divmod` も同じ）。 -/

/-- Float の w なら、`divmod` の商は CRuby の `flodivmod` の商（`floDivmodQ`）を Integer にしたもの。 -/
theorem evalSend_float_divmod_q_float (mode : IntMode) (x y q : Float.Model)
    (h : floDivmodQ true x y = some q) :
    evalSend mode (.float x) "%divmod_q" [.float y] = floatToInt mode .trunc q := by
  show floatDivmodQE mode x (.float y) = _
  simp [floatDivmodQE, h]

/-- Integer の w は倍精度にしてから同じ商を求める（`flo_divmod` と同じ）。 -/
theorem evalSend_float_divmod_q_int (mode : IntMode) (x : Float.Model) (b : Int) :
    evalSend mode (.float x) "%divmod_q" [.int b] = floatDivmodQE mode x (.float (intToFloat b)) := rfl

/-- Float の w なら、`divmod` の余りは CRuby の `Float#%`（`floatMod true`）の値。 -/
theorem evalSend_float_divmod_r_float (mode : IntMode) (x y m : Float.Model) (h : floatMod true x y = some m) :
    evalSend mode (.float x) "%divmod_r" [.float y] = .ok (.float m) := by
  show floatDivmodRE mode x (.float y) = _
  simp [floatDivmodRE, h]

/-- 0 の w は ZeroDivisionError（`1.0 % 0.0` は NaN だが、`divmod` は例外になる）。 -/
theorem evalSend_float_divmod_q_zero (mode : IntMode) (x y : Float.Model) (hn : y.isNaN = false) (hz : isZero y = true) :
    evalSend mode (.float x) "%divmod_q" [.float y] = .error (.exc "ZeroDivisionError" "divided by 0") := by
  show floatDivmodQE mode x (.float y) = _
  simp [floatDivmodQE, floDivmodQ, hn, hz]

end SpinelSem.Specs.FloatArrays
