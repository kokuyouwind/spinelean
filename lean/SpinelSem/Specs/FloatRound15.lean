import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatRound15
import SpinelSem.FloatModLemmas

/-!
# tests/programs/float_round_digits15.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output_cruby`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatRound15.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatRound15.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatRound15.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatRound15

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_round_digits15.rb 全体の出力**（CRuby モード） -/
theorem program_output_cruby :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel FloatRound15.program =
      { stdout := "0.1\n1.234567890123457\n7.1100723113607e-09\n1.0e-20\n6.865822965589029e-15\n2.0667484505923977e-303\n0.0\n10.6\n-10.18439979373398\n3.0e-318\n0.00871121103164255\n", error := none } :=
  program_output_of_run (F := 100) (by decide +kernel) (by simp)

-- Spinel モードでは意味論の対象外なので、全体の出力の定理は CRuby モードだけ（Float#round with 15 or more digits (Spinel rounds by decimal conversion, not by Rational)）

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem SpinelSem.FromRuby

/-!
### 段階15: 15 桁以上の `Float#round(n)`（CRuby の有理数の経路）

docs/decisions/2026-12-01-do-while-round15.md。`tests/programs/float_round_digits15.rb` の出力を CRuby モードで示し、
Spinel モードでは意味論の対象外になること（Spinel は別の計算で CRuby と違う値を返すことがある。
reports/2026-12-01-float-round-15-digits.md）を示す。
-/

/-- `10.6.round(15)` は `10.6`（CRuby モード）。正確な値は `10.5999999999999996...` で、16 桁目から先を四捨五入すると
`10.600000000000000` になり、それに最も近い倍精度は `10.6` 自身。 -/
theorem round15_10_6 : floatRoundN .cruby (floatLit 106 (-1)) 15 = .ok (.float (floatLit 106 (-1))) := by
  have h : floatRoundDigits (floatLit 106 (-1)) 15 = floatLit 106 (-1) := by decide +kernel
  have hz : isZero (floatLit 106 (-1)) = false := by decide +kernel
  simp [floatRoundN, hz, h]

/-- `-10.184399793733979.round(15)` は CRuby では `-10.18439979373398`（もとの値と違う）。
四捨五入した有理数 `-10184399793733979 / 10^15` の分子は 2^53 を超える Fixnum で、CRuby は分子を倍精度に直してから
割る（`fix_fdiv_double`）ので、正確な値の最近接（= もとの値）にならない。意味論はこの計算の手順を写している。 -/
theorem round15_cruby_double_rounding :
    floatRoundN .cruby (-(floatLit 10184399793733979 (-15))) 15 = .ok (.float (-(floatLit 1018439979373398 (-14)))) ∧
      floatLit 10184399793733979 (-15) ≠ floatLit 1018439979373398 (-14) := by
  have h : floatRoundDigits (-(floatLit 10184399793733979 (-15))) 15 = -(floatLit 1018439979373398 (-14)) := by
    decide +kernel
  have hz : isZero (-(floatLit 10184399793733979 (-15))) = false := by decide +kernel
  refine ⟨by simp [floatRoundN, hz, h], by decide +kernel⟩

/-- Spinel モードでは、有理数の経路に入る `round(n)`（`n ≥ 15`）は意味論の対象外。 -/
theorem round15_spinel_out_of_model : ∃ msg, floatRoundN .spinel (floatLit 106 (-1)) 15 = .error (.outOfModel msg) := by
  have hz : isZero (floatLit 106 (-1)) = false := by decide +kernel
  have hu : usesRationalRound (floatLit 106 (-1)) 15 = true := by decide +kernel
  exact ⟨"Float#round with 15 or more digits (Spinel rounds by decimal conversion, not by Rational)",
    by simp [floatRoundN, hz, hu]⟩

end SpinelSem.Specs.FloatRound15
