import SpinelSem.HeapLemmas

/-!
# `bin/balas spec` が作る証明のひな形の共通の補題（段階22）

`bin/balas spec FILE.rb Module` は、Ruby のファイル全体の出力の定理を `lean/SpinelSem/Specs/<Module>.lean` に書き出す。
その証明は、決めた fuel で評価器を `decide +kernel` で計算し、`program_output_of_run` で
「十分大きいすべての fuel で同じ結果」の形にする。ここにあるのはそのための補題だけで、意味論の定義は変えない。
-/

namespace SpinelSem

/-- `RunResult` の2つの欄（stdout と、止まった理由）が決まれば、`RunResult` が決まる。
（`RunResult` 自体には `DecidableEq` がないので、`decide` には欄ごとの等式を渡す） -/
theorem RunResult.eq_of_parts {r : RunResult} {s : String} {e : Option Error} (h : r.stdout = s ∧ r.error = e) :
    r = { stdout := s, error := e } := by
  cases r; simp_all

/-- **プログラム全体の出力の定理の形**: fuel `F` で計算した結果の stdout が `s`、止まった理由が `e`（fuel 切れでない）なら、
`F` 以上のすべての fuel で `runProgram` の結果は `{ stdout := s, error := e }`。 -/
theorem program_output_of_run {m : IntMode} {p : Program} {F : Nat} {s : String} {e : Option Error}
    (h : (runProgram m F p).stdout = s ∧ (runProgram m F p).error = e) (he : e ≠ some .outOfFuel) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel p = { stdout := s, error := e } :=
  runProgram_of_fuel (RunResult.eq_of_parts h) he

/-- 整数1つを `puts` した行は、DSL の `expected` と同じ。 -/
theorem expectedLines_int (v : Int) : expectedLines [.int v] = DSL.expected v := by
  simp [expectedLines, DSL.expected, Value.toS]

end SpinelSem
