import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TrimmedReading
import SpinelSem.FloatLemmas

/-!
# tests/programs/trimmed_reading.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TrimmedReading.Code.<メソッド名>`）と、
それが評価器と一致すること（`TrimmedReading.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TrimmedReading.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TrimmedReading

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/trimmed_reading.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TrimmedReading.program =
      { stdout := "0.3\n10.6\n-0.0\n1.0e+20\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 15 桁に丸めた計測値

`round(15)` は、CRuby では有理数の計算、Spinel では10進の正確な丸めで、値が違うことがある（`Specs/FloatRound15.lean`）。
どちらで動かしても、例外にならず Float を返すことを示す。

- `floatRoundN_pos_float`: 1 ≦ n < 2^31 の `round(n)` は、どのモードでも、どんな Float（NaN・無限大も）でも Float を返す
- `trimmed_float`: `trimmed(reading)` は、どんな Float の reading でも、状態を変えずに Float を返す
-/

/-- **1 ≦ n < 2^31 の `round(n)` は Float を返す**（どのモード・どの Float でも）。 -/
theorem floatRoundN_pos_float (mode : IntMode) (x : Float.Model) (nd : Int) (h1 : 1 ≤ nd) (h2 : nd < 2147483648) :
    ∃ r, floatRoundN mode x nd = .ok (.float r) := by
  unfold floatRoundN
  have ha : -2147483648 ≤ nd ∧ nd < 2147483648 := by omega
  have hp : 0 < nd := by omega
  have h0 : ¬ nd = 0 := by omega
  have hn : ¬ nd < 0 := by omega
  by_cases hz : isZero x = true
  · exact ⟨x, by simp [ha, hz, hp]⟩
  · cases mode <;> simp [ha, hz, h0, hn]

/-- **`trimmed(reading)` の仕様**: どんな Float の `reading` でも、例外にならず Float を返し、状態を変えない。 -/
theorem trimmed_float (x : Float.Model) (k : Nat) (c : Ctx) (st : St) (ms : Methods)
    (hms : ms.find? "trimmed" = some TrimmedReading.«trimmed») :
    ∃ r, floatRoundN c.mode x 15 = .ok (.float r) ∧
      table ms (k + 1) "trimmed" [.float x] c st = (.ok (.float r), st) := by
  obtain ⟨r, hr⟩ := floatRoundN_pos_float c.mode x 15 (by decide) (by decide)
  have hs : evalSend c.mode (.float x) "round" [.int 15] = .ok (.float r) := hr
  refine ⟨r, hr, ?_⟩
  refine table_call_pure { st with env := [("reading", .float x)] } (m := TrimmedReading.«trimmed») hms rfl ?_ rfl
  rw [TrimmedReading.Code.«trimmed_eq»]
  simp [rubym, TrimmedReading.Code.«trimmed», TrimmedReading.«trimmed», Env.lookup_cons, hs, dispatch_float, liftE,
    lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 15)]

end SpinelSem.Specs.TrimmedReading
