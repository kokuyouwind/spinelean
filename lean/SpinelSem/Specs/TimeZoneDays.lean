import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.TimeZoneDays

/-!
# tests/programs/time_zone_days.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TimeZoneDays.Code.<メソッド名>`）と、
それが評価器と一致すること（`TimeZoneDays.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TimeZoneDays.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TimeZoneDays

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/time_zone_days.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TimeZoneDays.program =
      { stdout := "86400\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 環境の時差によらない日の長さ

`day_length(2024, 2, 28)` は、ローカル時間の2月29日0時と28日0時の差を秒で返す。環境の時差が、いま世界で使われているどの値でも 86400 になる
（`program_output_input`）。環境の時差が実行の間ずっと同じ、という前提（docs/decisions/2026-12-25-time-zone-input.md）の下での定理で、
夏時間に切り替わる日の長さについては何も言わない。

時差を並べたのは、カーネルに1つずつ計算させるため。引き算の結果が int64 に収まるかの検査は、時差が変数のままでは計算が進まない。
計算の途中に検査がない2行目は、任意の時差で示せる（`offset_any`）。
-/

/-- いま世界で使われている標準時の時差（夏時間のものも含む）。UTC からの差を分で書いたもの。 -/
def offsets : List Int :=
  [-720, -660, -600, -570, -540, -480, -420, -360, -300, -240, -210, -180, -150, -120, -60, 0, 60, 120, 180, 210, 240, 270, 300, 330, 345, 360,
    390, 420, 480, 525, 540, 570, 600, 630, 660, 720, 765, 780, 825, 840]

/-- ファイルの定義の後で、`p Time.at(0).utc_offset` だけを時差 `z` の環境で動かすプログラム。 -/
def askOffset (z : Int) : Program :=
  TimeZoneDays.program.take 8 ++
    [.expr (.seq (.constSet "$%zone" (.int z)) (.pOut [.send (.call "Time__sr.at" [.int 0, .sym "keep"]) "utc_offset" []]))]

/-- **`Time.at(0).utc_offset` は、どの時差の環境でも、その時差を返す** -/
theorem offset_any (m : IntMode) (z : Int) :
    runProgramRaw m 100 (askOffset z) = { stdout := toString z ++ "\n", error := none } := by
  cases m <;> exact Eq.refl _

/-! ### 任意の入力で起動したとき -/

/-- 環境の時差が、いま使われているもののどれかである。引数・標準入力・環境変数は何でもよい（このプログラムは読まない）。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  i.zone ∈ offsets.map (· * 60)

/-- 時差によらない1日の長さと、環境の時差。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := String.ofList ("86400\n".toList ++ (toString i.zone ++ "\n").toList), error := none }

/-- 時差 `z` 分の環境での出力の、計算による検査。 -/
def check (z : Int) : Bool :=
  outputOk .cruby 100 (TimeZoneDays.programWith { zone := z * 60 }) ("86400\n".toList ++ (toString (z * 60) ++ "\n").toList) none &&
    outputOk .spinel 100 (TimeZoneDays.programWith { zone := z * 60 }) ("86400\n".toList ++ (toString (z * 60) ++ "\n").toList) none

/-! カーネルが計算の途中の項を覚えておく量を抑えるため、5つずつの定理に分ける。 -/

theorem checked0 : ((offsets.drop 0).take 5).all check = true := by kernel_rfl
theorem checked1 : ((offsets.drop 5).take 5).all check = true := by kernel_rfl
theorem checked2 : ((offsets.drop 10).take 5).all check = true := by kernel_rfl
theorem checked3 : ((offsets.drop 15).take 5).all check = true := by kernel_rfl
theorem checked4 : ((offsets.drop 20).take 5).all check = true := by kernel_rfl
theorem checked5 : ((offsets.drop 25).take 5).all check = true := by kernel_rfl
theorem checked6 : ((offsets.drop 30).take 5).all check = true := by kernel_rfl
theorem checked7 : ((offsets.drop 35).take 5).all check = true := by kernel_rfl

theorem checked : offsets.all check = true := by
  rw [show offsets = (offsets.drop 0).take 5 ++ ((offsets.drop 5).take 5 ++ ((offsets.drop 10).take 5 ++ ((offsets.drop 15).take 5 ++
    ((offsets.drop 20).take 5 ++ ((offsets.drop 25).take 5 ++ ((offsets.drop 30).take 5 ++ (offsets.drop 35).take 5)))))) from rfl]
  simp only [List.all_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, Bool.and_self]

/-- **使われているどの時差の環境でも、2024年2月28日は 86400 秒**。 -/
theorem program_output_input : ProgramOutputInput TimeZoneDays.programWith InputOk inputOutput := by
  intro m i h
  obtain ⟨z, hz, he⟩ := List.mem_map.mp h
  have hc := List.all_eq_true.mp checked z hz
  rw [check, he, Bool.and_eq_true] at hc
  exact program_output_of_run (output_of_outputOk (outputOk_cases hc.1 hc.2 m)) (by simp)

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { zone := 32400 }, { zone := -12600 }] : List ProgramInput), InputOk m i := by
  simp [InputOk, offsets]

end SpinelSem.Specs.TimeZoneDays
