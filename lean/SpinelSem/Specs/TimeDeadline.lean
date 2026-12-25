import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TimeDeadline
import SpinelSem.KernelRfl

/-!
# tests/programs/time_deadline.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TimeDeadline.Code.<メソッド名>`）と、
それが評価器と一致すること（`TimeDeadline.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TimeDeadline.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TimeDeadline

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/time_deadline.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TimeDeadline.program =
      { stdout := "29\n30\n[Time, Deadline]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 月の最後の1秒

`Deadline.end_of(year, month)` は、次の月の初めから1秒引いて、`Deadline` のオブジェクトにする。`Time#-` が返すのは Time なので、`at` で作り直している。
2024 年の6つの月（12月を含む）と、2023 年（ふつうの年）・2000 年（400 で割れるうるう年）・2100 年（100 で割れるふつうの年）の2月で、最後の日と秒が正しく、
クラスが `Deadline` になることを示す（`end_of_checked`）。環境の時差は何でもよい。途中の `at` は環境の時差の Time を作るが、時差で変わるものは読まない。
-/

/-- ファイルの定義の後で、`t = Deadline.end_of(y, m); p([t.day, t.sec, t.is_a?(Deadline)])` だけを時差 `z` の環境で動かすプログラム。 -/
def askEnd (z y m : Int) : Program :=
  TimeDeadline.program.dropLast.dropLast.dropLast ++
    [.expr (.seq (.constSet "$%zone" (.int z)) (.seq (.assign "t" (.call "Deadline.end_of" [.int y, .int m]))
      (.pOut [.arr [.send (.var "t") "day" [], .send (.var "t") "sec" [], .isA (.var "t") "Deadline"]])))]

/-- 確かめる年と月と、その月の最後の日。 -/
def months : List (Int × Int × Int) :=
  [(2024, 1, 31), (2024, 2, 29), (2024, 4, 30), (2024, 7, 31), (2024, 11, 30), (2024, 12, 31), (2023, 2, 28), (2000, 2, 29), (2100, 2, 28)]

/-- 月の並び `ds` の、月ごとの出力。環境の時差の関数として書く。 -/
def outputs (mode : IntMode) (ds : List (Int × Int × Int)) : Int → List RunResult :=
  fun z => ds.map fun d => runProgramRaw mode 100 (askEnd z d.1 d.2.1)

/-- どの月でも、最後の日の 59 秒で、クラスが `Deadline` のときの出力。 -/
def expected (ds : List (Int × Int × Int)) : Int → List RunResult :=
  fun _ => ds.map fun d => { stdout := "[" ++ toString d.2.2 ++ ", 59, true]\n", error := none }

/-! カーネルが計算の途中の項を覚えておく量を抑えるため、3つずつの定理に分ける。 -/

theorem cruby0 : outputs .cruby ((months.drop 0).take 3) = expected ((months.drop 0).take 3) := by kernel_rfl
theorem cruby1 : outputs .cruby ((months.drop 3).take 3) = expected ((months.drop 3).take 3) := by kernel_rfl
theorem cruby2 : outputs .cruby ((months.drop 6).take 3) = expected ((months.drop 6).take 3) := by kernel_rfl
theorem spinel0 : outputs .spinel ((months.drop 0).take 3) = expected ((months.drop 0).take 3) := by kernel_rfl
theorem spinel1 : outputs .spinel ((months.drop 3).take 3) = expected ((months.drop 3).take 3) := by kernel_rfl
theorem spinel2 : outputs .spinel ((months.drop 6).take 3) = expected ((months.drop 6).take 3) := by kernel_rfl

/-- **`months` のどの月でも、`Deadline.end_of` は月の最後の日の 59 秒を指す `Deadline` を返す**（環境の時差 `z` によらない） -/
theorem end_of_checked (mode : IntMode) (z y m day : Int) (h : (y, m, day) ∈ months) :
    runProgramRaw mode 100 (askEnd z y m) = { stdout := "[" ++ toString day ++ ", 59, true]\n", error := none } := by
  have part (n : Nat) (hn : (y, m, day) ∈ (months.drop n).take 3)
      (e : outputs mode ((months.drop n).take 3) = expected ((months.drop n).take 3)) :
      runProgramRaw mode 100 (askEnd z y m) = { stdout := "[" ++ toString day ++ ", 59, true]\n", error := none } := by
    have e := congrFun e z
    simp only [outputs, expected, List.map_inj_left] at e
    exact e (y, m, day) hn
  rw [show months = (months.drop 0).take 3 ++ ((months.drop 3).take 3 ++ (months.drop 6).take 3) from rfl] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h
  · exact part 0 h (match mode with | .cruby => cruby0 | .spinel => spinel0)
  · exact part 3 h (match mode with | .cruby => cruby1 | .spinel => spinel1)
  · exact part 6 h (match mode with | .cruby => cruby2 | .spinel => spinel2)

end SpinelSem.Specs.TimeDeadline
