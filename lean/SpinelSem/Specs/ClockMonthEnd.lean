import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.KernelRfl
import SpinelSem.FromRuby.ClockMonthEnd

/-!
# tests/programs/clock_month_end.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ClockMonthEnd.Code.<メソッド名>`）と、
それが評価器と一致すること（`ClockMonthEnd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ClockMonthEnd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ClockMonthEnd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/clock_month_end.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ClockMonthEnd.program =
      { stdout := "usage: clock_month_end now\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 月末の日付は、いつ動かしても正しい

2028年（うるう年）の各月の、最後のナノ秒に時計を合わせた 12 通りで動かす。`month_end(now)` は、どの時刻でも、いまと同じ月の、
今日かそれより後の日で、その翌日は 1 日になる（`program_output_input`）。12月から次の年への繰り上がりと、2月29日を含む。
`Time.now` はローカル時間の値を作るので、環境の時差は 0 に決めておく。
-/

/-- 2028年の2月から2029年の1月までの、各月の1日 0:00:00（UTC）の1ナノ秒前。1970年からのナノ秒。 -/
def instants : List Nat :=
  [1832976000, 1835481600, 1838160000, 1840752000, 1843430400, 1846022400, 1848700800, 1851379200, 1853971200, 1856649600, 1859241600,
    1861920000].map (· * 1000000000 - 1)

/-- 引数 `now` を渡し、時計が `n` を返す環境での出力の、計算による検査。 -/
def check (n : Nat) : Bool :=
  outputOk .cruby 100 (ClockMonthEnd.programWith { args := ["now"], clock := [n] }) "true\ntrue\n1\n".toList none &&
    outputOk .spinel 100 (ClockMonthEnd.programWith { args := ["now"], clock := [n] }) "true\ntrue\n1\n".toList none

/-! カーネルが計算の途中の項を覚えておく量を抑えるため、6つずつの定理に分ける。 -/

theorem checked0 : (instants.take 6).all check = true := by kernel_rfl
theorem checked1 : (instants.drop 6).all check = true := by kernel_rfl

theorem checked : instants.all check = true := by
  rw [← List.take_append_drop 6 instants, List.all_append, checked0, checked1, Bool.and_self]

/-! ### 任意の入力で起動したとき -/

/-- 時差は 0。引数も時計の列もないか、引数が `now` で、時計が月末のどれかを返す。標準入力・環境変数・乱数の列は何でもよい。 -/
def InputOk (_m : IntMode) (i : ProgramInput) : Prop :=
  i.zone = 0 ∧ ((i.args = [] ∧ i.clock = []) ∨ (i.args = ["now"] ∧ ∃ n ∈ instants, i.clock = [n]))

/-- 引数がなければ使い方、あれば3つの検査の結果。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := if i.args = [] then "usage: clock_month_end now\n" else "true\ntrue\n1\n", error := none }

/-- **2028年のどの月の最後のナノ秒に動かしても、月末の日付は正しい**。 -/
theorem program_output_input : ProgramOutputInput ClockMonthEnd.programWith InputOk inputOutput := by
  rintro m ⟨args, stdin, env, zone, random, clock⟩ ⟨hz, ⟨ha, hr⟩ | ⟨ha, n, hn, hr⟩⟩ <;> obtain rfl : zone = 0 := hz
  · obtain rfl : args = [] := ha
    obtain rfl : clock = [] := hr
    exact program_output m
  · obtain rfl : args = ["now"] := ha
    obtain rfl : clock = _ := hr
    have hc := List.all_eq_true.mp checked n hn
    rw [check, Bool.and_eq_true] at hc
    exact program_output_of_run (output_of_outputOk (outputOk_cases hc.1 hc.2 m)) (by simp)

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { args := ["now"], clock := [1835481599999999999] }, { args := ["now"], clock := [1861919999999999999] }] : List ProgramInput), InputOk m i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, .inr ⟨rfl, 1835481599999999999, by decide, rfl⟩⟩, ⟨rfl, .inr ⟨rfl, 1861919999999999999, by decide, rfl⟩⟩⟩

end SpinelSem.Specs.ClockMonthEnd
