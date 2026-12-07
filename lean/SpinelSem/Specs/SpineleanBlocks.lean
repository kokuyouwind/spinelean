import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SpineleanBlocks

/-!
# tests/spinelean_add/blocks.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SpineleanBlocks.Code.<メソッド名>`）と、
それが評価器と一致すること（`SpineleanBlocks.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SpineleanBlocks.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SpineleanBlocks

open SpinelSem SpinelSem.FromRuby

/-- **tests/spinelean_add/blocks.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SpineleanBlocks.program =
    { stdout := "30\n40\n108\n", error := none }

/-- トップレベルの文の時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := SpineleanBlocks.«twice» :: SpineleanBlocks.«pair» :: SpineleanBlocks.«Box».toMethods ++ []

/-! ### トップレベルの文ごとの状態（意味論で計算したもの） -/

/-- トップレベルの文を実行する前の状態 -/
def st0 : St :=
  { env := [], out := [], heap := [], frames := [] }

/-- 1 番目の文（25 行目 `pair(3).each { |v| puts v * 10 }`）の 1 番目の呼び出しの後の状態 -/
def st0_1b : St :=
  { env := [], out := [], heap := [(.arr [(.int 3), (.int 4)])], frames := [] }

/-- 1 番目の文（25 行目 `pair(3).each { |v| puts v * 10 }`）の後の状態 -/
def st1 : St :=
  { env := [], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)])], frames := [] }

/-- 2 番目の文（26 行目 `total = 0`）の後の状態 -/
def st2 : St :=
  { env := [("total", (.int 0))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)])], frames := [] }

/-- 3 番目の文（27 行目 `add = proc { |v| total = total + v }`）の後の状態 -/
def st3 : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 0)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))])], frames := [] }

/-- 4 番目の文（28 行目 `twice(10, &add)`）の 1 番目の呼び出しの後の状態 -/
def st3_1b : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 21)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))])], frames := [] }

/-- 5 番目の文（29 行目 `twice(20) { |v| total = total + v * 2 }`）の 1 番目の呼び出しの前の状態 -/
def st4_1a : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 21)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))]), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2))))) [("total", (.ref "%cell" 1))])], frames := [] }

/-- 5 番目の文（29 行目 `twice(20) { |v| total = total + v * 2 }`）の 1 番目の呼び出しの後の状態 -/
def st4_1b : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 103)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))]), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2))))) [("total", (.ref "%cell" 1))])], frames := [] }

/-- 6 番目の文（30 行目 `Box.new(5).apply(&add)`）の 2 番目の呼び出しの後の状態 -/
def st5_2b : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 108)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))]), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2))))) [("total", (.ref "%cell" 1))])], frames := [] }

/-- 7 番目の文（31 行目 `puts total`）の後の状態 -/
def st7 : St :=
  { env := [("add", (.ref "Proc" 2)), ("total", (.ref "%cell" 1))], out := ["108\n", "40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)]), (.cell (.int 108)), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.var "v")))) [("total", (.ref "%cell" 1))]), (.proc false ["v"] ((.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2))))) [("total", (.ref "%cell" 1))])], frames := [] }

/-! ### トップレベルの文ごとの仕様

`Step<i>`: i 番目の文の前の状態で文を実行した結果。`Call<i>`・`Call<i>_<j>`: i 番目の文の中の（j 番目の）呼び出しの結果。
メソッドを呼ばない文の `Step<i>` は自動で証明した（`step<i>`）。呼び出しの形の文（`f(...)`・`obj.f(...)`・`C.new(...)`・
ブロックつきの `f(...) { ... }`・`obj.f(...) { ... }` と、それを `x = ...`・`puts ...` にしたもの）の `Step<i>` は
`Call<i>` から自動で出る（`step<i>_of_call`）。呼び出しが式の中に入れ子になった文（`puts f(x) + 1`・`s.push(2).push(3)` など）の
`Step<i>` は、文の中の呼び出しごとの仕様 `Call<i>_<j>`（j は評価の順）から自動で出る（`step<i>_of_calls`）。
組み込みのメソッドへのブロックつきの呼び出し（`f(x).each { ... }`）と `&` で Proc を渡す呼び出し（`f(xs, &pr)`）も同じ。
手で書くのは、残りの `Step<i>` と `Call<i>`・`Call<i>_<j>` の証明だけ。 -/

/-- 1 番目の文（25 行目 `pair(3).each { |v| puts v * 10 }`）の仕様: 状態 `st0` で実行すると、`.ok (.ref "Array" 0)` で状態 `st1` になる。 -/
def Step1 (m : IntMode) : Prop :=
  TopStep m methods (.sendBlock (.call "pair" [(.int 3)]) "each" [] ["v"] ["v"] (.puts [(.binop .mul (.var "v") (.int 10))]))
    st0 (.ok (.ref "Array" 0), st1)

/-- 1 番目の文の 1 番目（評価の順）の 呼び出し `pair` の仕様: 状態 `st0` で引数 (.int 3) で呼ぶと、`.ok (.ref "Array" 0)` で状態 `st0_1b` になる。 -/
def Call1_1 (m : IntMode) : Prop :=
  TopCall m methods "pair" [(.int 3)] st0 (.ok (.ref "Array" 0), st0_1b)

/-- 2 番目の文（26 行目 `total = 0`）の仕様: 状態 `st1` で実行すると、`.ok (.int 0)` で状態 `st2` になる。 -/
def Step2 (m : IntMode) : Prop :=
  TopStep m methods (.cassign "total" (.int 0))
    st1 (.ok (.int 0), st2)

/-- 3 番目の文（27 行目 `add = proc { |v| total = total + v }`）の仕様: 状態 `st2` で実行すると、`.ok (.ref "Proc" 2)` で状態 `st3` になる。 -/
def Step3 (m : IntMode) : Prop :=
  TopStep m methods (.assign "add" (.procLit false ["v"] ["total"] (.cassign "total" (.binop .add (.cvar "total") (.var "v")))))
    st2 (.ok (.ref "Proc" 2), st3)

/-- 4 番目の文（28 行目 `twice(10, &add)`）の仕様: 状態 `st3` で実行すると、`.ok (.int 21)` で状態 `st3_1b` になる。 -/
def Step4 (m : IntMode) : Prop :=
  TopStep m methods (.callProc "twice" [(.int 10)] (.var "add"))
    st3 (.ok (.int 21), st3_1b)

/-- 4 番目の文の 1 番目（評価の順）の Proc を `&` で渡す呼び出し `twice`（メソッド表では `twice&proc`。1つ目の引数は渡す Proc） の仕様: 状態 `st3` で引数 (.ref "Proc" 2), (.int 10) で呼ぶと、`.ok (.int 21)` で状態 `st3_1b` になる。 -/
def Call4_1 (m : IntMode) : Prop :=
  TopCall m methods "twice&proc" [(.ref "Proc" 2), (.int 10)] st3 (.ok (.int 21), st3_1b)

/-- 5 番目の文（29 行目 `twice(20) { |v| total = total + v * 2 }`）の仕様: 状態 `st3_1b` で実行すると、`.ok (.int 103)` で状態 `st4_1b` になる。 -/
def Step5 (m : IntMode) : Prop :=
  TopStep m methods (.callProc "twice" [(.int 20)] (.procLit false ["v"] ["total"] (.cassign "total" (.binop .add (.cvar "total") (.binop .mul (.var "v") (.int 2))))))
    st3_1b (.ok (.int 103), st4_1b)

/-- 5 番目の文の 1 番目（評価の順）の Proc を `&` で渡す呼び出し `twice`（メソッド表では `twice&proc`。1つ目の引数は渡す Proc） の仕様: 状態 `st4_1a` で引数 (.ref "Proc" 3), (.int 20) で呼ぶと、`.ok (.int 103)` で状態 `st4_1b` になる。 -/
def Call5_1 (m : IntMode) : Prop :=
  TopCall m methods "twice&proc" [(.ref "Proc" 3), (.int 20)] st4_1a (.ok (.int 103), st4_1b)

/-- 6 番目の文（30 行目 `Box.new(5).apply(&add)`）の仕様: 状態 `st4_1b` で実行すると、`.ok (.int 108)` で状態 `st5_2b` になる。 -/
def Step6 (m : IntMode) : Prop :=
  TopStep m methods (.sendProc (.new "Box" [(.int 5)]) "apply" [] (.var "add"))
    st4_1b (.ok (.int 108), st5_2b)

/-- 6 番目の文の 1 番目（評価の順）の `Box.new` が呼ぶ `Box#initialize`（1つ目の引数は空のオブジェクト） の仕様: 状態 `st4_1b` で引数 (.obj "Box" []), (.int 5) で呼ぶと、`.ok (.obj "Box" [("@v", (.int 5))])` で状態 `st4_1b` になる。 -/
def Call6_1 (m : IntMode) : Prop :=
  TopCall m methods "Box#initialize" [(.obj "Box" []), (.int 5)] st4_1b (.ok (.obj "Box" [("@v", (.int 5))]), st4_1b)

/-- 6 番目の文の 2 番目（評価の順）の Proc を `&` で渡すメソッドの呼び出し `Box#apply`（メソッド表では `Box#apply&proc`。引数は渡す Proc、レシーバの順） の仕様: 状態 `st4_1b` で引数 (.ref "Proc" 2), (.obj "Box" [("@v", (.int 5))]) で呼ぶと、`.ok (.int 108)` で状態 `st5_2b` になる。 -/
def Call6_2 (m : IntMode) : Prop :=
  TopCall m methods "Box#apply&proc" [(.ref "Proc" 2), (.obj "Box" [("@v", (.int 5))])] st4_1b (.ok (.int 108), st5_2b)

/-- 7 番目の文（31 行目 `puts total`）の仕様: 状態 `st5_2b` で実行すると、`.ok .nil` で状態 `st7` になる。 -/
def Step7 (m : IntMode) : Prop :=
  TopStep m methods (.puts [(.cvar "total")])
    st5_2b (.ok .nil, st7)

/-- 1 番目の文の仕様は、文の中の呼び出しの仕様 `Call1_1` から出る（自動で証明した）。 -/
theorem step1_of_calls (h1 : ∀ m, Call1_1 m) (m : IntMode) : Step1 m := by
  cases m <;> exact (topStep_of_blockSend (res := (.ok (.ref "Array" 0), { env := [], out := ["40\n", "30\n"], heap := [(.arr [(.int 3), (.int 4)])], frames := [] })) 100 (topStep_of_call (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil (eq_of_outcomeBeqNP (by decide +kernel)) (by simp [Conv]))

/-- 2 番目の文はメソッドを呼ばないので、評価器で計算して示した。 -/
theorem step2 (m : IntMode) : Step2 m := by
  cases m <;> exact topStep_of_eval (F := 100) (by decide +kernel) (by simp [Conv])

/-- 3 番目の文はメソッドを呼ばないので、深さによらない計算として示した。 -/
theorem step3 (m : IntMode) : Step3 m := by
  cases m <;> exact (topStep_pure (fun _ => rfl))

/-- 4 番目の文の仕様は、文の中の呼び出しの仕様 `Call4_1` から出る（自動で証明した）。 -/
theorem step4_of_calls (h1 : ∀ m, Call4_1 m) (m : IntMode) : Step4 m := by
  cases m <;> exact (topStep_of_callProc (topArgs_pure (fun _ => rfl)) (topStep_pure (fun _ => rfl)) (h1 _) rfl)

/-- 5 番目の文の仕様は、文の中の呼び出しの仕様 `Call5_1` から出る（自動で証明した）。 -/
theorem step5_of_calls (h1 : ∀ m, Call5_1 m) (m : IntMode) : Step5 m := by
  cases m <;> exact (topStep_of_callProc (topArgs_pure (fun _ => rfl)) (topStep_pure (fun _ => rfl)) (h1 _) rfl)

/-- 6 番目の文の仕様は、文の中の呼び出しの仕様 `Call6_1`・`Call6_2` から出る（自動で証明した）。 -/
theorem step6_of_calls (h1 : ∀ m, Call6_1 m) (h2 : ∀ m, Call6_2 m) (m : IntMode) : Step6 m := by
  cases m <;> exact (topStep_of_sendProc (topStep_of_new (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil (topStep_pure (fun _ => rfl)) (fun _ => rfl) (h2 _) rfl)

/-- 7 番目の文はメソッドを呼ばないので、深さによらない計算として示した。 -/
theorem step7 (m : IntMode) : Step7 m := by
  cases m <;> exact (topStep_pure (fun _ => rfl))

/-- **文ごとの仕様から tests/spinelean_add/blocks.rb 全体の出力が出る**（自動で証明した。手で書くのは仮定の `Step<i>` の証明だけ）。 -/
theorem program_output_of_steps (s1 : ∀ m, Step1 m) (s4 : ∀ m, Step4 m) (s5 : ∀ m, Step5 m) (s6 : ∀ m, Step6 m) : ProgramOutput := by
  intro m
  obtain ⟨N1, h1⟩ := s1 m
  obtain ⟨N2, h2⟩ := step2 m
  obtain ⟨N3, h3⟩ := step3 m
  obtain ⟨N4, h4⟩ := s4 m
  obtain ⟨N5, h5⟩ := s5 m
  obtain ⟨N6, h6⟩ := s6 m
  obtain ⟨N7, h7⟩ := step7 m
  refine program_output_of_top (ms := methods) (D := 3) (fun _ _ _ => rfl) ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7, fun k hk => ?_⟩ (by simp)
  rw [show ({ env := [], out := [] } : St) = st0 from rfl,
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 3) rfl (h1 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 4) rfl (h2 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 5) rfl (h3 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 6) rfl (h4 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 7) rfl (h5 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 8) rfl (h6 k (by omega)),
    denoteTop_drop_step (p := SpineleanBlocks.program) (n := 9) rfl (h7 k (by omega)),
    denoteTop_drop_end (p := SpineleanBlocks.program) (n := 10) (by decide)]
  cases m <;> exact RunResult.eq_of_parts (by decide +kernel)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-- `pair(x)` は、新しい配列 `[x, x + 1]` をヒープの末尾に置いて返す（Spinel モードでは `x + 1` が int64 に収まるとき）。 -/
theorem «pair_call» (x : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (x + 1)) (st : St) :
    table methods (k + 1) "pair" [.int x] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [.int x, .int (x + 1)]] }) := by
  have hb : denote (table methods k) SpineleanBlocks.«pair».body c { st with env := [("x", .int x)] } =
      (.ok (.ref "Array" st.heap.length),
        { st with env := [("x", .int x)], heap := st.heap ++ [.arr [.int x, .int (x + 1)]] }) := by
    rw [SpineleanBlocks.Code.«pair_eq»]
    simp [rubym, SpineleanBlocks.Code.«pair», var_run, binop_int, evalBinOp_add h, arrLit, allocO]
  rw [table_call rfl rfl hb]

/-- 1 番目の文の呼び出し `pair(3)` は、メソッドの仕様 `pair_call` を状態 `st0` で使う。 -/
theorem call1_1 (m : IntMode) : Call1_1 m :=
  ⟨1, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact pair_call 3 k _ (fits_of_nonneg (by omega) (by decide)) st0⟩

/-! 残りの呼び出しは、メソッドの本体も、`&` で渡した Proc の本体も繰り返しを含まず、ほかのメソッドを呼ばないので、
深さ `k` を呼び出しの段数（2）だけ大きくとれば、具体的な状態の上の計算（`rfl`）で示せる。
繰り返しや再帰を含むメソッドなら、`lean/SpinelSem/Specs/ClosureCounter.lean` の `apply_each_run` のように、
受け取った Proc の呼び出しの仕様を仮定に取る形でメソッドの仕様を書いて使う。 -/

theorem call4_1 (m : IntMode) : Call4_1 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem call5_1 (m : IntMode) : Call5_1 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem call6_1 (m : IntMode) : Call6_1 m := by
  cases m <;> exact ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl⟩

theorem call6_2 (m : IntMode) : Call6_2 m := by
  cases m <;> exact ⟨2, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; rfl⟩

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_calls call1_1) (step4_of_calls call4_1) (step5_of_calls call5_1) (step6_of_calls call6_1 call6_2)

end SpinelSem.Specs.SpineleanBlocks
