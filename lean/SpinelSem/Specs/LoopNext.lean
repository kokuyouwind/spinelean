import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LoopNext
import SpinelSem.LoopFuelLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/loop_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LoopNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`LoopNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LoopNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LoopNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/loop_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LoopNext.program =
      { stdout := "0\n1\n3\n4\n0\n1\n5\n6\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
2つのメソッドは同じ形の本体 `i += 1; break ... if i > n; next if i % 2 == 0; c += 1` を `loop` に渡す。`j` 回目の本体は、
`i` が `j`、`c` が `j` までの奇数の個数 `(j + 1) / 2` のときに始まり、`i` を `j + 1` にして、`j + 1 > n` なら `break` し
（`step_brk`）、`j + 1` が偶数なら `next` で次の回へ進み（`step_next`）、奇数なら `c` を 1 増やして次の回へ進む（`step_odd`）。
`next` で抜ける回は `loop_breaks_next` が次の回へ進めるので、`loop` は `n + 1` 回目に `break` で抜け、`c` は 1 から `n` までの
奇数の個数 `(n + 1) / 2` になる。
-/

/-- 引数の変数（`n`）。 -/
def R (n : Nat) : Env := [("n", .int n)]

/-- 変数（`i` が `j`、`c` が `x`）。代入した変数が先頭に来るので（`Env.set`）、`i += 1` のあとはこの並び。 -/
def E (n j x : Nat) : Env := ("i", .int j) :: ("c", .int x) :: R n

/-- 変数の並びが逆のもの（`c += 1` のあと、と最初の `i = 0; c = 0` のあと）。 -/
def F (n j x : Nat) : Env := ("c", .int x) :: ("i", .int j) :: R n

/-- 共通の本体（`brk` が `break` の部分。`Code` の do ブロックと同じ形）。 -/
def stepBody (brk : RubyM Value) : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  let _ ← if (← binop .gt (← var "i") (← var "n")).truthy then (do
      brk
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  assign "c" (← binop .add (← var "c") (← lit 1))

/-- 本体の最初の `i += 1`（`i` が `j` から `j + 1` になる）と、`i > n` の比べ。 -/
theorem step_head (brk rest : RubyM Value) (n j x : Nat) (c : Ctx) (s : St) (he : s.env = E n j x ∨ s.env = F n j x)
    (hj : j + 1 < 2 ^ 62) :
    (do
      let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
      let _ ← if (← binop .gt (← var "i") (← var "n")).truthy then (do brk) else (do pure .nil)
      rest) c s =
    (if (j : Int) + 1 > n then (do let _ ← brk; rest) else rest) c { s with env := E n (j + 1) x } := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hset : ∀ env, (env = E n j x ∨ env = F n j x) →
      env.lookup "i" = .int j ∧ env.set "i" (.int ((j : Int) + 1)) = E n (j + 1) x := by
    rintro _ (rfl | rfl) <;> exact ⟨rfl, by simp [E, F, R, Env.set]⟩
  obtain ⟨hli, hsi⟩ := hset env0 he
  simp only [RubyM.bind_run, var_run, hli, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run, hsi,
    show Env.lookup (E n (j + 1) x) "i" = .int (j + 1 : Nat) from rfl,
    show Env.lookup (E n (j + 1) x) "n" = .int n from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
  by_cases hgt : (j : Int) + 1 > n
  · simp only [liftE, bindO_ok, show ((j + 1 : Nat) : Int) > n by omega, decide_true, truthy_bool, ↓reduceIte, hgt,
      RubyM.bind_run]
  · simp only [liftE, bindO_ok, show ¬ ((j + 1 : Nat) : Int) > n by omega, decide_false, truthy_bool,
      Bool.false_eq_true, ↓reduceIte, hgt, RubyM.bind_run, RubyM.pure_run, bindO_ok]

/-- 本体の残り（`next if i % 2 == 0; c += 1`）。 -/
def restBody : RubyM Value := do
  let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  assign "c" (← binop .add (← var "c") (← lit 1))

theorem stepBody_eq (brk : RubyM Value) : stepBody brk = (do
      let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
      let _ ← if (← binop .gt (← var "i") (← var "n")).truthy then (do brk) else (do pure .nil)
      restBody) := rfl

/-- `i % 2` の値（`i` が自然数なら `Int.fmod` は `%` と同じ）。 -/
theorem mod2_run (j : Nat) (c : Ctx) (s : St) :
    binop .mod (Value.int j) (Value.int 2) c s = (.ok (.int ((j % 2 : Nat) : Int)), s) := by
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod (by decide)
    (by rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]; exact fits_of_or (.inr ⟨by omega, by omega⟩))]
  simp only [liftE, Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 2 by decide)]
  congr 3

/-- **偶数の回の残り**: `i` が偶数なら `next` で抜ける（`c` は変えない）。 -/
theorem rest_even (n j x : Nat) (c : Ctx) (s : St) (he : s.env = E n j x) (hev : j % 2 = 0) :
    restBody c s = (.error (.next .nil), s) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  simp only [restBody, RubyM.bind_run, var_run, show Env.lookup (E n j x) "i" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2), bindO_ok]
  rw [mod2_run j c _, hev]
  simp only [bindO_ok, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  simp [liftE, RubyM.bind_run, nextM_run]

/-- **奇数の回の残り**: `i` が奇数なら `c` を 1 増やして成功する。 -/
theorem rest_odd (n j x : Nat) (c : Ctx) (s : St) (he : s.env = E n j x) (hod : j % 2 = 1) (hx : x + 1 < 2 ^ 62) :
    restBody c s = (.ok (.int (x + 1 : Nat)), { s with env := F n j (x + 1) }) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  simp only [restBody, RubyM.bind_run, var_run, show Env.lookup (E n j x) "i" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2), bindO_ok]
  rw [mod2_run j c _, hod]
  simp only [bindO_ok, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  simp only [liftE, bindO_ok, show ((1 : Nat) : Int) ≠ 0 by decide, decide_false, truthy_bool, Bool.false_eq_true,
    ↓reduceIte, RubyM.bind_run, RubyM.pure_run, var_run, show Env.lookup (E n j x) "c" = .int x from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (fits_of_or (.inr ⟨by omega, by omega⟩))]
  simp only [liftE, bindO_ok, assign_run]
  simp [E, F, R, Env.set]

/-- `j` 回目（`j < n`）の本体: `i` を `j + 1` に進め、偶数なら `next`、奇数なら `c` を 1 増やして、次の回へ進む。 -/
theorem step_cont (brk : RubyM Value) (n j : Nat) (c : Ctx) (s : St)
    (he : s.env = E n j ((j + 1) / 2) ∨ s.env = F n j ((j + 1) / 2)) (hjn : j < n) (hn : n < 2 ^ 62) :
    ∃ v s', (stepBody brk c s = (.ok v, s') ∨ stepBody brk c s = (.error (.next v), s')) ∧ s'.frames = s.frames ∧
      s'.out = s.out ∧ s'.heap = s.heap ∧
      (s'.env = E n (j + 1) ((j + 1 + 1) / 2) ∨ s'.env = F n (j + 1) ((j + 1 + 1) / 2)) := by
  rw [stepBody_eq, step_head brk restBody n j _ c s he (by omega)]
  simp only [show ¬ ((j : Int) + 1 > n) by omega, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
  · refine ⟨_, _, .inr (rest_even n (j + 1) _ c _ rfl hev), rfl, rfl, rfl, .inl ?_⟩
    show E n (j + 1) ((j + 1) / 2) = _
    congr 1
    omega
  · refine ⟨_, _, .inl (rest_odd n (j + 1) _ c _ rfl hod (by omega)), rfl, rfl, rfl, .inr ?_⟩
    show F n (j + 1) ((j + 1) / 2 + 1) = _
    congr 1
    omega

/-- `n` 回目の本体: `i` を `n + 1` に進め、`i > n` なので `brk` を実行する（`brk` が失敗で抜ければ、本体もそれで抜ける）。 -/
theorem step_brk (brk : RubyM Value) (n x : Nat) (c : Ctx) (s : St) (e : Error) (s2 : St)
    (he : s.env = E n n x ∨ s.env = F n n x) (hn : n + 1 < 2 ^ 62)
    (hbrk : brk c { s with env := E n (n + 1) x } = (.error e, s2)) :
    stepBody brk c s = (.error e, s2) := by
  rw [stepBody_eq, step_head brk restBody n n x c s he hn]
  simp only [show ((n : Int) + 1 > n) by omega, ↓reduceIte, RubyM.bind_run, hbrk, bindO_error]

/-- loop_next.rb のメソッド表。 -/
def lnMs : Methods := [LoopNext.«odd_count», LoopNext.«odd_value»]

theorem lnMs_loop : lnMs.find? "%loop&" = none ∧ blockTarget? lnMs "%loop&" = none ∧ procArgTarget? lnMs "%loop&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem lnMs_loopV :
    lnMs.find? "%loop_v&" = none ∧ blockTarget? lnMs "%loop_v&" = none ∧ procArgTarget? lnMs "%loop_v&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- 本体の前の変数（`i = 0`・`c = 0`）。 -/
theorem env0 (n : Nat) : Env.set (Env.set (R n) "i" (.int 0)) "c" (.int 0) = F n 0 ((0 + 1) / 2) := by
  simp [F, R, Env.set]

/-!
### `odd_count(n)` — 値を使わない位置の `loop`
-/

/-- **`odd_count` の仕様**: `odd_count(n)` は 1 から `n` までの奇数の個数 `(n + 1) / 2` を返し、状態を変えない。前提は、
回数 `n + 1` が繰り返しの上限以下であることと、上限が `2^62` より小さいこと（`i`・`c` が Spinel モードでもあふれない）。 -/
theorem odd_count_call (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table lnMs (k + 2) "odd_count" [.int n] c st = (.ok (.int ((n + 1) / 2 : Nat)), st) := by
  let I : Nat → St → Prop := fun j s => j ≤ n ∧ (s.env = E n j ((j + 1) / 2) ∨ s.env = F n j ((j + 1) / 2)) ∧
    s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s => s.env = E n (n + 1) ((n + 1) / 2) ∧ s.out = st.out ∧ s.heap = st.heap
  obtain ⟨v, s', hloop, hQe, hQo, hQh⟩ := loop_breaks_next (ms := lnMs) (k := k) (ls := []) (body := stepBody (breakM .nil))
    (c := c) (st := { st with env := F n 0 ((0 + 1) / 2) }) lnMs_loop I Q (fun j s hI => by have := hI.1; omega)
    ⟨Nat.zero_le _, .inr rfl, rfl, rfl⟩
    (fun j s ⟨hj, he, ho, hh⟩ hfr => by
      by_cases hjn : j < n
      · left
        obtain ⟨v, s', h, hf, ho', hh', he'⟩ := step_cont _ n j c s he hjn (by omega)
        exact ⟨v, s', h, hf.trans hfr, by omega, by simpa only [restoreVars] using he', ho'.trans ho, hh'.trans hh⟩
      · right
        have hjn' : j = n := by omega
        subst hjn'
        exact ⟨_, _, step_brk _ j _ c s _ _ he (by omega) (breakM_run _ _ _), hfr, rfl, ho, hh⟩)
  refine table_call_pure' (m := LoopNext.«odd_count») rfl rfl ⟨s', ?_, hQo, hQh⟩
  rw [LoopNext.Code.«odd_count_eq»]
  simp only [LoopNext.Code.«odd_count», RubyM.bind_run, var_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk LoopNext.«odd_count».params [Value.int n] = R n from rfl, env0]
  erw [hloop]
  simp only [bindO_ok, hQe]
  rfl

/-!
### `odd_value(n)` — 値を使う位置の `loop`

本体は同じで、`break` が値 `c`（数えた個数）を持つ。`loop` の値がそのままメソッドの値になる。
-/

/-- **`odd_value` の仕様**: `odd_count_call` と同じ前提で、`odd_value(n)` は `(n + 1) / 2` を返し、状態を変えない。 -/
theorem odd_value_call (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table lnMs (k + 2) "odd_value" [.int n] c st = (.ok (.int ((n + 1) / 2 : Nat)), st) := by
  let I : Nat → St → Prop := fun j s => j ≤ n ∧ (s.env = E n j ((j + 1) / 2) ∨ s.env = F n j ((j + 1) / 2)) ∧
    s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun v s => v = .int ((n + 1) / 2 : Nat) ∧ s.out = st.out ∧ s.heap = st.heap
  obtain ⟨v, s', hloop, hQv, hQo, hQh⟩ := loop_value_breaks_next (ms := lnMs) (k := k) (ls := [])
    (body := stepBody (do breakM (← var "c"))) (c := c) (st := { st with env := F n 0 ((0 + 1) / 2) }) lnMs_loopV I Q
    (fun j s hI => by have := hI.1; omega) ⟨Nat.zero_le _, .inr rfl, rfl, rfl⟩
    (fun j s ⟨hj, he, ho, hh⟩ hfr => by
      by_cases hjn : j < n
      · left
        obtain ⟨v, s', h, hf, ho', hh', he'⟩ := step_cont _ n j c s he hjn (by omega)
        exact ⟨v, s', h, hf.trans hfr, by omega, by simpa only [restoreVars] using he', ho'.trans ho, hh'.trans hh⟩
      · right
        have hjn' : j = n := by omega
        subst hjn'
        exact ⟨_, _, step_brk _ j _ c s _ _ he (by omega) rfl, hfr, rfl, ho, hh⟩)
  refine table_call_pure' (m := LoopNext.«odd_value») rfl rfl ⟨s', ?_, hQo, hQh⟩
  rw [LoopNext.Code.«odd_value_eq»]
  simp only [LoopNext.Code.«odd_value», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk LoopNext.«odd_value».params [Value.int n] = R n from rfl, env0]
  erw [hloop]
  rw [hQv]

end SpinelSem.Specs.LoopNext
