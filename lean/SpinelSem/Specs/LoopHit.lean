import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LoopHit
import SpinelSem.LoopFuelLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/loop_hit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LoopHit.Code.<メソッド名>`）と、
それが評価器と一致すること（`LoopHit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LoopHit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LoopHit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/loop_hit.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LoopHit.program =
      { stdout := "5\n1\n5\n11\n1\n5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
2つのメソッドは同じ形の本体 `c += 1; break ... if i == m; i += d` を `loop` に渡す。`j` 回目の本体は、`i` が `a + j * d` の
ときに `c` を `j + 1` にし、`i` が `m` なら `break` し、そうでなければ `i` を `d` 進める（`step_hit`・`step_miss`）。
当たる回があれば、そこまでの回数を返し（`*_call`）、当たらなければ、どの繰り返しの上限でもその上限で尽きる（`*_outOfFuel`。
上限によらないので、意味論でも終わらない）。
-/

/-- 引数の変数（`a`・`d`・`m`）。 -/
def R (a d m : Int) : Env := [("a", .int a), ("d", .int d), ("m", .int m)]

/-- `j` 回目の本体の前の変数: `i` が `x`、`c` が `j`。 -/
def E (a d m : Int) (j : Nat) (x : Int) : Env := ("i", .int x) :: ("c", .int j) :: R a d m

/-- 共通の本体 `c += 1; break ... if i == m; i += d`（`brk` が `break` の部分。`Code` の do ブロックと同じ形）。 -/
def stepBody (brk : RubyM Value) : RubyM Value := do
  let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
  let _ ← if (← binop .eq (← var "i") (← var "m")).truthy then (do
      brk
    ) else (do
      pure .nil
    )
  assign "i" (← binop .add (← var "i") (← var "d"))

/-- **当たる回の本体**: `i` が `m` なら、`c` を `j + 1` にしてから `brk` を実行する（`brk` が失敗で抜ければ、本体もそれで抜ける）。 -/
theorem step_hit (brk : RubyM Value) (a d m : Int) (j : Nat) (c : Ctx) (s : St) (e : Error) (s2 : St)
    (he : s.env = E a d m j m) (hj : j < 2 ^ 62)
    (hbrk : brk c { s with env := ("c", .int (j + 1)) :: ("i", .int m) :: R a d m } = (.error e, s2)) :
    stepBody brk c s = (.error e, s2) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hc1 : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  simp only [stepBody, RubyM.bind_run, var_run, show Env.lookup (E a d m j m) "c" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
  simp only [liftE, bindO_ok, assign_run,
    show (E a d m j m).set "c" (.int (j + 1)) = ("c", .int ((j + 1 : Nat) : Int)) :: ("i", .int m) :: R a d m by
      simp [E, R, Env.set],
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int m) :: R a d m) "i" = .int m from rfl,
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int m) :: R a d m) "m" = .int m from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  simp only [liftE, bindO_ok, decide_true, truthy_bool, ↓reduceIte, RubyM.bind_run] at hbrk ⊢
  rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, hbrk]
  rfl

/-- **当たらない回の本体**: `i` が `x ≠ m` なら、`c` を `j + 1` にし、`i` を `x + d` に進めて成功する（`brk` は実行しない）。 -/
theorem step_miss (brk : RubyM Value) (a d m x : Int) (j : Nat) (c : Ctx) (s : St)
    (he : s.env = E a d m j x) (hj : j < 2 ^ 62) (hxm : x ≠ m) (hfit : Fits c.mode (x + d)) :
    stepBody brk c s = (.ok (.int (x + d)), { s with env := E a d m (j + 1) (x + d) }) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hc1 : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  simp only [stepBody, RubyM.bind_run, var_run, show Env.lookup (E a d m j x) "c" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
  simp only [liftE, bindO_ok, assign_run,
    show (E a d m j x).set "c" (.int (j + 1)) = ("c", .int ((j + 1 : Nat) : Int)) :: ("i", .int x) :: R a d m by
      simp [E, R, Env.set],
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int x) :: R a d m) "i" = .int x from rfl,
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int x) :: R a d m) "m" = .int m from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  simp only [liftE, bindO_ok, hxm, decide_false, truthy_bool, Bool.false_eq_true, ↓reduceIte, RubyM.bind_run,
    RubyM.pure_run, var_run,
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int x) :: R a d m) "i" = .int x from rfl,
    show Env.lookup (("c", Value.int ((j + 1 : Nat) : Int)) :: ("i", .int x) :: R a d m) "d" = .int d from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run]
  simp [E, R, Env.set]

/-- loop_hit.rb のメソッド表。 -/
def lhMs : Methods := [LoopHit.«loop_count», LoopHit.«loop_value»]

theorem lhMs_loop : lhMs.find? "%loop&" = none ∧ blockTarget? lhMs "%loop&" = none ∧ procArgTarget? lhMs "%loop&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem lhMs_loopV :
    lhMs.find? "%loop_v&" = none ∧ blockTarget? lhMs "%loop_v&" = none ∧ procArgTarget? lhMs "%loop_v&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem next_val (a d : Int) (n : Nat) : a + (n : Int) * d + d = a + ((n + 1 : Nat) : Int) * d := by
  simp [Int.add_mul, Int.add_assoc]

/-- 本体の前の変数（`c = 0`・`i = a`）。 -/
theorem env0 (a d m : Int) :
    Env.set (Env.set (R a d m) "c" (.int 0)) "i" (Env.lookup (Env.set (R a d m) "c" (.int 0)) "a") =
      E a d m 0 (a + ((0 : Nat) : Int) * d) := by
  simp [E, R, Env.set, Env.lookup, List.lookup]

/-!
### `loop_count(a, d, m)` — 値を使わない位置の `loop`
-/

/-- **`loop_count` の仕様（当たる）**: `a + N * d = m` で、それより前の回では `m` に当たらない（`hfirst`）なら、
`loop_count(a, d, m)` は `N + 1` を返し、状態を変えない。前提は、途中の `i` の値（`a + j * d`、`j ≤ N`）が整数のモードに収まること、
回数が繰り返しの上限より小さいこと、上限が `2^62` より小さいこと（数える `c` が Spinel モードでもあふれない）。 -/
theorem loop_count_call (a d m : Int) (N k : Nat) (c : Ctx) (st : St) (hN : a + N * d = m)
    (hfirst : ∀ j : Nat, j < N → a + j * d ≠ m) (hfix : ∀ j : Nat, j ≤ N → Fits c.mode (a + j * d))
    (hfuel : N < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table lhMs (k + 2) "loop_count" [.int a, .int d, .int m] c st = (.ok (.int (N + 1)), st) := by
  let S : Nat → St := fun n => { st with env := E a d m n (a + n * d) }
  let I : Nat → St → Prop := fun n s => n ≤ N ∧ s.env = E a d m n (a + n * d) ∧ s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s =>
    s.env = ("c", .int ((N + 1 : Nat) : Int)) :: ("i", .int m) :: R a d m ∧ s.out = st.out ∧ s.heap = st.heap
  obtain ⟨v, s', hloop, hQe, hQo, hQh⟩ := loop_breaks (ms := lhMs) (k := k) (ls := []) (body := stepBody (breakM .nil))
    (c := c) (st := S 0) lhMs_loop I Q (fun n s hI => by have := hI.1; omega) ⟨Nat.zero_le _, rfl, rfl, rfl⟩
    (fun n s ⟨hn, he, ho, hh⟩ hfr => by
      by_cases hnN : n < N
      · left
        refine ⟨_, _, step_miss _ a d m _ n c s he (by omega) (hfirst n hnN)
          (by rw [next_val]; exact hfix (n + 1) (by omega)), hfr, ?_⟩
        refine ⟨by omega, ?_, ho, hh⟩
        simp only [restoreVars, next_val]
      · right
        have hnN' : n = N := by omega
        subst hnN'
        refine ⟨_, _, step_hit _ a d m n c s _ _ (by rw [he, hN]) (by omega) (breakM_run _ _ _), hfr, ?_⟩
        exact ⟨rfl, ho, hh⟩)
  refine table_call_pure' (m := LoopHit.«loop_count») rfl rfl ⟨s', ?_, hQo, hQh⟩
  rw [LoopHit.Code.«loop_count_eq»]
  simp only [LoopHit.Code.«loop_count», RubyM.bind_run, var_run, List.zip, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok,
    assign_run]
  rw [show List.zipWith Prod.mk LoopHit.«loop_count».params [Value.int a, Value.int d, Value.int m] = R a d m from rfl,
    env0]
  erw [hloop]
  simp only [bindO_ok, hQe]
  rfl

/-- **`loop_count` は当たらなければ終わらない**: どの回でも `a + j * d ≠ m` なら（たとえば `d = 0` で `a ≠ m`、`0 < d` で `m < a`）、
`loop_count(a, d, m)` はどの繰り返しの上限（`c.fuel`）でもその上限で尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でも
この呼び出しは終わらない。前提は、上限までの `i` の値が整数のモードに収まること（CRuby モードではいつも成り立つ。Spinel モードでは、
その先は数があふれて例外になる）と、`c.fuel < 2^62`（数える `c` が Spinel モードでもあふれない）。 -/
theorem loop_count_outOfFuel (a d m : Int) (k : Nat) (c : Ctx) (st : St) (hmiss : ∀ j : Nat, a + j * d ≠ m)
    (hfix : ∀ j : Nat, j ≤ c.fuel → Fits c.mode (a + j * d)) (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table lhMs (k + 2) "loop_count" [.int a, .int d, .int m] c st = (.error .outOfFuel, st') := by
  let S : Nat → St := fun n => { st with env := E a d m n (a + n * d) }
  obtain ⟨s', hloop⟩ := loop_outOfFuel (ms := lhMs) (k := k) (ls := []) (body := stepBody (breakM .nil))
    (c := c) (st := S 0) lhMs_loop (fun n s => s.env = E a d m n (a + n * d)) rfl
    (fun n s hn he hfr => ⟨_, _, step_miss _ a d m _ n c s he (by omega) (hmiss n)
      (by rw [next_val]; exact hfix (n + 1) (by omega)), hfr, by simp only [restoreVars, next_val]⟩)
  have hb : denote (table lhMs (k + 1)) LoopHit.«loop_count».body c
      { st with env := LoopHit.«loop_count».params.zip [.int a, .int d, .int m] } = (.error .outOfFuel, s') := by
    rw [LoopHit.Code.«loop_count_eq»]
    simp only [LoopHit.Code.«loop_count», RubyM.bind_run, var_run, List.zip,
      lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
    rw [show List.zipWith Prod.mk LoopHit.«loop_count».params [Value.int a, Value.int d, Value.int m] = R a d m from rfl,
      env0]
    erw [hloop]
    rfl
  exact ⟨_, table_call_error (m := LoopHit.«loop_count») rfl rfl hb⟩

/-!
### `loop_value(a, d, m)` — 値を使う位置の `loop`

本体は同じで、`break` が値 `c`（それまでの回数）を持つ。`loop` の値がそのままメソッドの値になる。
-/

/-- **`loop_value` の仕様（当たる）**: `loop_count_call` と同じ前提で、`loop_value(a, d, m)` は `N + 1` を返し、状態を変えない。 -/
theorem loop_value_call (a d m : Int) (N k : Nat) (c : Ctx) (st : St) (hN : a + N * d = m)
    (hfirst : ∀ j : Nat, j < N → a + j * d ≠ m) (hfix : ∀ j : Nat, j ≤ N → Fits c.mode (a + j * d))
    (hfuel : N < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table lhMs (k + 2) "loop_value" [.int a, .int d, .int m] c st = (.ok (.int (N + 1)), st) := by
  let S : Nat → St := fun n => { st with env := E a d m n (a + n * d) }
  let I : Nat → St → Prop := fun n s => n ≤ N ∧ s.env = E a d m n (a + n * d) ∧ s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun v s => v = .int ((N + 1 : Nat) : Int) ∧ s.out = st.out ∧ s.heap = st.heap
  obtain ⟨v, s', hloop, hQv, hQo, hQh⟩ := loop_value_breaks (ms := lhMs) (k := k) (ls := [])
    (body := stepBody (do breakM (← var "c"))) (c := c) (st := S 0) lhMs_loopV I Q (fun n s hI => by have := hI.1; omega)
    ⟨Nat.zero_le _, rfl, rfl, rfl⟩
    (fun n s ⟨hn, he, ho, hh⟩ hfr => by
      by_cases hnN : n < N
      · left
        refine ⟨_, _, step_miss _ a d m _ n c s he (by omega) (hfirst n hnN)
          (by rw [next_val]; exact hfix (n + 1) (by omega)), hfr, ?_⟩
        refine ⟨by omega, ?_, ho, hh⟩
        simp only [restoreVars, next_val]
      · right
        have hnN' : n = N := by omega
        subst hnN'
        refine ⟨_, _, step_hit _ a d m n c s _ _ (by rw [he, hN]) (by omega) rfl, hfr, ?_⟩
        exact ⟨rfl, ho, hh⟩)
  refine table_call_pure' (m := LoopHit.«loop_value») rfl rfl ⟨s', ?_, hQo, hQh⟩
  rw [LoopHit.Code.«loop_value_eq»]
  simp only [LoopHit.Code.«loop_value», RubyM.bind_run, var_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk LoopHit.«loop_value».params [Value.int a, Value.int d, Value.int m] = R a d m from rfl,
    env0]
  erw [hloop]
  rw [hQv]
  rfl

/-- **`loop_value` は当たらなければ終わらない**: `loop_count_outOfFuel` と同じ前提で、`loop_value(a, d, m)` はどの繰り返しの上限でも
その上限で尽きる（`.outOfFuel`）。 -/
theorem loop_value_outOfFuel (a d m : Int) (k : Nat) (c : Ctx) (st : St) (hmiss : ∀ j : Nat, a + j * d ≠ m)
    (hfix : ∀ j : Nat, j ≤ c.fuel → Fits c.mode (a + j * d)) (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table lhMs (k + 2) "loop_value" [.int a, .int d, .int m] c st = (.error .outOfFuel, st') := by
  let S : Nat → St := fun n => { st with env := E a d m n (a + n * d) }
  obtain ⟨s', hloop⟩ := SpinelSem.loop_value_outOfFuel (ms := lhMs) (k := k) (ls := []) (body := stepBody (do breakM (← var "c")))
    (c := c) (st := S 0) lhMs_loopV (fun n s => s.env = E a d m n (a + n * d)) rfl
    (fun n s hn he hfr => ⟨_, _, step_miss _ a d m _ n c s he (by omega) (hmiss n)
      (by rw [next_val]; exact hfix (n + 1) (by omega)), hfr, by simp only [restoreVars, next_val]⟩)
  have hb : denote (table lhMs (k + 1)) LoopHit.«loop_value».body c
      { st with env := LoopHit.«loop_value».params.zip [.int a, .int d, .int m] } = (.error .outOfFuel, s') := by
    rw [LoopHit.Code.«loop_value_eq»]
    simp only [LoopHit.Code.«loop_value», RubyM.bind_run, var_run, List.zip,
      lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
    rw [show List.zipWith Prod.mk LoopHit.«loop_value».params [Value.int a, Value.int d, Value.int m] = R a d m from rfl,
      env0]
    erw [hloop]
  exact ⟨_, table_call_error (m := LoopHit.«loop_value») rfl rfl hb⟩

end SpinelSem.Specs.LoopHit
