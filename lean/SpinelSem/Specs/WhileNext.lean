import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WhileNext
import SpinelSem.WhileNextLemmas
import SpinelSem.Specs.LoopNext

/-!
# tests/programs/while_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WhileNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`WhileNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WhileNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WhileNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/while_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WhileNext.program =
      { stdout := "0\n1\n9\n16\n3\nnil\n5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
2つのメソッドは、`while i < n` の本体で `i += 1` のあと `next if ...` で回を切り上げる。意味論の while は本体の `next` を成功と
同じに扱って次の回へ進むので、不変条件は `whileM_inv_next_eq` で当てる（減っていく量は `n - i`）。
-/

/-! ### `odd_sum(n)` — 条件が偽になって抜ける -/

/-- 1 から `j` までの奇数の和 `((j + 1) / 2)^2`。 -/
def oddSum (j : Nat) : Nat := (j + 1) / 2 * ((j + 1) / 2)

theorem oddSum_even (j : Nat) (h : (j + 1) % 2 = 0) : oddSum (j + 1) = oddSum j := by
  unfold oddSum
  rw [show (j + 1 + 1) / 2 = (j + 1) / 2 by omega]

theorem oddSum_odd (j : Nat) (h : (j + 1) % 2 = 1) : oddSum (j + 1) = oddSum j + (j + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
  unfold oddSum
  rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1) / 2 = t by omega]
  grind

theorem oddSum_le (j : Nat) : oddSum j ≤ j * j := by
  unfold oddSum
  exact Nat.mul_le_mul (by omega) (by omega)

/-- 引数の変数（`n`）。 -/
def R (n : Nat) : Env := [("n", .int n)]

/-- `i += 1` のあとの並び（`i` が `j`、`s` が `x`）。 -/
def E (n j x : Nat) : Env := ("i", .int j) :: ("s", .int x) :: R n

/-- `s += i` のあと（と最初の `i = 0; s = 0` のあと）の並び。 -/
def F (n j x : Nat) : Env := ("s", .int x) :: ("i", .int j) :: R n

/-- while の本体（`Code` の do ブロックと同じ形）。 -/
def sumBody : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  assign "s" (← binop .add (← var "s") (← var "i"))

/-- 条件 `i < n`。 -/
theorem sum_cond (n j x : Nat) (c : Ctx) (s : St) (he : s.env = E n j x ∨ s.env = F n j x) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by
    rcases he with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- `j` 回目（`j < n`）の本体: `i` を `j + 1` に進め、偶数なら `next`、奇数なら `s` に足して、次の回へ進む。 -/
theorem sum_step (n j : Nat) (c : Ctx) (s : St) (he : s.env = E n j (oddSum j) ∨ s.env = F n j (oddSum j))
    (hjn : j < n) (hn : n < 2 ^ 31) :
    ∃ v s', (sumBody c s = (.ok v, s') ∨ sumBody c s = (.error (.next v), s')) ∧ s'.frames = s.frames ∧
      s'.out = s.out ∧ s'.heap = s.heap ∧
      (s'.env = E n (j + 1) (oddSum (j + 1)) ∨ s'.env = F n (j + 1) (oddSum (j + 1))) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hset : ∀ env, (env = E n j (oddSum j) ∨ env = F n j (oddSum j)) →
      env.lookup "i" = .int j ∧ env.set "i" (.int ((j : Int) + 1)) = E n (j + 1) (oddSum j) := by
    rintro _ (rfl | rfl) <;> exact ⟨rfl, by simp [E, F, R, Env.set]⟩
  obtain ⟨hli, hsi⟩ := hset env0 he
  simp only [sumBody, RubyM.bind_run, var_run, hli, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1),
    bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run, hsi, show Env.lookup (E n (j + 1) (oddSum j)) "i" = .int (j + 1 : Nat) from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
  rw [Specs.LoopNext.mod2_run (j + 1) c _]
  simp only [bindO_ok, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  rcases Nat.mod_two_eq_zero_or_one (j + 1) with hev | hod
  · refine ⟨.nil, { env := E n (j + 1) (oddSum j), out := out0, heap := heap0, frames := fr0 }, .inr ?_, rfl, rfl, rfl,
      .inl (by rw [oddSum_even j hev])⟩
    simp [hev, liftE, RubyM.bind_run, nextM_run]
  · refine ⟨.int ((oddSum j : Int) + ((j : Int) + 1)),
      { env := F n (j + 1) (oddSum (j + 1)), out := out0, heap := heap0, frames := fr0 }, .inl ?_, rfl, rfl, rfl, .inr rfl⟩
    simp only [hod, liftE, bindO_ok, show ((1 : Nat) : Int) ≠ 0 by decide, decide_false, truthy_bool,
      Bool.false_eq_true, ↓reduceIte, RubyM.bind_run, RubyM.pure_run, var_run,
      show Env.lookup (E n (j + 1) (oddSum j)) "s" = .int (oddSum j) from rfl,
      show Env.lookup (E n (j + 1) (oddSum j)) "i" = .int ((j : Int) + 1) from rfl]
    have hle := oddSum_le j
    have hj2 : j * j < 2 ^ 62 := by
      have : j * j < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
      omega
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (fits_of_or (.inr ⟨by omega, by omega⟩))]
    simp only [liftE, bindO_ok, assign_run, oddSum_odd j hod]
    simp [E, F, R, Env.set]

/-- **`odd_sum` の仕様**: `odd_sum(n)` は 1 から `n` までの奇数の和 `((n + 1) / 2)^2` を返し、状態を変えない。前提は、回数 `n` が
繰り返しの上限より小さいことと、`n < 2^31`（和が Spinel モードでもあふれない）。 -/
theorem odd_sum_call (ms : Methods) (hf : ms.find? "odd_sum" = some WhileNext.«odd_sum») (n k : Nat) (c : Ctx) (st : St)
    (hfuel : n < c.fuel) (hn : n < 2 ^ 31) :
    table ms (k + 1) "odd_sum" [.int n] c st = (.ok (.int (oddSum n)), st) := by
  refine table_call_pure' (m := WhileNext.«odd_sum») hf rfl ?_
  rw [WhileNext.Code.«odd_sum_eq»]
  simp only [WhileNext.Code.«odd_sum», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk WhileNext.«odd_sum».params [Value.int n] = R n from rfl,
    show Env.set (Env.set (R n) "i" (.int 0)) "s" (.int 0) = F n 0 (oddSum 0) by simp [F, R, Env.set, oddSum]]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j ≤ n ∧ (s.env = E n j (oddSum j) ∨ s.env = F n j (oddSum j)) ∧
    s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s => (s.env = E n n (oddSum n) ∨ s.env = F n n (oddSum n)) ∧
    s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hμ : ∀ s j x, (s.env = E n j x ∨ s.env = F n j x) → μ s = n - j := by
    intro s j x h
    rcases h with h | h <;> simp only [μ, h] <;> (show (((n : Int) - (j : Int)).toNat) = n - j; omega)
  obtain ⟨w, s', rfl, hQe, hQo, hQh⟩ := whileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hj, he, ho, hh⟩ => by
      refine ⟨_, s, sum_cond n j _ c s he, fun hc => ?_, fun hc => ?_⟩
      · simp only [truthy_bool, decide_eq_true_eq] at hc
        obtain ⟨v, s2, h, -, ho2, hh2, he2⟩ := sum_step n j c s he (by omega) hn
        exact .inl ⟨v, s2, h, ⟨j + 1, by omega, he2, ho2.trans ho, hh2.trans hh⟩,
          by rw [hμ s2 _ _ he2, hμ s _ _ he]; omega⟩
      · simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have : j = n := by omega
        subst this
        exact ⟨he, ho, hh⟩)
    ⟨0, Nat.zero_le _, .inr rfl, rfl, rfl⟩ (by rw [hμ _ 0 _ (.inr rfl)]; omega)
  refine ⟨s', ?_, hQo, hQh⟩
  have hl : s'.env.lookup "s" = .int (oddSum n) := by rcases hQe with h | h <;> rw [h] <;> rfl
  simp only [bindO_ok, var_run, hl]

/-! ### `first_multiple(n, d)` — `next` で飛ばし、`break` で抜ける -/

/-- 引数の変数（`n`・`d`）。 -/
def R2 (n d : Nat) : Env := [("n", .int n), ("d", .int d)]

/-- `i += 1` のあとの並び（`i` が `j`、`r` が `x`）。 -/
def E2 (n d j : Nat) (x : Value) : Env := ("i", .int j) :: ("r", x) :: R2 n d

/-- 最初の `i = 0; r = nil` のあと（と `r = i` のあと）の並び。 -/
def F2 (n d j : Nat) (x : Value) : Env := ("r", x) :: ("i", .int j) :: R2 n d

/-- while の本体（`Code` の do ブロックと同じ形）。 -/
def multBody : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  let _ ← if (← binop .ne (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "r" (← var "i")
  breakM .nil

/-- 条件 `i < n`。 -/
theorem mult_cond (n d j : Nat) (x : Value) (c : Ctx) (s : St) (he : s.env = E2 n d j x ∨ s.env = F2 n d j x) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by
    rcases he with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- `j` 回目（`j < n`、`j + 1 ≤ d`）の本体: `i` を `j + 1` に進め、`j + 1 < d` なら `next` で次の回へ、`j + 1 = d` なら
`r` を `d` にして `break nil` で抜ける。 -/
theorem mult_step (n d j : Nat) (c : Ctx) (s : St) (he : s.env = E2 n d j .nil ∨ s.env = F2 n d j .nil)
    (hjd : j < d) (hd : d < 2 ^ 62) :
    (j + 1 < d ∧ multBody c s = (.error (.next .nil), { s with env := E2 n d (j + 1) .nil })) ∨
    (j + 1 = d ∧ multBody c s = (.error (.brk .nil), { s with env := F2 n d (j + 1) (.int (j + 1 : Nat)) })) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hset : ∀ env, (env = E2 n d j .nil ∨ env = F2 n d j .nil) →
      env.lookup "i" = .int j ∧ env.set "i" (.int ((j : Int) + 1)) = E2 n d (j + 1) .nil := by
    rintro _ (rfl | rfl) <;> exact ⟨rfl, by simp [E2, F2, R2, Env.set]⟩
  obtain ⟨hli, hsi⟩ := hset env0 he
  simp only [multBody, RubyM.bind_run, var_run, hli, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1),
    bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run, hsi,
    show Env.lookup (E2 n d (j + 1) .nil) "i" = .int (j + 1 : Nat) from rfl,
    show Env.lookup (E2 n d (j + 1) .nil) "d" = .int (d : Nat) from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod_nat (j + 1) d (by omega) (by omega)]
  simp only [liftE, bindO_ok, Int.toNat_natCast, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ne]
  by_cases hlt : j + 1 < d
  · left
    refine ⟨hlt, ?_⟩
    have hm : ((j + 1) % d : Nat) = j + 1 := Nat.mod_eq_of_lt hlt
    rw [hm]
    simp [liftE, show ¬ ((j : Int) + 1 = 0) by omega, RubyM.bind_run, nextM_run]
  · right
    have heq : j + 1 = d := by omega
    refine ⟨heq, ?_⟩
    have hm : ((j + 1) % d : Nat) = 0 := by rw [heq]; exact Nat.mod_self d
    rw [hm]
    simp [liftE, E2, F2, R2, Env.set, RubyM.bind_run, var_run, Env.lookup, List.lookup, assign_run, breakM_run]

/-- **`first_multiple` の仕様**: `0 < d` なら、`first_multiple(n, d)` は `d ≤ n` のとき `d` を、ほかは `nil` を返し、状態を
変えない。前提は、回数 `n` が繰り返しの上限より小さいことと、`d < 2^62`（`i` が Spinel モードでもあふれない）。 -/
theorem first_multiple_call (ms : Methods) (hf : ms.find? "first_multiple" = some WhileNext.«first_multiple»)
    (n d k : Nat) (c : Ctx) (st : St) (hd0 : 0 < d) (hfuel : n < c.fuel) (hd : d < 2 ^ 62) :
    table ms (k + 1) "first_multiple" [.int n, .int d] c st =
      (.ok (if d ≤ n then .int d else .nil), st) := by
  refine table_call_pure' (m := WhileNext.«first_multiple») hf rfl ?_
  rw [WhileNext.Code.«first_multiple_eq»]
  simp only [WhileNext.Code.«first_multiple», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk WhileNext.«first_multiple».params [Value.int n, Value.int d] = R2 n d from rfl,
    show Env.set (Env.set (R2 n d) "i" (.int 0)) "r" .nil = F2 n d 0 .nil by simp [F2, R2, Env.set]]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j ≤ n ∧ j < d ∧ (s.env = E2 n d j .nil ∨ s.env = F2 n d j .nil) ∧
    s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s => s.env.lookup "r" = (if d ≤ n then .int d else .nil) ∧
    s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hμ : ∀ s j x, (s.env = E2 n d j x ∨ s.env = F2 n d j x) → μ s = n - j := by
    intro s j x h
    rcases h with h | h <;> simp only [μ, h] <;> (show (((n : Int) - (j : Int)).toNat) = n - j; omega)
  obtain ⟨w, s', rfl, hQr, hQo, hQh⟩ := whileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hj, hjd, he, ho, hh⟩ => by
      refine ⟨_, s, mult_cond n d j .nil c s he, fun hc => ?_, fun hc => ?_⟩
      · simp only [truthy_bool, decide_eq_true_eq] at hc
        rcases mult_step n d j c s he hjd hd with ⟨hlt, h⟩ | ⟨heq, h⟩
        · exact .inl ⟨.nil, _, .inr h, ⟨j + 1, by omega, hlt, .inl rfl, ho, hh⟩,
            by rw [hμ _ (j + 1) .nil (.inl rfl), hμ s _ _ he]; omega⟩
        · refine .inr ⟨.nil, _, h, ?_, ho, hh⟩
          have : d ≤ n := by omega
          simp [F2, Env.lookup, this, heq]
      · simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hn : ¬ d ≤ n := by omega
        refine ⟨?_, ho, hh⟩
        rcases he with h | h <;> simp [h, E2, F2, Env.lookup, List.lookup, hn])
    ⟨0, Nat.zero_le _, hd0, .inr rfl, rfl, rfl⟩ (by rw [hμ _ 0 _ (.inr rfl)]; omega)
  refine ⟨s', ?_, hQo, hQh⟩
  simp only [bindO_ok, var_run, hQr]

end SpinelSem.Specs.WhileNext
