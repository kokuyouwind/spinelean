import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WhileValue
import SpinelSem.Specs.WhileNext

/-!
# tests/programs/while_value.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WhileValue.Code.<メソッド名>`）と、
それが評価器と一致すること（`WhileValue.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WhileValue.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WhileValue

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/while_value.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WhileValue.program =
      { stdout := "3\nnil\n5\n0\n1\n9\n16\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`first_multiple_v` は `r = while ... end` で while の値（`break i` の値か、条件が偽になって抜けたときの nil）を `r` に入れる。
`whileM_inv_next_eq` の `Q` は while の値も受けるので、その値を `Q` で言う。`odd_sum_until` は `until i >= n` で、読み取りが
`while !(i >= n)` にする。本体は `while_next.rb` の `odd_sum` と同じなので、その1回の補題 `WhileNext.sum_step` を使う。
-/

/-! ### `first_multiple_v(n, d)` — while の値を使う -/

/-- 引数の変数（`n`・`d`）。 -/
def R2 (n d : Nat) : Env := [("n", .int n), ("d", .int d)]

/-- while の中の並び（`i` が `j`）。while の中では `i` にしか代入しない。 -/
def G (n d j : Nat) : Env := ("i", .int j) :: R2 n d

/-- while の本体（`Code` の do ブロックと同じ形）。 -/
def multBody : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  let _ ← if (← binop .ne (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  breakM (← var "i")

/-- 条件 `i < n`。 -/
theorem mult_cond (n d j : Nat) (c : Ctx) (s : St) (he : s.env = G n d j) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by rw [he]; exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- `j` 回目（`j < d`）の本体: `i` を `j + 1` に進め、`j + 1 < d` なら `next` で次の回へ、`j + 1 = d` なら `break d` で抜ける。 -/
theorem mult_step (n d j : Nat) (c : Ctx) (s : St) (he : s.env = G n d j) (hjd : j < d) (hd : d < 2 ^ 62) :
    (j + 1 < d ∧ multBody c s = (.error (.next .nil), { s with env := G n d (j + 1) })) ∨
    (j + 1 = d ∧ multBody c s = (.error (.brk (.int (j + 1 : Nat))), { s with env := G n d (j + 1) })) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  simp only [multBody, RubyM.bind_run, var_run, show Env.lookup (G n d j) "i" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run,
    show Env.set (G n d j) "i" (.int ((j : Int) + 1)) = G n d (j + 1) by simp [G, R2, Env.set],
    show Env.lookup (G n d (j + 1)) "i" = .int (j + 1 : Nat) from rfl,
    show Env.lookup (G n d (j + 1)) "d" = .int (d : Nat) from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod_nat (j + 1) d (by omega) (by omega)]
  simp only [liftE, bindO_ok, Int.toNat_natCast, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ne]
  by_cases hlt : j + 1 < d
  · left
    refine ⟨hlt, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    simp [liftE, show ¬ ((j : Int) + 1 = 0) by omega, RubyM.bind_run, nextM_run]
  · right
    have heq : j + 1 = d := by omega
    refine ⟨heq, ?_⟩
    rw [show ((j + 1) % d : Nat) = 0 by rw [heq]; exact Nat.mod_self d]
    simp [liftE, RubyM.bind_run, var_run, G, R2, Env.lookup, List.lookup, breakM_run]

/-- **`first_multiple_v` の仕様**: `0 < d` なら、`first_multiple_v(n, d)` は `d ≤ n` のとき `d` を、ほかは `nil` を返し、状態を
変えない。while の値（`break i` の値か nil）がそのまま `r` に入る。前提は、回数 `n` が繰り返しの上限より小さいことと、
`d < 2^62`（`i` が Spinel モードでもあふれない）。 -/
theorem first_multiple_v_call (ms : Methods) (hf : ms.find? "first_multiple_v" = some WhileValue.«first_multiple_v»)
    (n d k : Nat) (c : Ctx) (st : St) (hd0 : 0 < d) (hfuel : n < c.fuel) (hd : d < 2 ^ 62) :
    table ms (k + 1) "first_multiple_v" [.int n, .int d] c st =
      (.ok (if d ≤ n then .int d else .nil), st) := by
  refine table_call_pure' (m := WhileValue.«first_multiple_v») hf rfl ?_
  rw [WhileValue.Code.«first_multiple_v_eq»]
  simp only [WhileValue.Code.«first_multiple_v», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk WhileValue.«first_multiple_v».params [Value.int n, Value.int d] = R2 n d from rfl,
    show Env.set (R2 n d) "i" (.int 0) = G n d 0 by simp [G, R2, Env.set]]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j ≤ n ∧ j < d ∧ s.env = G n d j ∧ s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun w s => w = (if d ≤ n then .int d else .nil) ∧ s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hμ : ∀ s j, s.env = G n d j → μ s = n - j := by
    intro s j h
    simp only [μ, h]
    show (((n : Int) - (j : Int)).toNat) = n - j
    omega
  obtain ⟨w, s', rfl, rfl, hQo, hQh⟩ := whileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hj, hjd, he, ho, hh⟩ => by
      refine ⟨_, s, mult_cond n d j c s he, fun hc => ?_, fun hc => ?_⟩
      · simp only [truthy_bool, decide_eq_true_eq] at hc
        rcases mult_step n d j c s he hjd hd with ⟨hlt, h⟩ | ⟨heq, h⟩
        · exact .inl ⟨.nil, _, .inr h, ⟨j + 1, by omega, hlt, rfl, ho, hh⟩,
            by rw [hμ _ (j + 1) rfl, hμ s _ he]; omega⟩
        · refine .inr ⟨_, _, h, ?_, ho, hh⟩
          have : d ≤ n := by omega
          simp [this, heq]
      · simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hn : ¬ d ≤ n := by omega
        exact ⟨by simp [hn], ho, hh⟩)
    ⟨0, Nat.zero_le _, hd0, rfl, rfl, rfl⟩ (by rw [hμ _ 0 rfl]; omega)
  exact ⟨{ s' with env := s'.env.set "r" (if d ≤ n then .int d else .nil) },
    by simp only [bindO_ok, var_run, Env.lookup_set_self], hQo, hQh⟩

/-! ### `odd_sum_until(n)` — until の中の next -/

open WhileNext in
/-- 条件 `!(i >= n)`（`until i >= n` の読み取り）。 -/
theorem until_cond (n j x : Nat) (c : Ctx) (s : St) (he : s.env = E n j x ∨ s.env = F n j x) :
    (do notM (← binop .ge (← var "i") (← var "n")) : RubyM Value) c s =
      (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by
    rcases he with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
  simp only [liftE, bindO_ok, notM_run, truthy_bool]
  by_cases h : (j : Int) < n <;> simp [h] <;> omega

open WhileNext in
/-- **`odd_sum_until` の仕様**: `odd_sum_until(n)` は 1 から `n` までの奇数の和 `((n + 1) / 2)^2` を返し、状態を変えない。
前提は `WhileNext.odd_sum_call` と同じ（回数 `n` が繰り返しの上限より小さいことと、`n < 2^31`）。 -/
theorem odd_sum_until_call (ms : Methods) (hf : ms.find? "odd_sum_until" = some WhileValue.«odd_sum_until»)
    (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hn : n < 2 ^ 31) :
    table ms (k + 1) "odd_sum_until" [.int n] c st = (.ok (.int (oddSum n)), st) := by
  refine table_call_pure' (m := WhileValue.«odd_sum_until») hf rfl ?_
  rw [WhileValue.Code.«odd_sum_until_eq»]
  simp only [WhileValue.Code.«odd_sum_until», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk WhileValue.«odd_sum_until».params [Value.int n] = R n from rfl,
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
      refine ⟨_, s, until_cond n j _ c s he, fun hc => ?_, fun hc => ?_⟩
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

end SpinelSem.Specs.WhileValue
