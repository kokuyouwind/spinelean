import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DoWhileValue
import SpinelSem.DoWhileNextLemmas
import SpinelSem.WhileNextLemmas
import SpinelSem.StringLemmas

/-!
# tests/programs/do_while_value.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DoWhileValue.Code.<メソッド名>`）と、
それが評価器と一致すること（`DoWhileValue.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DoWhileValue.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DoWhileValue

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/do_while_value.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DoWhileValue.program =
      { stdout := "3\nnil\n1\nnil\n-1\n1\n16\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`first_hit` は `x = (begin ... end while c)` で `begin ... end while` の値（`break i` の値か、条件が偽になって抜けたときの nil）を
`x` に入れる。不変条件を本体の直前に置き、`break` の値も受ける `doWhileM_inv_next_eq` の `Q` でその値を言う。
`last_square` は `x = begin ... end while c` で、修飾子の while は代入の文にかかる（Prism の `begin_modifier` が立たない）ので、
ふつうの while（条件が先）で本体は `x = (i += 1; i * i)`。`n = 0` なら本体を1回も実行しない。
-/

/-! ### `first_hit(n, d)` — `begin ... end while` の値を使う -/

/-- 引数の変数（`n`・`d`）。 -/
def R2 (n d : Nat) : Env := [("n", .int n), ("d", .int d)]

/-- 繰り返しの中の並び（`i` が `j`）。繰り返しの中では `i` にしか代入しない。 -/
def G (n d j : Nat) : Env := ("i", .int j) :: R2 n d

/-- `begin ... end while` の本体（`Code` の do ブロックと同じ形）。 -/
def hitBody : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  if (← binop .eq (← binop .mod (← var "i") (← var "d")) (← lit 0)).truthy then
    breakM (← var "i")
  else
    pure .nil

/-- 条件 `i < n`。 -/
theorem hit_cond (n d j : Nat) (c : Ctx) (s : St) (he : s.env = G n d j) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by rw [he]; exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- `i = j`（`j < d`）の直前からの本体の1回: `i` を `j + 1` に進め、`j + 1 < d` なら nil で終わり、`j + 1 = d` なら
`break d` で抜ける。 -/
theorem hit_step (n d j : Nat) (c : Ctx) (s : St) (he : s.env = G n d j) (hjd : j < d) (hd : d < 2 ^ 62) :
    (j + 1 < d ∧ hitBody c s = (.ok .nil, { s with env := G n d (j + 1) })) ∨
    (j + 1 = d ∧ hitBody c s = (.error (.brk (.int (j + 1 : Nat))), { s with env := G n d (j + 1) })) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  simp only [hitBody, RubyM.bind_run, var_run, show Env.lookup (G n d j) "i" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run,
    show Env.set (G n d j) "i" (.int ((j : Int) + 1)) = G n d (j + 1) by simp [G, R2, Env.set],
    show Env.lookup (G n d (j + 1)) "i" = .int (j + 1 : Nat) from rfl,
    show Env.lookup (G n d (j + 1)) "d" = .int (d : Nat) from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod_nat (j + 1) d (by omega) (by omega)]
  simp only [liftE, bindO_ok, Int.toNat_natCast, lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  by_cases hlt : j + 1 < d
  · left
    refine ⟨hlt, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    simp [liftE, show ¬ ((j : Int) + 1 = 0) by omega]
  · right
    have heq : j + 1 = d := by omega
    refine ⟨heq, ?_⟩
    rw [show ((j + 1) % d : Nat) = 0 by rw [heq]; exact Nat.mod_self d]
    simp [liftE, RubyM.bind_run, var_run, G, R2, Env.lookup, List.lookup, breakM_run]

/-- **`first_hit` の仕様**: `0 < d` なら、`first_hit(n, d)` は `d ≤ max n 1` のとき `d` を、ほかは `nil` を返し、状態を
変えない。本体を先に1回実行するので、`n = 0` でも `i = 1` を調べる（`first_hit(0, 1)` は `1`）。`begin ... end while` の値
（`break i` の値か nil）がそのまま `x` に入る。前提は、回数 `n` が繰り返しの上限より小さいことと、`d < 2^62`（`i` が Spinel
モードでもあふれない）。 -/
theorem first_hit_call (ms : Methods) (hf : ms.find? "first_hit" = some DoWhileValue.«first_hit»)
    (n d k : Nat) (c : Ctx) (st : St) (hd0 : 0 < d) (hfuel : n < c.fuel) (hd : d < 2 ^ 62) :
    table ms (k + 1) "first_hit" [.int n, .int d] c st =
      (.ok (if d ≤ max n 1 then .int d else .nil), st) := by
  refine table_call_pure' (m := DoWhileValue.«first_hit») hf rfl ?_
  rw [DoWhileValue.Code.«first_hit_eq»]
  simp only [DoWhileValue.Code.«first_hit», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk DoWhileValue.«first_hit».params [Value.int n, Value.int d] = R2 n d from rfl,
    show Env.set (R2 n d) "i" (.int 0) = G n d 0 by simp [G, R2, Env.set]]
  generalize hW : doWhileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j < max n 1 ∧ j < d ∧ s.env = G n d j ∧ s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun w s => w = (if d ≤ max n 1 then .int d else .nil) ∧ s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hμ : ∀ s j, s.env = G n d j → μ s = n - j := by
    intro s j h
    simp only [μ, h]
    show (((n : Int) - (j : Int)).toNat) = n - j
    omega
  obtain ⟨w, s', rfl, rfl, hQo, hQh⟩ := doWhileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hjn, hjd, he, ho, hh⟩ => by
      rcases hit_step n d j c s he hjd hd with ⟨hlt, h⟩ | ⟨heq, h⟩
      · refine .inl ⟨.nil, _, .inl h, _, _, hit_cond n d (j + 1) c _ rfl, fun hc => ?_, fun hc => ?_⟩
        · simp only [truthy_bool, decide_eq_true_eq] at hc
          exact ⟨⟨j + 1, by omega, hlt, rfl, ho, hh⟩, by rw [hμ _ (j + 1) rfl, hμ s _ he]; omega⟩
        · simp only [truthy_bool, decide_eq_false_iff_not] at hc
          have hn : ¬ d ≤ max n 1 := by omega
          exact ⟨by simp [hn], ho, hh⟩
      · refine .inr ⟨_, _, h, ?_, ho, hh⟩
        have : d ≤ max n 1 := by omega
        simp [this, heq])
    ⟨0, by omega, hd0, rfl, rfl, rfl⟩ (by rw [hμ _ 0 rfl]; omega)
  exact ⟨{ s' with env := s'.env.set "x" (if d ≤ max n 1 then .int d else .nil) },
    by simp only [bindO_ok, var_run, Env.lookup_set_self], hQo, hQh⟩

/-! ### `last_square(n)` — `x = begin ... end while c` はふつうの while -/

/-- 引数の変数（`n`）。 -/
def R1 (n : Nat) : Env := [("n", .int n)]

/-- 繰り返しの中の並び（`x` が `x`、`i` が `j`）。`Env.set` は鍵を先頭へ移すので、毎回 `i`・`x` の順に代入すると同じ並びに戻る。 -/
def H (n j : Nat) (x : Int) : Env := ("x", .int x) :: ("i", .int j) :: R1 n

/-- `j` 回目のあとの `x`（0 回なら初めの `-1`）。 -/
def sqV (j : Nat) : Int := if j = 0 then -1 else (j : Int) * j

/-- 条件 `i < n`。 -/
theorem sq_cond (n j : Nat) (x : Int) (c : Ctx) (s : St) (he : s.env = H n j x) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n := by rw [he]; exact ⟨rfl, rfl⟩
  simp only [RubyM.bind_run, var_run, hl.1, hl.2, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- 本体の1回: `x = begin i += 1; i * i end` で `i` を `j + 1` に、`x` を `(j + 1)^2` にする。 -/
theorem sq_step (n j : Nat) (x : Int) (c : Ctx) (s : St) (he : s.env = H n j x) (hj : j < 2 ^ 31) :
    (do assign "x" (← (do
        let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
        binop .mul (← var "i") (← var "i")
      )) : RubyM Value) c s =
      (.ok (.int ((j + 1 : Nat) * (j + 1 : Nat) : Int)), { s with env := H n (j + 1) ((j + 1 : Nat) * (j + 1 : Nat)) }) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hfit2 : Fits c.mode (((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int)) := by
    refine fits_of_or (.inr ⟨Int.mul_nonneg (by omega) (by omega), ?_⟩)
    have h1 : ((j + 1 : Nat) : Int) ≤ 2 ^ 31 := by omega
    have h2 : ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) ≤ 2 ^ 31 * 2 ^ 31 :=
      Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  simp only [RubyM.bind_run, var_run, show Env.lookup (H n j x) "i" = .int j from rfl,
    lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run,
    show Env.set (H n j x) "i" (.int ((j : Int) + 1)) = ("i", .int (j + 1 : Nat)) :: ("x", .int x) :: R1 n by
      simp [H, R1, Env.set],
    show Env.lookup (("i", Value.int (j + 1 : Nat)) :: ("x", .int x) :: R1 n) "i" = .int (j + 1 : Nat) from rfl]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfit2]
  simp [liftE, H, R1, Env.set]

/-- **`last_square` の仕様**: `last_square(n)` は `n = 0` なら `-1`（本体を1回も実行しない）、ほかは `n * n` を返し、
状態を変えない。前提は、回数 `n` が繰り返しの上限より小さいことと、`n < 2^31`（`n * n` が Spinel モードでもあふれない）。 -/
theorem last_square_call (ms : Methods) (hf : ms.find? "last_square" = some DoWhileValue.«last_square»)
    (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hn : n < 2 ^ 31) :
    table ms (k + 1) "last_square" [.int n] c st = (.ok (.int (sqV n)), st) := by
  refine table_call_pure' (m := DoWhileValue.«last_square») hf rfl ?_
  rw [DoWhileValue.Code.«last_square_eq»]
  simp only [DoWhileValue.Code.«last_square», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0),
    lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)), bindO_ok, assign_run]
  rw [show List.zipWith Prod.mk DoWhileValue.«last_square».params [Value.int n] = R1 n from rfl,
    show Env.set (Env.set (R1 n) "i" (.int 0)) "x" (.int (-1)) = H n 0 (sqV 0) by simp [H, R1, Env.set, sqV]]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j ≤ n ∧ s.env = H n j (sqV j) ∧ s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s => s.env = H n n (sqV n) ∧ s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hμ : ∀ s j x, s.env = H n j x → μ s = n - j := by
    intro s j x h
    simp only [μ, h]
    show (((n : Int) - (j : Int)).toNat) = n - j
    omega
  obtain ⟨w, s', rfl, hQe, hQo, hQh⟩ := whileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hj, he, ho, hh⟩ => by
      refine ⟨_, s, sq_cond n j _ c s he, fun hc => ?_, fun hc => ?_⟩
      · simp only [truthy_bool, decide_eq_true_eq] at hc
        refine .inl ⟨_, _, .inl (sq_step n j _ c s he (by omega)), ⟨j + 1, by omega, ?_, ho, hh⟩,
          by rw [hμ _ (j + 1) _ rfl, hμ s _ _ he]; omega⟩
        simp [sqV]
      · simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have : j = n := by omega
        subst this
        exact ⟨he, ho, hh⟩)
    ⟨0, Nat.zero_le _, rfl, rfl, rfl⟩ (by rw [hμ _ 0 _ rfl]; omega)
  refine ⟨s', ?_, hQo, hQh⟩
  simp only [bindO_ok, var_run, hQe, H, Env.lookup, List.lookup]
  rfl

end SpinelSem.Specs.DoWhileValue
