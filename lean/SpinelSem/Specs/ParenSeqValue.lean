import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ParenSeqValue
import SpinelSem.WhileNextLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/paren_seq_value.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ParenSeqValue.Code.<メソッド名>`）と、
それが評価器と一致すること（`ParenSeqValue.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ParenSeqValue.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ParenSeqValue

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/paren_seq_value.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ParenSeqValue.program =
      { stdout := "1\n16\n16\n0\n2\n20\n33\n-4\n2\n4\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
括弧の中の文の並び `(a; b)` の値は最後の文 `b` の値で、中で代入した変数は括弧の外でも見える。翻訳 `denote` の `.seq` は
`do let _ ← a; b` なので、`Code` の `(← (do ...))` を順に計算すればよい。
-/

/-! ### `sq_next(n)` — `x = (y = n + 1; y * y)` -/

/-- `|a| ≤ 2^31` なら `a * a ≤ 2^62`。 -/
theorem sq_le {a : Int} (h0 : -2 ^ 31 ≤ a) (h1 : a ≤ 2 ^ 31) : 0 ≤ a * a ∧ a * a ≤ 2 ^ 62 := by
  have hn : a.natAbs ≤ 2 ^ 31 := by omega
  have hm : a.natAbs * a.natAbs ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul hn hn
  have he : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := by exact Int.natAbs_mul_self
  omega

/-- **`sq_next` の仕様**: `sq_next(n)` は `(n + 1) * (n + 1)` を返し、状態を変えない。括弧の中で代入した `y` を括弧の外で
使う（`x + y - y`）。前提は `-2^31 ≤ n < 2^31`（Spinel モードでもあふれない）。 -/
theorem sq_next_call (ms : Methods) (hf : ms.find? "sq_next" = some ParenSeqValue.«sq_next»)
    (n : Int) (k : Nat) (c : Ctx) (st : St) (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    table ms (k + 1) "sq_next" [.int n] c st = (.ok (.int ((n + 1) * (n + 1))), st) := by
  refine table_call_pure' (m := ParenSeqValue.«sq_next») hf rfl ?_
  rw [ParenSeqValue.Code.«sq_next_eq»]
  obtain ⟨hq0, hq1⟩ := sq_le (a := n + 1) (by omega) (by omega)
  have f1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have fa : Fits c.mode (n + 1) := fits_of_le (by unfold int64Min; omega) (by unfold int64Max; omega)
  have fm : Fits c.mode ((n + 1) * (n + 1)) := fits_of_le (by unfold int64Min; omega) (by unfold int64Max; omega)
  have fs : Fits c.mode ((n + 1) * (n + 1) + (n + 1)) := fits_of_le (by unfold int64Min; omega) (by unfold int64Max; omega)
  have fd : Fits c.mode ((n + 1) * (n + 1) + (n + 1) - (n + 1)) :=
    fits_of_le (by unfold int64Min; omega) (by unfold int64Max; omega)
  refine ⟨⟨?e, st.out, st.heap, st.frames⟩, ?_, rfl, rfl⟩
  rotate_left
  simp only [ParenSeqValue.Code.«sq_next», RubyM.bind_run, var_run, List.zip, List.zipWith, ParenSeqValue.«sq_next»,
    lit_run f1, bindO_ok]
  rw [show Env.lookup [("n", Value.int n)] "n" = .int n from rfl, binop_run _ _ _ (by intro _ _ h; cases h),
    evalBinOp_add fa]
  simp only [liftE, bindO_ok, assign_run, Env.lookup_set_self]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul fm]
  simp only [liftE, bindO_ok]
  rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self, binop_run _ _ _ (by intro _ _ h; cases h),
    evalBinOp_add fs]
  simp only [liftE, bindO_ok]
  rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self, binop_run _ _ _ (by intro _ _ h; cases h),
    evalBinOp_sub fd]
  simp only [liftE]
  rw [show (n + 1) * (n + 1) + (n + 1) - (n + 1) = (n + 1) * (n + 1) by omega]

/-! ### `tri2(n)` — `r = (s = 0; i = 0; while i < n; ...; end; s * 2)` -/

/-- `0 + 1 + … + j`。 -/
def tsum : Nat → Nat
  | 0 => 0
  | j + 1 => tsum j + (j + 1)

theorem tsum_two (j : Nat) : 2 * tsum j = j * (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tsum, Nat.mul_add, ih]
    simp only [Nat.mul_succ, Nat.succ_mul]
    omega

/-- 繰り返しの中の並び（`s` が `S`、`i` が `j`）。`Env.set` は鍵を先頭へ移すので、`i`・`s` の順に代入したあとは `s` が先頭。 -/
def T (n j S : Nat) : Env := [("s", .int S), ("i", .int j), ("n", .int n)]

/-- 繰り返しに入る前の並び（`s = 0; i = 0` のあとで `i` が先頭）。 -/
def T0 (n : Nat) : Env := [("i", .int 0), ("s", .int 0), ("n", .int n)]

/-- 条件 `i < n`。 -/
theorem tri_cond (n j : Nat) (c : Ctx) (s : St) (hi : s.env.lookup "i" = .int j) (hn : s.env.lookup "n" = .int n) :
    (do binop .lt (← var "i") (← var "n") : RubyM Value) c s = (.ok (.bool (decide ((j : Int) < n))), s) := by
  simp only [RubyM.bind_run, var_run, hi, hn, bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
  rfl

/-- 本体の1回: `i` を `j + 1` に、`s` を `tsum (j + 1)` にする。並びは `T0`（`j = 0`）か `T` から `T` になる。 -/
theorem tri_step (n j : Nat) (c : Ctx) (s : St) (he : s.env = T n j (tsum j) ∨ (j = 0 ∧ s.env = T0 n))
    (hj : j < 2 ^ 31) :
    (do
      let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
      assign "s" (← binop .add (← var "s") (← var "i")) : RubyM Value) c s =
      (.ok (.int (tsum (j + 1) : Nat)), { s with env := T n (j + 1) (tsum (j + 1)) }) := by
  have ht := tsum_two j
  have hm : j * j ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hjj : j * (j + 1) = j * j + j := Nat.mul_succ j j
  have hfit : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hfit2 : Fits c.mode ((tsum j : Int) + ((j : Int) + 1)) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hl : s.env.lookup "i" = .int j ∧ s.env.lookup "s" = .int (tsum j) := by
    rcases he with he | ⟨rfl, he⟩ <;> rw [he] <;> exact ⟨rfl, rfl⟩
  have hset : (s.env.set "i" (.int ((j : Int) + 1))).set "s" (.int ((tsum j : Int) + ((j : Int) + 1))) =
      T n (j + 1) (tsum (j + 1)) := by
    rcases he with he | ⟨rfl, he⟩ <;> rw [he] <;> simp [T, T0, Env.set, tsum] <;> omega
  simp only [RubyM.bind_run, var_run, hl.1, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit]
  simp only [liftE, bindO_ok, assign_run, Env.lookup_set_self]
  rw [Env.lookup_set_of_ne _ _ (by decide), hl.2, binop_run _ _ _ (by intro _ _ h; cases h),
    evalBinOp_add hfit2]
  simp only [liftE, bindO_ok]
  rw [hset]
  simp only [tsum]
  push_cast
  rfl

/-- **`tri2` の仕様**: `tri2(n)` は `n * (n + 1)`（`1 + … + n` の2倍）を返し、状態を変えない。括弧の中の並びに while があり、
並びの値は最後の `s * 2`。前提は、回数 `n` が繰り返しの上限より小さいことと、`n < 2^31`（Spinel モードでもあふれない）。 -/
theorem tri2_call (ms : Methods) (hf : ms.find? "tri2" = some ParenSeqValue.«tri2»)
    (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hn : n < 2 ^ 31) :
    table ms (k + 1) "tri2" [.int n] c st = (.ok (.int ((n : Int) * (n + 1))), st) := by
  refine table_call_pure' (m := ParenSeqValue.«tri2») hf rfl ?_
  rw [ParenSeqValue.Code.«tri2_eq»]
  simp only [ParenSeqValue.Code.«tri2», RubyM.bind_run, List.zip,
    lit_run (fits_of_or (.inr ⟨Int.le_refl 0, by decide⟩) : Fits c.mode 0), bindO_ok, assign_run]
  rw [show (Env.set (Env.set (List.zipWith Prod.mk ParenSeqValue.«tri2».params [Value.int n]) "s" (.int 0)) "i"
      (.int 0)) = T0 n by simp [T0, Env.set, ParenSeqValue.«tri2»]]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j, j ≤ n ∧ (s.env = T n j (tsum j) ∨ (j = 0 ∧ s.env = T0 n)) ∧
    s.out = st.out ∧ s.heap = st.heap
  let Q : Value → St → Prop := fun _ s => s.env.lookup "s" = .int (tsum n) ∧ s.out = st.out ∧ s.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => ((n : Int) - x).toNat
    | _ => 0
  have hlk : ∀ (s : St) (j : Nat), (s.env = T n j (tsum j) ∨ (j = 0 ∧ s.env = T0 n)) →
      s.env.lookup "i" = .int j ∧ s.env.lookup "n" = .int n ∧ s.env.lookup "s" = .int (tsum j) := by
    intro s j he
    rcases he with he | ⟨rfl, he⟩ <;> rw [he] <;> exact ⟨rfl, rfl, rfl⟩
  have hμ : ∀ (s : St) (j : Nat), s.env.lookup "i" = .int j → μ s = n - j := by
    intro s j h
    simp only [μ, h]
    show (((n : Int) - (j : Int)).toNat) = n - j
    omega
  obtain ⟨w, s', rfl, hQs, hQo, hQh⟩ := whileM_inv_next_eq hW P Q μ
    (fun s ⟨j, hj, he, ho, hh⟩ => by
      obtain ⟨hi, hnn, hs⟩ := hlk s j he
      refine ⟨_, s, tri_cond n j c s hi hnn, fun hc => ?_, fun hc => ?_⟩
      · simp only [truthy_bool, decide_eq_true_eq] at hc
        refine .inl ⟨_, _, .inl (tri_step n j c s he (by omega)), ⟨j + 1, by omega, .inl rfl, ho, hh⟩, ?_⟩
        rw [hμ _ (j + 1) rfl, hμ s _ hi]; omega
      · simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have : j = n := by omega
        subst this
        exact ⟨hs, ho, hh⟩)
    ⟨0, Nat.zero_le _, .inr ⟨rfl, rfl⟩, rfl, rfl⟩ (by rw [hμ _ 0 rfl]; omega)
  have ht := tsum_two n
  have hm : n * n ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hnn : n * (n + 1) = n * n + n := Nat.mul_succ n n
  have hfit : Fits c.mode ((tsum n : Int) * 2) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hv : (tsum n : Int) * 2 = (n : Int) * (n + 1) := by
    have : ((2 * tsum n : Nat) : Int) = ((n * (n + 1) : Nat) : Int) := by rw [ht]
    push_cast at this; omega
  refine ⟨⟨?e, s'.out, s'.heap, s'.frames⟩, ?_, hQo, hQh⟩
  rotate_left
  simp only [bindO_ok, var_run, hQs, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfit]
  simp only [liftE, bindO_ok, hv]
  rfl

/-! ### `pick(n)` — 三項演算子の両方の枝が括弧の中の並び -/

theorem neg_run' {c : Ctx} {st : St} {a : Int} (h : Fits c.mode (-a)) : neg (.int a) c st = (.ok (.int (-a)), st) := by
  simp [neg, negO_int, evalNeg, checkArgs_of_fits h, liftE]

/-- **`pick` の仕様**: `pick(n)` は `2 < n` なら `11 * n`（`u = n; u * 10` に `u` を足す）、ほかは `-2 * n`（`u = -n; u` に `u`
を足す）を返し、状態を変えない。どちらの枝でも括弧の中で `u` に代入し、括弧の外で使う。前提は `|n| < 2^59`。 -/
theorem pick_call (ms : Methods) (hf : ms.find? "pick" = some ParenSeqValue.«pick»)
    (n : Int) (k : Nat) (c : Ctx) (st : St) (h0 : -2 ^ 59 < n) (h1 : n < 2 ^ 59) :
    table ms (k + 1) "pick" [.int n] c st = (.ok (.int (if 2 < n then 11 * n else -2 * n)), st) := by
  refine table_call_pure' (m := ParenSeqValue.«pick») hf rfl ?_
  rw [ParenSeqValue.Code.«pick_eq»]
  have fit : ∀ x : Int, -2 ^ 63 ≤ x → x < 2 ^ 63 → Fits c.mode x := fun x a b =>
    fits_of_le (by unfold int64Min; omega) (by unfold int64Max; omega)
  have hn : Env.lookup [("n", Value.int n)] "n" = .int n := rfl
  simp only [ParenSeqValue.Code.«pick», RubyM.bind_run, var_run, List.zip, List.zipWith, ParenSeqValue.«pick»,
    lit_run (fit 2 (by decide) (by decide)), bindO_ok]
  rw [hn, binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
  simp only [liftE, bindO_ok, truthy_bool]
  by_cases h : 2 < n
  · refine ⟨⟨?e, st.out, st.heap, st.frames⟩, ?_, rfl, rfl⟩
    rotate_left
    simp only [h, decide_true, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok, assign_run, hn,
      Env.lookup_set_self, lit_run (fit 10 (by decide) (by decide))]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul (fit _ (by omega) (by omega))]
    simp only [liftE, bindO_ok]
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self, binop_run _ _ _ (by intro _ _ h; cases h),
      evalBinOp_add (fit _ (by omega) (by omega))]
    simp only [liftE]
    rw [show n * 10 + n = 11 * n by omega]
  · refine ⟨⟨?e2, st.out, st.heap, st.frames⟩, ?_, rfl, rfl⟩
    rotate_left
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, RubyM.bind_run, var_run, bindO_ok,
      assign_run, Env.lookup_set_self, hn, neg_run' (fit (-n) (by omega) (by omega))]
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self, binop_run _ _ _ (by intro _ _ h; cases h),
      evalBinOp_add (fit _ (by omega) (by omega))]
    simp only [liftE]
    rw [show -n + -n = -2 * n by omega]

end SpinelSem.Specs.ParenSeqValue
