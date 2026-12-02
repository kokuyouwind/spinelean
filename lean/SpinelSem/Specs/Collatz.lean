import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Collatz

/-!
# tests/programs/collatz.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Collatz.Code.<メソッド名>`）と、
それが評価器と一致すること（`Collatz.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Collatz.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Collatz

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/collatz.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Collatz.program =
      { stdout := "0\n8\n111\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-! ## gcd.rb -/

/-! ## collatz.rb（引数への再代入を含む while） -/

/-- コラッツの1手。 -/
def collatzNext (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- n から 1 に着くまでにちょうど k 手かかり、途中の（1 でない）値はすべて B 以下。
停止するかどうか分からない（コラッツ予想）ので、手数を関係として持つ。 -/
inductive CollatzSteps (B : Nat) : Nat → Nat → Prop
  | done : CollatzSteps B 1 0
  | step {n k : Nat} : n ≠ 1 → n ≤ B → CollatzSteps B (collatzNext n) k → CollatzSteps B n (k + 1)

/-- 具体的な値で `CollatzSteps` を確かめる（`decide` で使う）。 -/
def collatzCheck (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, n, k =>
    if n = 1 then k == 0
    else decide (n ≤ B) && match k with
      | 0 => false
      | k + 1 => collatzCheck B f (collatzNext n) k

theorem collatzCheck_sound (B : Nat) : ∀ f n k, collatzCheck B f n k = true → CollatzSteps B n k
  | 0, _, _, h => by simp [collatzCheck] at h
  | f + 1, n, k, h => by
    unfold collatzCheck at h
    by_cases h1 : n = 1
    · subst h1; simp at h; subst h; exact .done
    · simp only [h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hB, h⟩ := h
      cases k with
      | zero => simp at h
      | succ k => exact .step h1 hB (collatzCheck_sound B f _ k h)

theorem collatzSteps_one {B k : Nat} (h : CollatzSteps B 1 k) : k = 0 := by
  cases h with
  | done => rfl
  | step h1 _ _ => exact absurd rfl h1

/-- `collatz_steps(n)` の本体は、n から 1 までの手数 `K` を返す。Spinel モードでは途中の値が `3B + 1 ≤ int64Max` に収まる必要がある。 -/
theorem collatz_body (n K B : Nat) (hs : CollatzSteps B n K) (c : Ctx)
    (hm : c.mode = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807))
    (hfuel : K < c.fuel) (call : Callee) (st : St) :
    ∃ st', Collatz.Code.«collatz_steps» call c { st with env := [("n", .int n)] } = (.ok (.int K), st') ∧
      (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ 3 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 (by omega)
  simp only [Collatz.Code.«collatz_steps», RubyM.bind_run, bindO_ok, lit_run (hfit 0 (by omega) (by omega)),
    assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ x j : Nat, j ≤ K ∧ s.env.lookup "n" = .int x ∧
      s.env.lookup "steps" = .int j ∧ CollatzSteps B x (K - j)
  let Q : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ s.env.lookup "steps" = .int K
  let μ : St → Nat := fun s => match s.env.lookup "steps" with
    | .int j => ((K : Int) - j).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨rfl, n, 0, by omega, rfl, by simp [Env.lookup_set_self], by simpa using hs⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨hout, x, j, hjK, hx, hj, hsx⟩
    refine ⟨.bool (decide ((x : Int) ≠ 1)), s, ?_, ?_, ?_⟩
    · simp [RubyM.bind_run, var_run, hx, lit_run (hfit 1 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_ne,
        liftE_ok]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hx1 : x ≠ 1 := by omega
      obtain ⟨k', hk', hxB, hnext⟩ : ∃ k', K - j = k' + 1 ∧ x ≤ B ∧ CollatzSteps B (collatzNext x) k' := by
        generalize K - j = r at hsx
        cases hsx with
        | done => exact absurd rfl hx1
        | step _ hB hn => exact ⟨_, rfl, hB, hn⟩
      have hxfit : ∀ z : Int, 0 ≤ z → z ≤ 3 * x + 1 → Fits c.mode z := fun z h0 h1 =>
        fits_of_or (by rcases hm with h | ⟨h, _⟩; exact .inl h; exact .inr ⟨h0, by
          have : 3 * x + 1 ≤ 3 * B + 1 := by omega
          omega⟩)
      have hjfit : Fits c.mode ((j : Int) + 1) :=
        fits_of_or (by rcases hm with h | ⟨_, h⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      have hmod : Int.fmod (x : Int) 2 = ((x % 2 : Nat) : Int) := (Int.ofNat_fmod x 2).symm
      have hdiv : Int.fdiv (x : Int) 2 = ((x / 2 : Nat) : Int) := (Int.ofNat_fdiv x 2).symm
      have h2 : (2 : Int) ≠ 0 := by decide
      have hl0 := lit_run (c := c) (st := s) (hfit 0 (by omega) (by omega))
      by_cases hev : x % 2 = 0
      · refine ⟨.int ((j : Int) + 1),
          { s with env := (s.env.set "n" (.int ((x / 2 : Nat) : Int))).set "steps" (.int ((j : Int) + 1)) },
          ?_, ?_, ?_⟩
        · have hfm : Fits c.mode (Int.fmod (x : Int) 2) := hmod ▸ hxfit _ (by omega) (by omega)
          have hfd : Fits c.mode (Int.fdiv (x : Int) 2) := hdiv ▸ hxfit _ (by omega) (by omega)
          have hev' : (x : Int) % 2 = 0 := by omega
          simp [RubyM.bind_run, var_run, hx, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_mod h2 hfm, hmod, liftE_ok,
            lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 2 (by omega) (by omega)),
            lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hev, hev', assign_run,
            evalBinOp_div h2 hfd, hdiv, Env.lookup_set_of_ne, hj, evalBinOp_add hjfit]
        · refine ⟨hout, x / 2, j + 1, by omega, by simp [Env.lookup_set_of_ne, Env.lookup_set_self], ?_, ?_⟩
          · simp [Env.lookup_set_self]
          · have : K - (j + 1) = k' := by omega
            rw [this]
            simpa [collatzNext, hev] using hnext
        · simp only [μ, hj, Env.lookup_set_self]; omega
      · refine ⟨.int ((j : Int) + 1),
          { s with env := (s.env.set "n" (.int (3 * (x : Int) + 1))).set "steps" (.int ((j : Int) + 1)) },
          ?_, ?_, ?_⟩
        · have hfm : Fits c.mode (Int.fmod (x : Int) 2) := hmod ▸ hxfit _ (by omega) (by omega)
          have hev' : ¬ ((x : Int) % 2 = 0) := by omega
          have hodd : ¬ (((x % 2 : Nat) : Int) = 0) := by omega
          simp [RubyM.bind_run, var_run, hx, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_mod h2 hfm, hmod, liftE_ok,
            lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 2 (by omega) (by omega)),
            lit_run (hfit 1 (by omega) (by omega)), lit_run (hfit 3 (by omega) (by omega)), evalBinOp_eq,
            hev', hodd, assign_run, evalBinOp_mul (hxfit (3 * (x : Int)) (by omega) (by omega)),
            evalBinOp_add (hxfit (3 * (x : Int) + 1) (by omega) (by omega)), Env.lookup_set_of_ne, hj,
            evalBinOp_add hjfit]
        · refine ⟨hout, 3 * x + 1, j + 1, by omega, by simp [Env.lookup_set_of_ne, Env.lookup_set_self], ?_, ?_⟩
          · simp [Env.lookup_set_self]
          · have : K - (j + 1) = k' := by omega
            rw [this]
            simpa [collatzNext, hev] using hnext
        · simp only [μ, hj, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Decidable.not_not] at hc
      have hx1 : x = 1 := by omega
      subst hx1
      have := collatzSteps_one hsx
      exact ⟨hout, by rw [hj]; congr; omega⟩
  obtain ⟨s', rfl, hout, hK⟩ := hres
  exact ⟨s', by simp [var_run, hK], hout⟩

/-- `collatz_steps(n)` の呼び出しは、n から 1 までの手数 `K` を返し、状態を変えない。 -/
theorem collatz_call (n K B : Nat) (hs : CollatzSteps B n K) (k : Nat) (c : Ctx)
    (hm : c.mode = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807))
    (hfuel : K < c.fuel) (st : St) :
    table [Collatz.«collatz_steps»] (k + 1) "collatz_steps" [.int n] c st = (.ok (.int K), st) := by
  obtain ⟨st', h, hout⟩ := collatz_body n K B hs c hm hfuel (table [Collatz.«collatz_steps»] k) st
  refine table_call_pure st' (m := Collatz.«collatz_steps») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Collatz.Code.«collatz_steps_eq»]
  exact h

/-- **collatz.rb の `collatz_steps` は、n から 1 まで `K` 手で着くなら `K` を出力する。**
Spinel モードでは途中の値が `(int64Max - 1) / 3` 以下で、`K` が int64 に収まることを仮定する
（`3 * n + 1` が int64 に収まるため）。CRuby モードでは途中の値の上限 `B` は何でもよい。 -/
theorem collatz_rb (m : IntMode) (n K B : Nat) (hs : CollatzSteps B n K)
    (hm : m = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807 ∧ n ≤ 9223372036854775807)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn Collatz.«collatz_steps», .expr (.puts [.call "collatz_steps" [.int n]])] =
        DSL.expected (K : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct m [Collatz.«collatz_steps»] [("collatz_steps", [(n : Int)])] [.int K]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | ⟨_, _, h⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    ⟨K + 1, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact collatz_call n K B hs k' { mode := m, fuel := k' + 1 }
        (by rcases hm with h | ⟨h1, h2, _⟩; exact .inl h; exact .inr ⟨h1, h2⟩) (by simp; omega) st) .nil⟩

/-- **collatz.rb をそのまま実行すると、どちらのモードでも `0`、`8`、`111` を出力して正常終了する。** -/
theorem collatz_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Collatz.program = { stdout := "0\n8\n111\n", error := none } := by
  have h1 : CollatzSteps 10000 1 0 := collatzCheck_sound 10000 200 1 0 (by decide)
  have h6 : CollatzSteps 10000 6 8 := collatzCheck_sound 10000 200 6 8 (by decide)
  have h27 : CollatzSteps 10000 27 111 := collatzCheck_sound 10000 200 27 111 (by decide)
  have hm : m = .cruby ∨ (3 * 10000 + 1 ≤ 9223372036854775807 ∧ 111 ≤ 9223372036854775807) := .inr ⟨by omega, by omega⟩
  have h := callsProgram_correct m [Collatz.«collatz_steps»]
    [("collatz_steps", [1]), ("collatz_steps", [6]), ("collatz_steps", [27])] [.int 0, .int 8, .int 111]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨112, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons (fun st => collatz_call 1 0 10000 h1 k' { mode := m, fuel := k' + 1 }
          (by rcases hm with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, by omega⟩) (by simp) st)
        (.cons (fun st => collatz_call 6 8 10000 h6 k' { mode := m, fuel := k' + 1 }
          (by rcases hm with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, by omega⟩) (by simp; omega) st)
          (.cons (fun st => collatz_call 27 111 10000 h27 k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st) .nil))⟩
  exact h

end SpinelSem.Specs.Collatz
