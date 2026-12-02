import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Prime

/-!
# tests/programs/prime.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Prime.Code.<メソッド名>`）と、
それが評価器と一致すること（`Prime.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Prime.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Prime

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/prime.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Prime.program =
      { stdout := "true\nfalse\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-! ## gcd.rb -/

/-! ## prime.rb（while とローカル変数の再代入） -/

/-- 素数（Mathlib を使わないので自前で定義する）。 -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

instance : DecidablePred IsPrime := fun n =>
  decidable_of_iff (2 ≤ n ∧ ∀ d, d < n + 1 → d ∣ n → d = 1 ∨ d = n)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, fun d hd => h2 d (by have := Nat.le_of_dvd (by omega) hd; omega) hd⟩,
     fun ⟨h1, h2⟩ => ⟨h1, fun d _ hd => h2 d hd⟩⟩

/-- `[2, i)` に約数がなく、`(i - 1)² ≤ n < i²` なら、n は素数（逆も）。 -/
theorem prime_iff (n i : Nat) (hn : 2 ≤ n) (hi : 2 ≤ i) (hsq : (i - 1) * (i - 1) ≤ n) (hlt : n < i * i) :
    (∀ d, 2 ≤ d → d < i → ¬ d ∣ n) ↔ IsPrime n := by
  constructor
  · intro h
    refine ⟨hn, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    by_cases hd1 : d = 1
    · exact .inl hd1
    · right
      have hd0 : d ≠ 0 := by rintro rfl; simp at he; omega
      have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
      have hdi : i ≤ d := Nat.le_of_not_lt fun hlt => h d (by omega) hlt ⟨e, he⟩
      by_cases he1 : e = 1
      · subst he1; simp at he; exact he.symm
      · exfalso
        have hei : e < i := Nat.lt_of_not_le fun hie => by
          have := Nat.mul_le_mul hdi hie
          omega
        exact h e (by omega) hei ⟨d, by rw [he, Nat.mul_comm]⟩
  · intro hp d hd2 hdi hdv
    rcases hp.2 d hdv with h | h
    · omega
    · subst h
      have : 2 * (i - 1) ≤ (i - 1) * (i - 1) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
      omega

theorem prime_body (n : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 2 ^ 62) (hfuel : n + 1 < c.fuel)
    (call : Callee) (st : St) :
    ∃ b st', Prime.Code.«prime?» call c { st with env := [("n", .int n)] } = (.ok (.bool b), st') ∧
      (st'.out, st'.heap) = (st.out, st.heap) ∧ (b = true ↔ IsPrime n) := by
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  simp only [Prime.Code.«prime?», RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok,
    lit_run (hfs 2 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_lt, liftE_ok, truthy_bool]
  by_cases h2 : n < 2
  · have : ¬ IsPrime n := fun h => by have := h.1; omega
    simp [show (n : Int) < 2 by omega, this]
  · simp only [show ¬ ((n : Int) < 2) by omega, decide_false, Bool.false_eq_true, ite_false, RubyM.bind_run,
      bindO_ok, lit_run (hfs 2 (by omega) (by omega)), assign_run, RubyM.pure_run]
    generalize hW : whileM _ _ c _ = W
    have hmax : (9223372036854775807 : Int) = 9223372036854775807 := rfl
    let P : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ i : Nat, 2 ≤ i ∧ (i - 1) * (i - 1) ≤ n ∧
      s.env.lookup "n" = .int n ∧ s.env.lookup "i" = .int i ∧
      ∃ b : Bool, s.env.lookup "r" = .bool b ∧ (b = true ↔ ∀ d, 2 ≤ d → d < i → ¬ d ∣ n)
    let Q : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ i : Nat, 2 ≤ i ∧ (i - 1) * (i - 1) ≤ n ∧ n < i * i ∧
      ∃ b : Bool, s.env.lookup "r" = .bool b ∧ (b = true ↔ ∀ d, 2 ≤ d → d < i → ¬ d ∣ n)
    let μ : St → Nat := fun s => match s.env.lookup "i" with
      | .int i => ((n : Int) + 1 - i).toNat
      | _ => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 =>
      refine ⟨rfl, 2, by omega, by omega, rfl, ?_, true, ?_, ?_⟩
      · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
      · simp [Env.lookup_set_self]
      · simp; intro d h1 h2; omega
    case μ0 =>
      simp only [μ, Env.lookup_set_of_ne _ _ (show "i" ≠ "r" by decide), Env.lookup_set_self]
      omega
    case step =>
      clear hW
      rintro s ⟨hout, i, hi2, hsq, hn, hi, b, hr, hb⟩
      -- i * i が範囲に収まる
      have hii : Fits c.mode ((i : Int) * (i : Int)) := by
        rcases hm with h | h
        · rw [h]; exact fits_cruby _
        · have h31 : i - 1 ≤ 2 ^ 31 := by
            refine Nat.le_of_not_lt fun hgt => ?_
            have := Nat.mul_le_mul hgt hgt
            have : (2 ^ 31 + 1) * (2 ^ 31 + 1) ≤ n := Nat.le_trans this hsq
            omega
          have h31' : (i : Int) ≤ 2147483649 := by omega
          have : (i : Int) * i ≤ 2147483649 * 2147483649 :=
            Int.mul_le_mul h31' h31' (by omega) (by omega)
          exact fits_of_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.le_trans this (by decide))
      refine ⟨.bool (decide ((i : Int) * i ≤ n)), s, ?_, ?_, ?_⟩
      · simp only [RubyM.bind_run, var_run, hi, hn, bindO_ok, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_mul hii, evalBinOp_le, liftE_ok]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hcn : i * i ≤ n := by exact_mod_cast hc
        have hin : i ≤ n := Nat.le_trans (Nat.le_mul_self i) hcn
        have hi0 : (i : Int) ≠ 0 := by omega
        have hmod : Int.fmod (n : Int) (i : Int) = ((n % i : Nat) : Int) := (Int.ofNat_fmod n i).symm
        have hfit : ∀ z : Int, 0 ≤ z → z ≤ n + 1 → Fits c.mode z := fun z h0 h1 =>
          fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
        have hfm : Fits c.mode (Int.fmod (n : Int) (i : Int)) := by
          rw [hmod]; exact hfit _ (by omega) (by have := Nat.mod_le n i; omega)
        have hadd : Fits c.mode ((i : Int) + 1) := hfit _ (by omega) (by omega)
        by_cases hd : n % i = 0
        · refine ⟨.int ((i : Int) + 1),
            { s with env := (s.env.set "r" (.bool false)).set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp [RubyM.bind_run, var_run, hi, hn, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_mod hi0 hfm, hmod, liftE_ok,
              lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hd,
              assign_run, Env.lookup_set_of_ne, evalBinOp_add hadd]
          · refine ⟨hout, i + 1, by omega, by simpa using hcn, ?_, ?_, false, ?_, ?_⟩
            · simp [Env.lookup_set_of_ne, hn]
            · simp [Env.lookup_set_self]
            · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
            · simp only [Bool.false_eq_true, false_iff]
              intro h
              exact h i hi2 (by omega) (Nat.dvd_of_mod_eq_zero hd)
          · simp only [μ, hi, Env.lookup_set_self]
            omega
        · refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · have hd' : ¬ (((n % i : Nat) : Int) = 0) := by omega
            have hd'' : ¬ ((n : Int) % (i : Int) = 0) := by omega
            simp [hd'', RubyM.bind_run, var_run, hi, hn, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_mod hi0 hfm, hmod, liftE_ok,
              lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hd',
              assign_run, evalBinOp_add hadd]
          · refine ⟨hout, i + 1, by omega, by simpa using hcn, ?_, ?_, b, ?_, ?_⟩
            · simp [Env.lookup_set_of_ne, hn]
            · simp [Env.lookup_set_self]
            · simp [Env.lookup_set_of_ne, hr]
            · rw [hb]
              constructor
              · intro h d h1 h2 hdv
                by_cases hdi : d = i
                · subst hdi; exact hd (Nat.mod_eq_zero_of_dvd hdv)
                · exact h d h1 (by omega) hdv
              · intro h d h1 h2; exact h d h1 (by omega)
          · simp only [μ, hi, Env.lookup_set_self]
            omega
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not, Int.not_le] at hc
        exact ⟨hout, i, hi2, hsq, by exact_mod_cast hc, b, hr, hb⟩
    obtain ⟨s', rfl, hout, i, hi2, hsq, hlt, b, hr, hb⟩ := hres
    simp only [bindO_ok, var_run, hr]
    exact ⟨b, s', rfl, hout, hb.trans (prime_iff n i (by omega) hi2 hsq hlt)⟩

/-- `prime?(n)` の呼び出しは「n が素数か」を返し、状態を変えない。while の上限は n + 2 以上、
Spinel モードでは n ≤ 2^62（`i * i` が int64 に収まるため）。 -/
theorem prime_call (n : Nat) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 2 ^ 62) (hfuel : n + 1 < c.fuel)
    (st : St) :
    table [Prime.«prime?»] (k + 1) "prime?" [.int n] c st = (.ok (.bool (decide (IsPrime n))), st) := by
  obtain ⟨b, st', h, hout, hb⟩ := prime_body n c hm hfuel (table [Prime.«prime?»] k) st
  have hbd : b = decide (IsPrime n) := by
    cases b <;> simp_all
  subst hbd
  refine table_call_pure st' (m := Prime.«prime?») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Prime.Code.«prime?_eq»]
  exact h

/-- **prime.rb の `prime?` は、CRuby モードでは どんな n でも、Spinel モードでは n ≤ 2^62 なら、
「n が素数か」（`true` / `false`）を出力する。** -/
theorem prime_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 2 ^ 62) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn Prime.«prime?», .expr (.puts [.call "prime?" [.int n]])] =
        { stdout := if IsPrime n then "true\n" else "false\n", error := none } := by
  have h := callsProgram_correct m [Prime.«prime?»] [("prime?", [(n : Int)])] [.bool (decide (IsPrime n))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    ⟨n + 2, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact prime_call n k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases hp : IsPrime n <;> simp [expectedLines, Value.toS, hp]

/-- **prime.rb をそのまま実行すると、どちらのモードでも `true`、`false`、`true` を出力して正常終了する**（2 と 97 は素数、91 = 7 × 13）。 -/
theorem prime_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Prime.program = { stdout := "true\nfalse\ntrue\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have hm : ∀ n : Nat, n ≤ 97 → m = .cruby ∨ n ≤ 2 ^ 62 := fun n h => .inr (by omega)
  have h := callsProgram_correct m [Prime.«prime?»] [("prime?", [2]), ("prime?", [91]), ("prime?", [97])]
    [.bool (decide (IsPrime 2)), .bool (decide (IsPrime 91)), .bool (decide (IsPrime 97))]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨99, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons (fun st => prime_call 2 k' { mode := m, fuel := k' + 1 } (hm 2 (by omega)) (by simp; omega) st)
        (.cons (fun st => prime_call 91 k' { mode := m, fuel := k' + 1 } (hm 91 (by omega)) (by simp; omega) st)
          (.cons (fun st => prime_call 97 k' { mode := m, fuel := k' + 1 } (hm 97 (by omega)) (by simp; omega) st) .nil))⟩
  have h2 : IsPrime 2 := by decide
  have h91 : ¬ IsPrime 91 := by decide
  have h97 : IsPrime 97 := by decide
  simp only [h2, h91, h97, decide_true, decide_false] at h
  exact h

end SpinelSem.Specs.Prime
