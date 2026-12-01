import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DoWhile
import SpinelSem.DoWhileLemmas
import SpinelSem.Specs.Grades

/-!
# tests/programs/do_while.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DoWhile.Code.<メソッド名>`）と、
それが評価器と一致すること（`DoWhile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DoWhile.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DoWhile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/do_while.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DoWhile.program =
      { stdout := "1\n1\n2\n5\n0\n1\n8\n1\n1\n1\n5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby
open SpinelSem.Specs.Grades (digitsSpec digitsSpec_lt10 digitsSpec_ge10 digitsSpec_le digitsSpec_pos)

/-!
### BalasRuby 段階15: `begin ... end while` / `begin ... end until` を使う Ruby のプログラムの定理

`tests/programs/do_while.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-do-while-round15.md）。
流れは段階11（`Specs/Grades.lean`）と同じで、翻訳した Lean のコード（`FromRuby/DoWhile.lean` の `Code.«m»`）について
仕様を示す。繰り返しは `doWhileM_inv_eq`（本体の直前の状態に置く不変条件）で扱う。
-/

/-- do_while.rb のメソッド表（後に定義したものが先頭）。 -/
def dwMethods : Methods := [DoWhile.«at_least_once», DoWhile.«popcount», DoWhile.«num_digits»]

/-! ## at_least_once（本体は少なくとも1回） -/

/-- `at_least_once(n)` の仕様: n が 1 以下でも 1（本体を先に1回実行するので）。 -/
def atLeastOnceSpec (n : Int) : Int := max n 1

/-- `at_least_once(n)` の本体は `max n 1` を返し、出力しない。Spinel モードでは n が int64 に収まること。
繰り返しの上限は `max n 1` より大きいこと。 -/
theorem at_least_once_body (n : Int) (call : Callee) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : (max n 1).toNat < c.fuel) (st : St) :
    ∃ st', DoWhile.Code.«at_least_once» call c { st with env := [("n", .int n)] } =
      (.ok (.int (atLeastOnceSpec n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ max n 1 → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  simp only [DoWhile.Code.«at_least_once», RubyM.bind_run, bindO_ok,
    lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 0), assign_run]
  generalize hW : doWhileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ j : Int, s.env.lookup "k" = .int j ∧ s.env.lookup "n" = .int n ∧
      0 ≤ j ∧ j < max n 1 ∧ (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "k" = .int (max n 1) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "k" with
    | .int x => (max n 1 - x).toNat
    | _ => 0
  have hres := doWhileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨0, by simp [rubym], by simp [rubym], by omega, by omega, rfl⟩
  case μ0 => simp only [μ, rubym]; simp; omega
  case step =>
    clear hW
    rintro s ⟨j, hk, hn, hj0, hj1, hout⟩
    have hadd : Fits c.mode (j + 1) := hfit _ (by omega) (by omega)
    refine ⟨.int (j + 1), { s with env := s.env.set "k" (.int (j + 1)) }, ?_, ?_⟩
    · simp [rubym, hk, evalBinOp_add hadd,
        lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1)]
    refine ⟨.bool (decide (j + 1 < n)), { s with env := s.env.set "k" (.int (j + 1)) }, ?_, ?_, ?_⟩
    · simp [rubym, hn, evalBinOp_lt]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      refine ⟨⟨j + 1, by simp [rubym], by simp [rubym, hn], by omega, by omega, hout⟩, ?_⟩
      simp only [μ, rubym, hk]; simp; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      exact ⟨by simp [rubym]; omega, hout⟩
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1, atLeastOnceSpec], hq2⟩

/-- `at_least_once(n)` の呼び出しは `max n 1` を返し、状態を変えない。 -/
theorem at_least_once_call (n : Int) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : (max n 1).toNat < c.fuel) (st : St) :
    table dwMethods (k + 1) "at_least_once" [.int n] c st = (.ok (.int (atLeastOnceSpec n)), st) := by
  obtain ⟨st', h, hout⟩ := at_least_once_body n (table dwMethods k) c hm hfuel st
  rw [table_call (m := DoWhile.«at_least_once») rfl rfl (by rw [DoWhile.Code.«at_least_once_eq»]; exact h)]
  cases st; cases st'; simp_all

/-! ## num_digits（begin ... end while） -/

/-- `num_digits(n)` の本体（`begin ... end while`）は、段階11の `digits(n)`（`until` で書いたもの）と同じ
`digitsSpec n` を返し、出力しない。Spinel モードでは n が int64 に収まること。繰り返しの上限は桁数より大きいこと。 -/
theorem num_digits_body (n : Nat) (call : Callee) (c : Ctx) (hm : c.mode = .cruby ∨ n < 9223372036854775807)
    (hfuel : digitsSpec n < c.fuel) (st : St) :
    ∃ st', DoWhile.Code.«num_digits» call c { st with env := [("n", .int n)] } =
      (.ok (.int (digitsSpec n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ n + 1 → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  have hdle : digitsSpec n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [digitsSpec_lt10 (by decide)]; omega
    · have := digitsSpec_le n h0; omega
  have h10 : Fits c.mode 10 := fits_of_nonneg (by decide) (by decide)
  simp only [DoWhile.Code.«num_digits», RubyM.bind_run, bindO_ok,
    lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 0), assign_run]
  generalize hW : doWhileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ cur d : Nat, s.env.lookup "n" = .int cur ∧ s.env.lookup "c" = .int d ∧
      d + digitsSpec cur = digitsSpec n ∧ cur ≤ n ∧ (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "c" = .int (digitsSpec n) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "n" with
    | .int x => digitsSpec x.toNat
    | _ => 0
  have hres := doWhileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨n, 0, by simp [rubym], by simp [rubym], by omega, by omega, rfl⟩
  case μ0 => simpa [μ, rubym, Env.set, Env.lookup_cons] using hfuel
  case step =>
    clear hW
    rintro s ⟨cur, d, hn, hd, hinv, hcur, hout⟩
    have hpos := digitsSpec_pos cur
    have hadd : Fits c.mode ((d : Int) + 1) := hfit _ (by omega) (by omega)
    have hdiv : Int.fdiv (cur : Int) 10 = ((cur / 10 : Nat) : Int) := (Int.ofNat_fdiv cur 10).symm
    have hfd : Fits c.mode (Int.fdiv (cur : Int) 10) := hdiv ▸ hfit _ (by omega) (by omega)
    refine ⟨.int ((cur / 10 : Nat) : Int),
      { s with env := (s.env.set "c" (.int ((d : Int) + 1))).set "n" (.int ((cur / 10 : Nat) : Int)) }, ?_, ?_⟩
    · simp [rubym, hn, hd, evalBinOp_add hadd, evalBinOp_div (by decide) hfd, hdiv,
        lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1)]
    refine ⟨.bool (decide (((cur / 10 : Nat) : Int) > 0)),
      { s with env := (s.env.set "c" (.int ((d : Int) + 1))).set "n" (.int ((cur / 10 : Nat) : Int)) }, ?_, ?_, ?_⟩
    · simp [rubym, evalBinOp_gt, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 0)]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hc' : 10 ≤ cur := by omega
      have hds := digitsSpec_ge10 hc'
      have ht : ((cur / 10 : Nat) : Int).toNat = cur / 10 := by omega
      refine ⟨⟨cur / 10, d + 1, by simp [rubym], by simp [rubym], by omega, by omega, hout⟩, ?_⟩
      simp only [μ, rubym, hn, Env.lookup_set_self]
      rw [ht, show ((cur : Int)).toNat = cur by omega, hds]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      have hc' : cur < 10 := by omega
      rw [digitsSpec_lt10 hc'] at hinv
      exact ⟨by simp [rubym]; omega, hout⟩
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1], hq2⟩

/-- `num_digits(n)` の呼び出しは `digitsSpec n` を返し、状態を変えない。 -/
theorem num_digits_call (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n < 9223372036854775807)
    (hfuel : digitsSpec n < c.fuel) (st : St) :
    table dwMethods (k + 1) "num_digits" [.int n] c st = (.ok (.int (digitsSpec n)), st) := by
  obtain ⟨st', h, hout⟩ := num_digits_body n (table dwMethods k) c hm hfuel st
  rw [table_call (m := DoWhile.«num_digits») rfl rfl (by rw [DoWhile.Code.«num_digits_eq»]; exact h)]
  cases st; cases st'; simp_all

/-- `begin ... end while` で書いた `num_digits` と、段階11の `until` で書いた `digits`（grades.rb）は、
0 以上のすべての n で同じ値を返す（どちらも `digitsSpec n`）。 -/
theorem num_digits_eq_digits (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n < 9223372036854775807)
    (hfuel : digitsSpec n < c.fuel) (st : St) :
    table dwMethods (k + 1) "num_digits" [.int n] c st = table Specs.Grades.gMethods (k + 1) "digits" [.int n] c st := by
  rw [num_digits_call n k c hm hfuel st,
    Specs.Grades.digits_call n k c (by rcases hm with h | h; exact .inl h; exact .inr (by omega)) hfuel st]

/-! ## popcount（begin ... end until） -/

/-- 2 進で 1 の桁の数（仕様）。 -/
def popSpec (n : Nat) : Nat := if n = 0 then 0 else n % 2 + popSpec (n / 2)
termination_by n
decreasing_by omega

/-- 2 進の桁数（繰り返しの回数の上限に使う）。 -/
def binLen (n : Nat) : Nat := if n = 0 then 0 else binLen (n / 2) + 1
termination_by n
decreasing_by omega

theorem popSpec_step (n : Nat) : popSpec n = n % 2 + popSpec (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [popSpec]; simp [popSpec]
  · rw [popSpec]; simp [show n ≠ 0 by omega]

theorem popSpec_le (n : Nat) : popSpec n ≤ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [popSpec]; simp
    · rw [popSpec_step]; have := ih (n / 2) (by omega); omega

theorem binLen_lt {n : Nat} (h : n ≠ 0) : binLen (n / 2) < binLen n := by
  conv => rhs; rw [binLen]
  simp [h]

/-- `popcount(n)` の本体（`begin ... end until`）は `popSpec n` を返し、出力しない（n = 0 でも本体を1回実行して 0）。
Spinel モードでは n が int64 に収まること。繰り返しの上限は 2 進の桁数より大きいこと。 -/
theorem popcount_body (n : Nat) (call : Callee) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : binLen n < c.fuel) (st : St) :
    ∃ st', DoWhile.Code.«popcount» call c { st with env := [("n", .int n)] } =
      (.ok (.int (popSpec n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ n → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  have hple := popSpec_le n
  have h2 : Fits c.mode 2 := fits_of_nonneg (by decide) (by decide)
  have h0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  simp only [DoWhile.Code.«popcount», RubyM.bind_run, bindO_ok, lit_run h0, assign_run]
  generalize hW : doWhileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ cur acc : Nat, s.env.lookup "n" = .int cur ∧ s.env.lookup "s" = .int acc ∧
      acc + popSpec cur = popSpec n ∧ cur ≤ n ∧ (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "s" = .int (popSpec n) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "n" with
    | .int x => binLen x.toNat
    | _ => 0
  have hres := doWhileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨n, 0, by simp [rubym], by simp [rubym], by omega, by omega, rfl⟩
  case μ0 => simpa [μ, rubym, Env.set, Env.lookup_cons] using hfuel
  case step =>
    clear hW
    rintro s ⟨cur, acc, hn, hs, hinv, hcur, hout⟩
    have hstep := popSpec_step cur
    have hmod : Int.fmod (cur : Int) 2 = ((cur % 2 : Nat) : Int) := (Int.ofNat_fmod cur 2).symm
    have hdiv : Int.fdiv (cur : Int) 2 = ((cur / 2 : Nat) : Int) := (Int.ofNat_fdiv cur 2).symm
    have hfm : Fits c.mode (Int.fmod (cur : Int) 2) := hmod ▸ hfit _ (by omega) (by omega)
    have hfd : Fits c.mode (Int.fdiv (cur : Int) 2) := hdiv ▸ hfit _ (by omega) (by omega)
    have hadd : Fits c.mode ((acc : Int) + ((cur % 2 : Nat) : Int)) := hfit _ (by omega) (by omega)
    refine ⟨.int ((cur / 2 : Nat) : Int),
      { s with env := (s.env.set "s" (.int ((acc : Int) + ((cur % 2 : Nat) : Int)))).set "n" (.int ((cur / 2 : Nat) : Int)) },
      ?_, ?_⟩
    · have hadd' : Fits c.mode ((acc : Int) + (cur : Int) % 2) := hfit _ (by omega) (by omega)
      have hfd' : Fits c.mode ((cur : Int) / 2) := hfit _ (by omega) (by omega)
      simp [rubym, hn, hs, evalBinOp_mod (by decide) hfm, hmod, evalBinOp_add hadd', h2]
      simp [evalBinOp_div (by decide) hfd, hdiv, rubym]
    refine ⟨.bool (!decide (((cur / 2 : Nat) : Int) = 0)),
      { s with env := (s.env.set "s" (.int ((acc : Int) + ((cur % 2 : Nat) : Int)))).set "n" (.int ((cur / 2 : Nat) : Int)) },
      ?_, ?_, ?_⟩
    · simp [rubym, evalBinOp_eq, h0, notM_run]
    · intro hc
      simp only [truthy_bool, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      have hne : cur ≠ 0 := by omega
      have hl := binLen_lt hne
      refine ⟨⟨cur / 2, acc + cur % 2, by simp [rubym], by simp [rubym], by omega, by omega, hout⟩, ?_⟩
      simp only [μ, rubym, hn, Env.lookup_set_self]
      rw [show ((cur / 2 : Nat) : Int).toNat = cur / 2 by omega, show ((cur : Int)).toNat = cur by omega]
      exact hl
    · intro hc
      simp only [truthy_bool, Bool.not_eq_false', decide_eq_true_eq] at hc
      have h0' : cur / 2 = 0 := by omega
      have hp0 : popSpec 0 = 0 := by rw [popSpec]; simp
      rw [h0', hp0] at hstep
      exact ⟨by simp [rubym]; omega, hout⟩
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1], hq2⟩

/-- `popcount(n)` の呼び出しは `popSpec n` を返し、状態を変えない。 -/
theorem popcount_call (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : binLen n < c.fuel) (st : St) :
    table dwMethods (k + 1) "popcount" [.int n] c st = (.ok (.int (popSpec n)), st) := by
  obtain ⟨st', h, hout⟩ := popcount_body n (table dwMethods k) c hm hfuel st
  rw [table_call (m := DoWhile.«popcount») rfl rfl (by rw [DoWhile.Code.«popcount_eq»]; exact h)]
  cases st; cases st'; simp_all

end SpinelSem.Specs.DoWhile
