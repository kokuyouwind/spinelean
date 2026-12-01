import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Grades
import SpinelSem.RangeLemmas

/-!
# tests/programs/grades.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Grades.Code.<メソッド名>`）と、
それが評価器と一致すること（`Grades.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Grades.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Grades

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/grades.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Grades.program =
      { stdout := "A\nB\nC\ninvalid\ninvalid\ntrue\nfalse\n5050\n0\n0\n42\n100\n1\n4\n2030\n2030\n-10\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階11: Range・範囲のパターンの case・until・修飾子を使う Ruby のプログラムの定理

`tests/programs/grades.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-range-until.md）。
流れは段階10（`Specs/Calendar.lean`）と同じで、翻訳した Lean のコード（`FromRuby/Grades.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
-/

/-- grades.rb のメソッド表（後に定義したものが先頭）。 -/
def gMethods : Methods :=
  [Grades.«round_up10», Grades.«digits», Grades.«clamp», Grades.«range_sum», Grades.«valid?», Grades.«grade»]

/-- 成績の仕様。 -/
def gradeSpec (x : Int) : String :=
  if 90 ≤ x ∧ x ≤ 100 then "A"
  else if 80 ≤ x ∧ x < 90 then "B"
  else if 70 ≤ x ∧ x < 80 then "C"
  else if 0 ≤ x ∧ x < 70 then "D"
  else "invalid"

theorem grade_call (x : Int) (k : Nat) (c : Ctx) (st : St) :
    table gMethods (k + 1) "grade" [.int x] c st = (.ok (.str (gradeSpec x)), st) := by
  refine table_call_pure { st with env := [("score", .int x)] } (m := Grades.«grade») rfl rfl ?_ rfl
  rw [Grades.Code.«grade_eq»]
  simp [rubym, Grades.Code.«grade», Grades.«grade», gradeSpec]
  repeat' split
  all_goals rfl

/-- 点数として正しいかの仕様（Range#include?）。 -/
theorem valid_call (x : Int) (k : Nat) (c : Ctx) (st : St) :
    table gMethods (k + 2) "valid?" [.int x] c st = (.ok (.bool (decide (0 ≤ x ∧ x ≤ 100))), st) := by
  refine table_call_pure { st with env := [("score", .int x)] } (m := Grades.«valid?») rfl rfl ?_ rfl
  rw [Grades.Code.«valid?_eq»]
  simp [rubym, Grades.Code.«valid?», Grades.«valid?»]

/-- 0 から 100 に丸める仕様。 -/
def clampSpec (x : Int) : Int := if x < 0 then 0 else min x 100

theorem clamp_call (x : Int) (k : Nat) (c : Ctx) (st : St) :
    table gMethods (k + 3) "clamp" [.int x] c st = (.ok (.int (clampSpec x)), st) := by
  refine table_call_pure' (m := Grades.«clamp») rfl rfl ?_
  rw [Grades.Code.«clamp_eq»]
  by_cases h1 : x < 0 <;> by_cases h2 : x ≤ 100 <;>
    simp [rubym, Grades.Code.«clamp», Grades.«clamp», clampSpec, h1, h2]
  all_goals exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl⟩

/-! ## range_sum（`(a..b).each`） -/

/-- a から始めて i 個の整数の和 `a + (a + 1) + ... + (a + i - 1)`。 -/
def psum (a : Int) : Nat → Int
  | 0 => 0
  | i + 1 => psum a i + (a + i)

/-- 範囲 `a..b` の中の整数の和（仕様）。a > b なら 0。 -/
def rangeSum (a b : Int) : Int := psum a (rangeLen a b false)

/-- 和の公式: `2 × (a + ... + (a + n - 1)) = n × (2a + n - 1)`。 -/
theorem psum_formula (a : Int) : ∀ n : Nat, 2 * psum a n = n * (2 * a + n - 1)
  | 0 => by simp [psum]
  | n + 1 => by
    rw [psum, Int.mul_add, psum_formula a n]
    push_cast
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega

/-- **範囲の和の公式**: `2 × rangeSum a b = (a + b)(b - a + 1)`（a ≤ b のとき）。 -/
theorem rangeSum_formula (a b : Int) (h : a ≤ b) : 2 * rangeSum a b = (a + b) * (b - a + 1) := by
  have hl : (rangeLen a b false : Int) = b - a + 1 := by simp [rangeLen]; omega
  rw [rangeSum, psum_formula, hl]
  have : 2 * a + (b - a + 1) - 1 = a + b := by omega
  rw [this, Int.mul_comm]

theorem rangeSum_empty (a b : Int) (h : b < a) : rangeSum a b = 0 := by
  have : rangeLen a b false = 0 := by simp [rangeLen]; omega
  simp [rangeSum, this, psum]

theorem psum_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n, 0 ≤ psum a n
  | 0 => by simp [psum]
  | n + 1 => by have := psum_nonneg ha n; simp only [psum]; omega

theorem psum_mono {a : Int} (ha : 0 ≤ a) {i : Nat} : ∀ n, i ≤ n → psum a i ≤ psum a n
  | 0, h => by obtain rfl : i = 0 := by omega
               exact Int.le_refl _
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · have := psum_mono ha (i := i) n (by omega); simp only [psum]; omega
    · obtain rfl : i = n + 1 := by omega
      exact Int.le_refl _

/-- `range_sum(a, b)` の呼び出しは `rangeSum a b` を返し、状態を変えない。
Spinel モードでは a ≥ 0 で、和が int64 に収まること。繰り返しの上限は要素の数より大きいこと。 -/
theorem range_sum_call (a b : Int) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ (0 ≤ a ∧ rangeSum a b ≤ 9223372036854775807))
    (hfuel : rangeLen a b false < c.fuel) :
    table gMethods (k + 4) "range_sum" [.int a, .int b] c st = (.ok (.int (rangeSum a b)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ rangeLen a b false → Fits c.mode (psum a i) := fun i hi => by
    rcases hm with h | ⟨ha, hs⟩
    · exact .inl h
    · have h1 := psum_mono ha (rangeLen a b false) hi
      have h0 := psum_nonneg ha i
      exact fits_of_nonneg h0 (by simp only [rangeSum] at hs; omega)
  let S : Nat → St := fun i =>
    { env := [("s", .int (psum a i)), ("a", .int a), ("b", .int b)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table gMethods (k + 3)) (.range a b false) "each" []
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))) c (S 0) =
      (.ok (.range a b false), S (rangeLen a b false)) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))).run ws c s
    have hstep : ∀ i, i < rangeLen a b false → ∀ s, s = S i → ∃ v s',
        blk [.int (a + i)] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode (psum a i + (a + i)) := hfit (i + 1) (by omega)
      refine ⟨.int (psum a (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, psum]
    obtain ⟨s', h, hs'⟩ := each_range_inv (blk := blk) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      hstep hfuel rfl
    rw [sendBlock_range, ← hs']; exact h
  refine table_call_pure (m := Grades.«range_sum») (S (rangeLen a b false)) rfl rfl ?_ rfl
  rw [Grades.Code.«range_sum_eq»]
  have hs0 : ({ env := Env.set [("a", Value.int a), ("b", Value.int b)] "s" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, psum]
  have hp : Grades.«range_sum».params = ["a", "b"] := rfl
  simp only [Grades.Code.«range_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.int b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_run, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, rangeSum]

/-! ## digits（until） -/

/-- 10 進の桁数（仕様）。 -/
def digitsSpec (n : Nat) : Nat := if n < 10 then 1 else digitsSpec (n / 10) + 1
termination_by n
decreasing_by omega

theorem digitsSpec_lt10 {n : Nat} (h : n < 10) : digitsSpec n = 1 := by
  rw [digitsSpec]; simp [h]

theorem digitsSpec_ge10 {n : Nat} (h : 10 ≤ n) : digitsSpec n = digitsSpec (n / 10) + 1 := by
  rw [digitsSpec]; simp [show ¬ n < 10 by omega]

theorem digitsSpec_le (n : Nat) (h : 1 ≤ n) : digitsSpec n ≤ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with h10 | h10
    · rw [digitsSpec_lt10 h10]; exact h
    · rw [digitsSpec_ge10 h10]; have := ih (n / 10) (by omega) (by omega); omega

theorem digitsSpec_pos (n : Nat) : 1 ≤ digitsSpec n := by
  rcases Nat.lt_or_ge n 10 with h10 | h10
  · simp [digitsSpec_lt10 h10]
  · rw [digitsSpec_ge10 h10]; omega

/-- `digits(n)` の本体（until）は `digitsSpec n` を返し、出力しない。
Spinel モードでは n が int64 に収まること。繰り返しの上限は桁数より大きいこと。 -/
theorem digits_body (n : Nat) (call : Callee) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : digitsSpec n < c.fuel) (st : St) :
    ∃ st', Grades.Code.«digits» call c { st with env := [("n", .int n)] } =
      (.ok (.int (digitsSpec n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ n → Fits c.mode z := fun z h0 h1 =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
  have h10 : Fits c.mode 10 := fits_of_nonneg (by decide) (by decide)
  simp only [Grades.Code.«digits», RubyM.bind_run, bindO_ok, lit_run (fits_of_nonneg (by omega) (by omega) : Fits c.mode 1),
    assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ cur d : Nat, s.env.lookup "n" = .int cur ∧ s.env.lookup "d" = .int d ∧
      d + digitsSpec cur = digitsSpec n + 1 ∧ cur ≤ n ∧ 1 ≤ d ∧ (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "d" = .int (digitsSpec n) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "n" with
    | .int x => digitsSpec x.toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨n, 1, by simp [rubym], by simp [rubym], by omega, by omega, by omega, rfl⟩
  case μ0 => simpa [μ, rubym, Env.set, Env.lookup_cons] using hfuel
  case step =>
    clear hW
    rintro s ⟨cur, d, hn, hd, hinv, hcur, hd1, hout⟩
    refine ⟨.bool (!decide ((cur : Int) < 10)), s, by simp [rubym, hn, h10], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] at hc
      have hc' : 10 ≤ cur := by exact_mod_cast hc
      have hds := digitsSpec_ge10 hc'
      have hle := digitsSpec_le n (by omega)
      have hpos := digitsSpec_pos (cur / 10)
      have ht : ((cur : Int) / 10).toNat = cur / 10 := by omega
      have hdiv : Int.fdiv (cur : Int) 10 = ((cur / 10 : Nat) : Int) := (Int.ofNat_fdiv cur 10).symm
      have hfd : Fits c.mode (Int.fdiv (cur : Int) 10) := hdiv ▸ hfit _ (by omega) (by omega)
      have hadd : Fits c.mode ((d : Int) + 1) := hfit _ (by omega) (by omega)
      refine ⟨.int ((d : Int) + 1), { s with env := (s.env.set "n" (.int ((cur / 10 : Nat) : Int))).set "d" (.int ((d : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp [rubym, hn, hd, evalBinOp_div (by decide) hfd, hdiv, evalBinOp_add hadd]
      · refine ⟨cur / 10, d + 1, by simp [rubym], by simp [rubym], by omega, by omega, by omega, hout⟩
      · simp [μ, hn, rubym, hds, ht]
    · intro hc
      simp only [truthy_bool, Bool.not_eq_false', decide_eq_true_eq] at hc
      have hc' : cur < 10 := by exact_mod_cast hc
      rw [digitsSpec_lt10 hc'] at hinv
      exact ⟨by rw [hd]; congr 1; omega, hout⟩
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1], hq2⟩

/-- `digits(n)` の呼び出しは `digitsSpec n` を返し、状態を変えない。 -/
theorem digits_call (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : digitsSpec n < c.fuel) (st : St) :
    table gMethods (k + 1) "digits" [.int n] c st = (.ok (.int (digitsSpec n)), st) := by
  obtain ⟨st', h, hout⟩ := digits_body n (table gMethods k) c hm hfuel st
  rw [table_call (m := Grades.«digits») rfl rfl (by rw [Grades.Code.«digits_eq»]; exact h)]
  cases st; cases st'; simp_all

/-! ## round_up10（修飾子の while） -/

/-- n 以上の最小の 10 の倍数（仕様）。 -/
def roundUp10 (n : Int) : Int := n + (10 - n % 10) % 10

theorem roundUp10_spec (n : Int) : roundUp10 n % 10 = 0 ∧ n ≤ roundUp10 n ∧ roundUp10 n < n + 10 := by
  simp only [roundUp10]; omega

/-- `round_up10(n)` の本体（修飾子の while）は `roundUp10 n` を返し、出力しない。
Spinel モードでは n + 9 が int64 に収まること。繰り返しの上限は 9 より大きいこと。 -/
theorem round_up10_body (n : Int) (call : Callee) (c : Ctx)
    (hm : c.mode = .cruby ∨ (-9223372036854775808 ≤ n ∧ n + 9 ≤ 9223372036854775807))
    (hfuel : 9 < c.fuel) (st : St) :
    ∃ st', Grades.Code.«round_up10» call c { st with env := [("n", .int n)] } =
      (.ok (.int (roundUp10 n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hr := roundUp10_spec n
  have hfit : ∀ z : Int, n ≤ z → z ≤ n + 9 → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  have h10 : Fits c.mode 10 := fits_of_nonneg (by decide) (by decide)
  have h0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by decide) (by decide)
  simp only [Grades.Code.«round_up10», RubyM.bind_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => ∃ cur : Int, s.env.lookup "n" = .int cur ∧ n ≤ cur ∧ cur ≤ roundUp10 n ∧
      (s.out, s.heap) = (st.out, st.heap)
  let Q : St → Prop := fun s => s.env.lookup "n" = .int (roundUp10 n) ∧ (s.out, s.heap) = (st.out, st.heap)
  let μ : St → Nat := fun s => match s.env.lookup "n" with
    | .int x => (roundUp10 n - x).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨n, by simp [rubym], by omega, by omega, rfl⟩
  case μ0 => simp only [μ, rubym]; simp; omega
  case step =>
    clear hW
    rintro s ⟨cur, hn, hlo, hhi, hout⟩
    have hmod : Int.fmod cur 10 = cur % 10 := Int.fmod_eq_emod_of_nonneg cur (by decide)
    have hfm : Fits c.mode (Int.fmod cur 10) := fits_of_or (.inr ⟨by omega, by omega⟩)
    refine ⟨.bool (decide (cur % 10 ≠ 0)), s, by simp [rubym, hn, evalBinOp_mod (by decide) hfm, hmod, evalBinOp_ne], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hadd : Fits c.mode (cur + 1) := hfit _ (by omega) (by omega)
      refine ⟨.int (cur + 1), { s with env := s.env.set "n" (.int (cur + 1)) }, ?_, ?_, ?_⟩
      · simp [rubym, hn, evalBinOp_add hadd]
      · exact ⟨cur + 1, by simp [rubym], by omega, by omega, hout⟩
      · simp [μ, hn, rubym]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Decidable.not_not] at hc
      exact ⟨by rw [hn]; congr 1; omega, hout⟩
  obtain ⟨s', rfl, hq1, hq2⟩ := hres
  exact ⟨_, by simp [rubym, hq1], hq2⟩

/-- `round_up10(n)` の呼び出しは `roundUp10 n` を返し、状態を変えない。 -/
theorem round_up10_call (n : Int) (k : Nat) (c : Ctx)
    (hm : c.mode = .cruby ∨ (-9223372036854775808 ≤ n ∧ n + 9 ≤ 9223372036854775807))
    (hfuel : 9 < c.fuel) (st : St) :
    table gMethods (k + 1) "round_up10" [.int n] c st = (.ok (.int (roundUp10 n)), st) := by
  obtain ⟨st', h, hout⟩ := round_up10_body n (table gMethods k) c hm hfuel st
  rw [table_call (m := Grades.«round_up10») rfl rfl (by rw [Grades.Code.«round_up10_eq»]; exact h)]
  cases st; cases st'; simp_all

/-! ## ファイル全体 -/

/-- grades.rb の定義の並び（ファイルに書いた順）。 -/
def gDefs : List MethodDef :=
  [Grades.«grade», Grades.«valid?», Grades.«range_sum», Grades.«clamp», Grades.«digits», Grades.«round_up10»]

theorem grades_program_eq : Grades.program = callsProgramE gDefs
    [("grade", [.int 95]), ("grade", [.int 80]), ("grade", [.int 79]), ("grade", [.int (-1)]), ("grade", [.int 101]),
     ("valid?", [.int 100]), ("valid?", [.int 101]), ("range_sum", [.int 1, .int 100]), ("range_sum", [.int 5, .int 4]),
     ("clamp", [.int (-7)]), ("clamp", [.int 42]), ("clamp", [.int 250]), ("digits", [.int 0]), ("digits", [.int 2027]),
     ("round_up10", [.int 2027]), ("round_up10", [.int 2030]), ("round_up10", [.int (-15)])] := rfl

theorem callReturns_ints (m : IntMode) (k : Nat) (f : String) (xs : List Int) (v : Value)
    (hx : ∀ x ∈ xs, Fits m x) (h : ∀ st, table gMethods k f (xs.map Value.int) { mode := m, fuel := k } st = (.ok v, st)) :
    CallReturns m gMethods k (f, xs.map Expr.int) v :=
  ⟨xs.map Value.int, fun _ _ => denoteArgs_ints xs hx, h⟩

theorem digitsSpec_2027 : digitsSpec 2027 = 4 := by
  rw [digitsSpec_ge10 (by decide), digitsSpec_ge10 (by decide), digitsSpec_ge10 (by decide), digitsSpec_lt10 (by decide)]

theorem digitsSpec_0 : digitsSpec 0 = 1 := digitsSpec_lt10 (by decide)

theorem rangeLen_1_100 : rangeLen 1 100 false = 100 := by decide
theorem rangeLen_5_4 : rangeLen 5 4 false = 0 := by decide

theorem rangeSum_1_100 : rangeSum 1 100 = 5050 := by
  have h := rangeSum_formula 1 100 (by decide)
  omega

/-- **grades.rb をそのまま実行すると、どちらのモードでも仕様どおりの値を1行ずつ出力して正常終了する。**
出力の値は仕様（`gradeSpec`・`rangeSum`・`clampSpec`・`digitsSpec`・`roundUp10`）から計算したもの。 -/
theorem grades_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Grades.program =
      expectedLines [.str (gradeSpec 95), .str (gradeSpec 80), .str (gradeSpec 79), .str (gradeSpec (-1)),
        .str (gradeSpec 101), .bool (decide (0 ≤ (100 : Int) ∧ (100 : Int) ≤ 100)),
        .bool (decide (0 ≤ (101 : Int) ∧ (101 : Int) ≤ 100)), .int (rangeSum 1 100), .int (rangeSum 5 4),
        .int (clampSpec (-7)), .int (clampSpec 42), .int (clampSpec 250), .int (digitsSpec 0), .int (digitsSpec 2027),
        .int (roundUp10 2027), .int (roundUp10 2030), .int (roundUp10 (-15))] := by
  rw [grades_program_eq]
  refine callsProgramE_correct m gDefs _ _ ⟨200, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
  have hf : ∀ x : Int, -100 ≤ x → x ≤ 3000 → Fits m x := fun x h0 h1 => fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  have hrs : rangeSum 1 100 ≤ 9223372036854775807 := by rw [rangeSum_1_100]; decide
  refine .cons (callReturns_ints m _ "grade" [95] _ (by simp [hf]) fun st => grade_call 95 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "grade" [80] _ (by simp [hf]) fun st => grade_call 80 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "grade" [79] _ (by simp [hf]) fun st => grade_call 79 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "grade" [-1] _ (by simp [hf]) fun st => grade_call (-1) (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "grade" [101] _ (by simp [hf]) fun st => grade_call 101 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "valid?" [100] _ (by simp [hf]) fun st => valid_call 100 (k + 2) _ st) ?_
  refine .cons (callReturns_ints m _ "valid?" [101] _ (by simp [hf]) fun st => valid_call 101 (k + 2) _ st) ?_
  refine .cons (callReturns_ints m _ "range_sum" [1, 100] _ (by simp [hf]) fun st =>
    range_sum_call 1 100 k _ st (.inr ⟨by decide, hrs⟩) (show rangeLen 1 100 false < k + 4 by rw [rangeLen_1_100]; omega)) ?_
  refine .cons (callReturns_ints m _ "range_sum" [5, 4] _ (by simp [hf]) fun st =>
    range_sum_call 5 4 k _ st (.inr ⟨by decide, by rw [rangeSum_empty 5 4 (by decide)]; decide⟩) (show rangeLen 5 4 false < k + 4 by rw [rangeLen_5_4]; omega)) ?_
  refine .cons (callReturns_ints m _ "clamp" [-7] _ (by simp [hf]) fun st => clamp_call (-7) (k + 1) _ st) ?_
  refine .cons (callReturns_ints m _ "clamp" [42] _ (by simp [hf]) fun st => clamp_call 42 (k + 1) _ st) ?_
  refine .cons (callReturns_ints m _ "clamp" [250] _ (by simp [hf]) fun st => clamp_call 250 (k + 1) _ st) ?_
  refine .cons (callReturns_ints m _ "digits" [0] _ (by simp [hf]) fun st =>
    digits_call 0 (k + 3) _ (.inr (by decide)) (show digitsSpec 0 < k + 4 by rw [digitsSpec_0]; omega) st) ?_
  refine .cons (callReturns_ints m _ "digits" [2027] _ (by simp [hf]) fun st =>
    digits_call 2027 (k + 3) _ (.inr (by decide)) (show digitsSpec 2027 < k + 4 by rw [digitsSpec_2027]; omega) st) ?_
  refine .cons (callReturns_ints m _ "round_up10" [2027] _ (by simp [hf]) fun st =>
    round_up10_call 2027 (k + 3) _ (.inr ⟨by decide, by decide⟩) (show 9 < k + 4 by omega) st) ?_
  refine .cons (callReturns_ints m _ "round_up10" [2030] _ (by simp [hf]) fun st =>
    round_up10_call 2030 (k + 3) _ (.inr ⟨by decide, by decide⟩) (show 9 < k + 4 by omega) st) ?_
  refine .cons (callReturns_ints m _ "round_up10" [-15] _ (by simp [hf]) fun st =>
    round_up10_call (-15) (k + 3) _ (.inr ⟨by decide, by decide⟩) (show 9 < k + 4 by omega) st) .nil

/-- 具体的な出力（仕様の値を計算したもの）。 -/
theorem grades_rb_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Grades.program =
      { stdout := "A\nB\nC\ninvalid\ninvalid\ntrue\nfalse\n5050\n0\n0\n42\n100\n1\n4\n2030\n2030\n-10\n", error := none } := by
  have h := grades_rb_program m
  rw [rangeSum_1_100, rangeSum_empty 5 4 (by decide), digitsSpec_2027, digitsSpec_0] at h
  have he : expectedLines [.str (gradeSpec 95), .str (gradeSpec 80), .str (gradeSpec 79), .str (gradeSpec (-1)),
        .str (gradeSpec 101), .bool (decide (0 ≤ (100 : Int) ∧ (100 : Int) ≤ 100)),
        .bool (decide (0 ≤ (101 : Int) ∧ (101 : Int) ≤ 100)), .int 5050, .int 0,
        .int (clampSpec (-7)), .int (clampSpec 42), .int (clampSpec 250), .int 1, .int 4,
        .int (roundUp10 2027), .int (roundUp10 2030), .int (roundUp10 (-15))] =
      { stdout := "A\nB\nC\ninvalid\ninvalid\ntrue\nfalse\n5050\n0\n0\n42\n100\n1\n4\n2030\n2030\n-10\n", error := none } := by
    simp only [expectedLines]
    congr 1
  rw [← he]
  exact h

end SpinelSem.Specs.Grades
