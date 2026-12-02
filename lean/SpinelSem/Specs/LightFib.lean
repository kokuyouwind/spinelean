import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LightFib
import SpinelSem.SymConstLemmas

/-!
# tests/programs/light_fib.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LightFib.Code.<メソッド名>`）と、
それが評価器と一致すること（`LightFib.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LightFib.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LightFib

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/light_fib.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LightFib.program =
      { stdout := ":yellow\n:red\n55\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階38: Symbol・定数・多重代入の目標プログラム

docs/decisions/2026-12-02-symbol-const-masgn.md。

- `next_light_call`: `next_light(s)` は Symbol `s` の名前について `nextLight`（green → yellow → red → green、ほかは green）を返す
- `cycle_call`: `cycle(s, n)` は `nextLight` を n 回くり返した（`lightN`） Symbol を返す。`cycle_three`: 3色はどれも3回で元に戻る
- `fib_pair_call`: 多重代入 `a, b = b, a + b` で書いた `fib_pair(n)` は n 番目のフィボナッチ数を返す
-/

/-- 信号の次の色（Symbol の名前）。 -/
def nextLight : String → String
  | "green" => "yellow"
  | "yellow" => "red"
  | _ => "green"

/-- **`next_light(s)` の仕様**: Symbol `:s` について、呼び出しは `:nextLight s` を返し、状態を変えない。 -/
theorem next_light_call (ms : Methods) (hms : ms.find? "next_light" = some LightFib.«next_light») (k : Nat) (s : String)
    (c : Ctx) (st : St) :
    table ms (k + 1) "next_light" [.sym s] c st = (.ok (.sym (nextLight s)), st) := by
  refine table_call_pure { st with env := [("s", .sym s)] } (m := LightFib.«next_light») hms rfl ?_ rfl
  rw [LightFib.Code.«next_light_eq»]
  have hp : LightFib.«next_light».params = ["s"] := rfl
  simp only [LightFib.Code.«next_light», hp, rubym, List.zip, List.zipWith, List.lookup]
  by_cases hg : s = "green"
  · subst hg; rfl
  · by_cases hy : s = "yellow"
    · subst hy; rfl
    · have hn : nextLight s = "green" := by
        unfold nextLight; split <;> simp_all
      simp [Ne.symm hg, Ne.symm hy, hn, rubym]


/-- `nextLight` を n 回くり返す。 -/
def lightN : Nat → String → String
  | 0, s => s
  | n + 1, s => nextLight (lightN n s)

/-- int64 に収まる値（Spinel モード）より小さい非負の整数も収まる。 -/
theorem fits_of_le_nonneg {m : IntMode} {a b : Int} (h : Fits m b) (h0 : 0 ≤ a) (hab : a ≤ b) : Fits m a := by
  rcases h with h | ⟨_, h2⟩
  · exact .inl h
  · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩

/-- **`cycle(s, n)` の仕様**: 呼び出しは `next_light` を n 回くり返した `:(lightN n s)` を返し、状態を変えない
（n はモードの範囲に収まり、while の上限 `c.fuel` より小さい）。 -/
theorem cycle_call (ms : Methods) (hmc : ms.find? "cycle" = some LightFib.«cycle»)
    (hmn : ms.find? "next_light" = some LightFib.«next_light») (k n : Nat) (s : String) (c : Ctx) (st : St)
    (hn : Fits c.mode n) (hfuel : n < c.fuel) :
    table ms (k + 2) "cycle" [.sym s, .int n] c st = (.ok (.sym (lightN n s)), st) := by
  let S : Nat → St := fun i => { st with env := [("i", .int i), ("s", .sym (lightN i s)), ("n", .int n)] }
  refine table_call_pure (m := LightFib.«cycle») (S n) hmc rfl ?_ rfl
  rw [LightFib.Code.«cycle_eq»]
  have hp : LightFib.«cycle».params = ["s", "n"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by omega) (by omega)
  simp only [LightFib.Code.«cycle», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run]
  have hs0 : ({ st with env := Env.set (["s", "n"].zip [Value.sym s, .int n]) "i" (.int 0) } : St) = S 0 := by
    simp [S, Env.set, lightN]
  rw [hs0]
  generalize hW : whileM _ _ c (S 0) = W
  let μ : St → Nat := fun s' => match s'.env.lookup "i" with
    | .int i => ((n : Int) - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW (fun s' => ∃ i, i ≤ n ∧ s' = S i) (fun s' => s' = S n) μ ?step ⟨0, by omega, rfl⟩
    (by simp [μ, S, Env.lookup_cons]; omega)
  case step =>
    clear hW
    rintro s' ⟨i, hi, rfl⟩
    refine ⟨.bool (decide ((i : Int) < n)), S i, ?_, ?_, ?_⟩
    · simp [S, rubym]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hi1 : Fits c.mode ((i : Int) + 1) := fits_of_le_nonneg hn (by omega) (by omega)
      refine ⟨.int ((i : Int) + 1), S (i + 1), ?_, ⟨i + 1, by omega, rfl⟩, ?_⟩
      · have hv : var "s" c (S i) = (.ok (.sym (lightN i s)), S i) := by simp [S, rubym]
        simp only [RubyM.bind_run, hv, bindO_ok, next_light_call ms hmn k _ c (S i), assign_run]
        simp [S, rubym, Env.set, evalBinOp_add hi1, lightN]
      · simp [μ, S, Env.lookup_cons]; omega
    · intro hf
      simp only [truthy_bool, decide_eq_false_iff_not] at hf
      have : i = n := by omega
      subst this; rfl
  obtain ⟨s', rfl, rfl⟩ := hres
  simp [S, rubym]

/-- 3色はどれも、3回で元の色に戻る。 -/
theorem cycle_three (ms : Methods) (hmc : ms.find? "cycle" = some LightFib.«cycle»)
    (hmn : ms.find? "next_light" = some LightFib.«next_light») (k : Nat) (s : String)
    (hs : s = "green" ∨ s = "yellow" ∨ s = "red") (c : Ctx) (st : St) (hfuel : 3 < c.fuel) :
    table ms (k + 2) "cycle" [.sym s, .int 3] c st = (.ok (.sym s), st) := by
  have h := cycle_call ms hmc hmn k 3 s c st (fits_of_nonneg (by omega) (by omega)) hfuel
  exact h.trans (by rcases hs with rfl | rfl | rfl <;> rfl)


/-- フィボナッチ数（`fibN 0 = 0`、`fibN 1 = 1`）。 -/
def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibN n + fibN (n + 1)

/-- **`fib_pair(n)` の仕様**: 多重代入 `a, b = b, a + b` をくり返す `fib_pair(n)` の呼び出しは `fibN n` を返し、状態を変えない
（n とフィボナッチ数 `fibN 0 … fibN (n + 1)` がモードの範囲に収まり、n が while の上限 `c.fuel` より小さい）。 -/
theorem fib_pair_call (ms : Methods) (hms : ms.find? "fib_pair" = some LightFib.«fib_pair») (k n : Nat) (c : Ctx) (st : St)
    (hn : Fits c.mode n) (hf : ∀ j, j ≤ n + 1 → Fits c.mode (fibN j)) (hfuel : n < c.fuel) :
    table ms (k + 1) "fib_pair" [.int n] c st = (.ok (.int (fibN n)), st) := by
  let S : Nat → St := fun i =>
    { st with env := [("i", .int i), ("b", .int (fibN (i + 1))), ("a", .int (fibN i)), ("n", .int n)] }
  refine table_call_pure (m := LightFib.«fib_pair») (S n) hms rfl ?_ rfl
  rw [LightFib.Code.«fib_pair_eq»]
  have hp : LightFib.«fib_pair».params = ["n"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by omega) (by omega)
  simp only [LightFib.Code.«fib_pair», hp, RubyM.bind_run, bindO_ok, lit_run h0, lit_run h1, masgnM_var2, assign_run]
  have hs0 : ({ st with env := Env.set (Env.set (Env.set (["n"].zip [Value.int n]) "a" (.int 0)) "b" (.int 1)) "i" (.int 0) } : St)
      = S 0 := by
    simp [S, Env.set, fibN]
  rw [hs0]
  generalize hW : whileM _ _ c (S 0) = W
  let μ : St → Nat := fun s' => match s'.env.lookup "i" with
    | .int i => ((n : Int) - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW (fun s' => ∃ i, i ≤ n ∧ s' = S i) (fun s' => s' = S n) μ ?step ⟨0, by omega, rfl⟩
    (by simp [μ, S, Env.lookup_cons]; omega)
  case step =>
    clear hW
    rintro s' ⟨i, hi, rfl⟩
    refine ⟨.bool (decide ((i : Int) < n)), S i, ?_, ?_, ?_⟩
    · simp [S, rubym]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hi1 : Fits c.mode ((i : Int) + 1) := fits_of_le_nonneg hn (by omega) (by omega)
      have hsum : Fits c.mode ((fibN i : Int) + (fibN (i + 1) : Int)) := by
        have := hf (i + 2) (by omega)
        simp only [fibN, Int.natCast_add] at this
        exact this
      refine ⟨.int ((i : Int) + 1), S (i + 1), ?_, ⟨i + 1, by omega, rfl⟩, ?_⟩
      · simp [S, rubym, Env.set, evalBinOp_add hsum, evalBinOp_add hi1, fibN]
      · simp [μ, S, Env.lookup_cons]; omega
    · intro hf'
      simp only [truthy_bool, decide_eq_false_iff_not] at hf'
      have : i = n := by omega
      subst this; rfl
  obtain ⟨s', rfl, rfl⟩ := hres
  simp [S, rubym]

/-- CRuby モードでは、どの n でも `fib_pair(n)` は `fibN n`（n が while の上限より小さいとき）。 -/
theorem fib_pair_cruby (ms : Methods) (hms : ms.find? "fib_pair" = some LightFib.«fib_pair») (k n : Nat) (c : Ctx) (st : St)
    (hc : c.mode = .cruby) (hfuel : n < c.fuel) :
    table ms (k + 1) "fib_pair" [.int n] c st = (.ok (.int (fibN n)), st) :=
  fib_pair_call ms hms k n c st (.inl hc) (fun _ _ => .inl hc) hfuel

end SpinelSem.Specs.LightFib
