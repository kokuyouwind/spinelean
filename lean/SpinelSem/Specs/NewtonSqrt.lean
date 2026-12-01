import SpinelSem.SpecSupport
import SpinelSem.FromRuby.NewtonSqrt
import SpinelSem.FloatLemmas

/-!
# tests/programs/newton_sqrt.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`NewtonSqrt.Code.<メソッド名>`）と、
それが評価器と一致すること（`NewtonSqrt.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/NewtonSqrt.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.NewtonSqrt

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/newton_sqrt.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel NewtonSqrt.program =
      { stdout := "3.0\n1.414213562373095\n1.9999999999999996\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階6: Float を使う Ruby のプログラムの定理

`tests/programs/newton_sqrt.rb`（ニュートン法の平方根）と `tests/programs/stats.rb`（整数の配列の平均と分散）を
Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-11-30-float.md）。

仕様は `Float.Model`（IEEE 754 binary64、round-to-nearest-even）の演算の列で書く。つまり定理は
「この Ruby のコードは、CRuby でも Spinel でも、この IEEE の演算の列とちょうど同じ値を返す」という形で、
誤差の解析（実数の平方根にどれだけ近いか）はしない。具体的な値についての性質は `decide +kernel` で示す
（カーネルが `Float.Model` の定義を計算する。コンパイラを信頼する決定手続きは使わない）。

- `newton_call`: `sqrt_newton(a, n)` は、どの Float `a` でも `newtonIter a n`（`x ← (x + a / x) / 2.0` を n 回）を返す
- `newton_9` / `newton_2_fixed` / `newton_2_not_sqrt`: 9.0 では正しく丸めた平方根 3.0 に着き、2.0 では
  正しく丸めた平方根より1つ小さい倍精度の値で止まる（くり返しても変わらない）
- `average_call` / `variance_call`: 平均は「整数の和を Float にして要素数で割った値」、分散は「各要素と平均の差の2乗を
  順に足して要素数で割った値」
- `program_output` / `program_output`: ファイル全体の出力（両モード）
-/

/-! ## ニュートン法の平方根（newton_sqrt.rb） -/

/-- Ruby のリテラル `2.0`。 -/
def two : Float.Model := floatLit 20 (-1)

theorem two_eq : two = intToFloat 2 := by decide +kernel

/-- ニュートン法の1歩 `x ← (x + a / x) / 2.0`（IEEE の演算。各演算のたびに丸める）。 -/
def newtonStep (a x : Float.Model) : Float.Model := (x + a / x) / two

/-- `x = a` から始めて `newtonStep` を `n` 回。 -/
def newtonIter (a : Float.Model) : Nat → Float.Model
  | 0 => a
  | n + 1 => newtonStep a (newtonIter a n)

/-- `sqrt_newton(a, n)` の本体は `newtonIter a n` を返し、出力とヒープを変えない。
くり返しの上限（fuel）が `n` より大きく、Spinel モードでは `n` が int64 に収まること（`i = i + 1` のため）。 -/
theorem newton_body (a : Float.Model) (n : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (call : Callee) (st : St) :
    ∃ st', NewtonSqrt.Code.«sqrt_newton» call c { st with env := [("a", .float a), ("n", .int n)] } =
        (.ok (.float (newtonIter a n)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  simp only [NewtonSqrt.Code.«sqrt_newton», RubyM.bind_run, bindO_ok, var_run, lit_run hc0, assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ j : Nat, j ≤ n ∧
      s.env.lookup "i" = .int j ∧ s.env.lookup "x" = .float (newtonIter a j) ∧
      s.env.lookup "a" = .float a ∧ s.env.lookup "n" = .int n
  let Q : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ s.env.lookup "x" = .float (newtonIter a n)
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int j => ((n : Int) - j).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, 0, by omega, by simp [rubym], by simp [rubym, newtonIter], by simp [rubym], by simp [rubym]⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨hout, j, hjn, hi, hx, ha, hn⟩
    refine ⟨.bool (decide ((j : Int) < n)), s, by simp [rubym, hi, hn], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hfit : Fits c.mode ((j : Int) + 1) :=
        fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      refine ⟨.int ((j : Int) + 1),
        { s with env := (s.env.set "x" (.float (newtonIter a (j + 1)))).set "i" (.int ((j : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp [rubym, hx, ha, hi, evalBinOp_add hfit, newtonIter, newtonStep, two]
      · refine ⟨hout, j + 1, by omega, by simp [rubym], by simp [rubym], by simp [rubym, ha], by simp [rubym, hn]⟩
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have : j = n := by omega
      subst this
      exact ⟨hout, hx⟩
  obtain ⟨s', rfl, hout, hx⟩ := hres
  exact ⟨s', by simp [var_run, hx], hout⟩

/-- **`sqrt_newton(a, n)` の仕様**: どの Float `a`（NaN・無限大・負を含む）とくり返しの回数 `n` でも、呼び出しは
`newtonIter a n` を返し、状態を変えない（CRuby モードでも Spinel モードでも同じ値）。 -/
theorem newton_call (a : Float.Model) (n k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 9223372036854775807)
    (hfuel : n < c.fuel) (st : St) :
    table [NewtonSqrt.«sqrt_newton»] (k + 1) "sqrt_newton" [.float a, .int n] c st = (.ok (.float (newtonIter a n)), st) := by
  obtain ⟨st', h, hout⟩ := newton_body a n c hm hfuel (table [NewtonSqrt.«sqrt_newton»] k) st
  refine table_call_pure st' (m := NewtonSqrt.«sqrt_newton») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [NewtonSqrt.Code.«sqrt_newton_eq»]
  exact h

/-- 9.0 から6回くり返すと、正しく丸めた平方根（IEEE の `sqrt`）にちょうど着く。 -/
theorem newton_9 : newtonIter (floatLit 90 (-1)) 6 = Float.Model.sqrt (floatLit 90 (-1)) := by decide +kernel

/-- 2.0 では5回目から値が変わらない（`newtonStep` の不動点）。 -/
theorem newton_2_fixed : newtonStep (floatLit 20 (-1)) (newtonIter (floatLit 20 (-1)) 5) = newtonIter (floatLit 20 (-1)) 5 := by
  decide +kernel

/-- ただし、その値は正しく丸めた平方根より小さい（ちょうど1つ下の倍精度の値。出力は `1.414213562373095` と
`1.4142135623730951`）。各演算で丸めるので、ニュートン法の不動点が正しく丸めた平方根になるとは限らない。 -/
theorem newton_2_not_sqrt :
    Float.Model.lt (newtonIter (floatLit 20 (-1)) 5) (Float.Model.sqrt (floatLit 20 (-1))) = true ∧
    Float.Model.ofBits ((newtonIter (floatLit 20 (-1)) 5).toBits + 1) = Float.Model.sqrt (floatLit 20 (-1)) ∧
    floatToS (newtonIter (floatLit 20 (-1)) 5) = "1.414213562373095" ∧
    floatToS (Float.Model.sqrt (floatLit 20 (-1))) = "1.4142135623730951" := by
  decide +kernel

end SpinelSem.Specs.NewtonSqrt
