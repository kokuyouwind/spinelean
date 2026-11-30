import SpinelSem.FloatLemmas
import SpinelSem.FromRuby.NewtonSqrt
import SpinelSem.FromRuby.Stats

/-!
# BalasRuby 段階6: Float を使う Ruby のプログラムの定理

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
- `newton_sqrt_rb_program` / `stats_rb_program`: ファイル全体の出力（両モード）
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem.FloatEx

open SpinelSem.FromRuby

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

/-! ## 平均と分散（stats.rb） -/

/-- 平均の仕様: 整数の和を Float にして、要素数（を Float にしたもの）で割る（空なら `0.0 / 0.0` で NaN）。 -/
def avgSpec (xs : List Int) : Float.Model := intToFloat xs.sum / intToFloat xs.length

/-- 分散の途中: `0.0` から始めて、各要素と平均 `mu` の差の2乗を先頭から順に足す（各演算で丸める）。 -/
def varAcc (mu : Float.Model) (xs : List Int) : Float.Model :=
  xs.foldl (fun acc x => acc + (intToFloat x - mu) * (intToFloat x - mu)) (floatLit 0 (-1))

/-- 分散の仕様: 平均との差の2乗の和を要素数で割る。 -/
def varSpec (xs : List Int) : Float.Model := varAcc (avgSpec xs) xs / intToFloat xs.length

theorem sum_take_succ (xs : List Int) {i : Nat} (hi : i < xs.length) : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append, List.sum_singleton]

theorem varAcc_take_succ (mu : Float.Model) (xs : List Int) {i : Nat} (hi : i < xs.length) :
    varAcc mu (xs.take (i + 1)) = varAcc mu (xs.take i) + (intToFloat xs[i] - mu) * (intToFloat xs[i] - mu) := by
  simp only [varAcc]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- **`average(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、呼び出しは `avgSpec xs` を返し、状態を変えない。
途中の和が Integer の範囲に収まり（Spinel モード）、繰り返しの上限が長さより大きいこと。
`ms` はメソッド表（stats.rb では `variance` も入っている）。 -/
theorem average_call (ms : Methods) (hms : ms.find? "average" = some Stats.«average») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : ∀ i, Fits c.mode (xs.take i).sum) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "average" [.ref "Array" b] c st = (.ok (.float (avgSpec xs)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i =>
    { env := [("sum", .int (xs.take i).sum), ("xs", .ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do assign "sum" (← binop .add (← var "sum") (← var "x")))) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["x"] ["x"] (do assign "sum" (← binop .add (← var "sum") (← var "x")))).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      have hadd : Fits c.mode ((xs.take i).sum + xs[i]) := by have := hm (i + 1); rwa [sum_take_succ xs hi] at this
      refine ⟨.int ((xs.take i).sum + xs[i]), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, sum_take_succ xs hi]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := Stats.«average») (S xs.length) hms rfl ?_ rfl
  rw [Stats.Code.«average_eq»]
  have hs0 : ({ env := Env.set (["xs"].zip [Value.ref "Array" b]) "sum" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by simp [S, Env.set]
  have hp : Stats.«average».params = ["xs"] := rfl
  simp only [Stats.Code.«average», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hv : var "xs" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [rubym, S, dispatch_array, arraySendO, ha, avgSpec]

/-- **`variance(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、呼び出しは `varSpec xs` を返し、状態を変えない
（中で `average(xs)` を呼ぶ）。条件は `average_call` と同じ。 -/
theorem variance_call (ms : Methods) (hma : ms.find? "average" = some Stats.«average»)
    (hmv : ms.find? "variance" = some Stats.«variance») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : ∀ i, Fits c.mode (xs.take i).sum) (hfuel : xs.length < c.fuel) :
    table ms (k + 2) "variance" [.ref "Array" b] c st = (.ok (.float (varSpec xs)), st) := by
  let mu := avgSpec xs
  let S : Nat → St := fun i =>
    { env := [("acc", .float (varAcc mu (xs.take i))), ("m", .float mu), ("xs", .ref "Array" b)],
      out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table ms (k + 1)) (.ref "Array" b) "each" []
      (blockM ["x"] ["x", "d"] (do
        let _ ← assign "d" (← binop .sub (← var "x") (← var "m"))
        assign "acc" (← binop .add (← var "acc") (← binop .mul (← var "d") (← var "d"))))) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["x"] ["x", "d"] (do
        let _ ← assign "d" (← binop .sub (← var "x") (← var "m"))
        assign "acc" (← binop .add (← var "acc") (← binop .mul (← var "d") (← var "d"))))).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      refine ⟨.float (varAcc mu (xs.take (i + 1))), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        varAcc_take_succ mu xs hi]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := Stats.«variance») (S xs.length) hmv rfl ?_ rfl
  rw [Stats.Code.«variance_eq»]
  have hA := average_call ms hma b k xs c
    { env := [("xs", .ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } ha hm hfuel
  have hp : Stats.«variance».params = ["xs"] := rfl
  simp only [Stats.Code.«variance», hp, RubyM.bind_run, bindO_ok, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, hA, assign_run, floatLitM_run]
  have hs0 : ({ env := Env.set (Env.set [("xs", Value.ref "Array" b)] "m" (.float (avgSpec xs))) "acc" (.float (floatLit 0 (-1))), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, mu, varAcc]
  have hx : ((Env.set [("xs", Value.ref "Array" b)] "m" (.float (avgSpec xs))).set "acc"
      (.float (floatLit 0 (-1)))).lookup "xs" = .ref "Array" b := by simp [Env.set, Env.lookup_cons]
  rw [hs0, hx, hE, bindO_ok]
  simp [rubym, S, dispatch_array, arraySendO, ha, varSpec, mu]

/-! ## ファイル全体の出力 -/

/-- **newton_sqrt.rb 全体の出力**（両モード）。 -/
theorem newton_sqrt_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel NewtonSqrt.program =
      { stdout := "3.0\n1.414213562373095\n1.9999999999999996\ntrue\n", error := none } := by
  cases m
  · exact runProgram_of_fuel (F := 50) (RunResult.ext' (by decide +kernel) (by decide +kernel)) (by simp)
  · exact runProgram_of_fuel (F := 50) (RunResult.ext' (by decide +kernel) (by decide +kernel)) (by simp)

/-- **stats.rb 全体の出力**（両モード）。空の配列の平均は `0.0 / 0` で NaN。 -/
theorem stats_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Stats.program =
      { stdout := "2.5\n18.333333333333332\n4.0\n38.88888888888889\nNaN\n", error := none } := by
  cases m
  · exact runProgram_of_fuel (F := 50) (RunResult.ext' (by decide +kernel) (by decide +kernel)) (by simp)
  · exact runProgram_of_fuel (F := 50) (RunResult.ext' (by decide +kernel) (by decide +kernel)) (by simp)

end SpinelSem.FloatEx
