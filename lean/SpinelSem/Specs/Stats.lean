import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Stats
import SpinelSem.FloatLemmas

/-!
# tests/programs/stats.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Stats.Code.<メソッド名>`）と、
それが評価器と一致すること（`Stats.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Stats.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Stats

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/stats.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Stats.program =
      { stdout := "2.5\n18.333333333333332\n4.0\n38.88888888888889\nNaN\n", error := none } := by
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

end SpinelSem.Specs.Stats
