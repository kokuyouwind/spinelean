import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BlockDefaultTotal

/-!
# tests/programs/block_default_total.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BlockDefaultTotal.Code.<メソッド名>`）と、
それが評価器と一致すること（`BlockDefaultTotal.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BlockDefaultTotal.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BlockDefaultTotal

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/block_default_total.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BlockDefaultTotal.program =
      { stdout := "340\n120\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 既定値を持つブロックの引数

`items.each { |price, count = 1| … }` は、読む前の書き換え（`harness/source_rewrite_procs.rb`、docs/decisions/2026-12-24-proc-parameters.md）で、
渡された要素を1つの引数で受け、長さで場合分けして `price` と `count` に入れる形になる。`items` の要素が `[値段]` か `[値段, 個数]` なら、
`total(items)` が「個数がなければ1個と数えた合計」を返し、状態を変えないことを示す。要素の数も値も任意。
-/

/-- 要素1つ（値段と、書いてあれば個数）を表す配列の中身。 -/
def entryValues : Int × Option Int → List Value
  | (p, none) => [.int p]
  | (p, some n) => [.int p, .int n]

/-- 要素1つの金額。個数がなければ1個。 -/
def amount (e : Int × Option Int) : Int := e.1 * e.2.getD 1

/-- 合計の仕様。 -/
def totalSpec (es : List (Int × Option Int)) : Int := (es.map amount).sum

theorem totalSpec_take_succ (es : List (Int × Option Int)) {i : Nat} (hi : i < es.length) :
    totalSpec (es.take (i + 1)) = totalSpec (es.take i) + amount es[i] := by
  simp only [totalSpec]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **`total(items)` は、個数のない要素を1個と数えた合計を返す**（状態は変えない）。`items` は番地 `b` の配列で、i 番目の要素は
番地 `as[i]` の配列 `[値段]` か `[値段, 個数]`。かけ算と途中の合計が Integer の範囲に収まり（Spinel モード）、
繰り返しの上限が要素の数より大きいこと。 -/
theorem total_run (es : List (Int × Option Int)) (as : List Nat) (b k : Nat) (c : Ctx) (st : St) (hlen : as.length = es.length)
    (hb : arrGet st.heap b = some (as.map (.ref "Array")))
    (hes : ∀ i (hi : i < es.length), arrGet st.heap (as[i]'(hlen ▸ hi)) = some (entryValues es[i]))
    (hmul : ∀ e ∈ es, Fits c.mode (amount e)) (hsum : ∀ i, Fits c.mode (totalSpec (es.take i))) (hfuel : es.length < c.fuel) :
    table [BlockDefaultTotal.«total»] (k + 1) "total" [.ref "Array" b] c st = (.ok (.int (totalSpec es)), st) := by
  let call := table [BlockDefaultTotal.«total»] k
  let S : Nat → St := fun i => { st with env := [("sum", .int (totalSpec (es.take i))), ("items", .ref "Array" b)] }
  let body : Block := blockM ["__sr_1"] ["__sr_1", "__sr_2", "price", "count"] (do
    let _ ← assign "__sr_2" (← (if (← isAM "Array" (← var "__sr_1")).truthy then (do var "__sr_1") else (do arrLit [← var "__sr_1"])))
    let _ ← assign "price" (← dispatch call (← var "__sr_2") "[]" [← lit 0])
    let _ ← assign "count" (← (if (← binop .gt (← dispatch call (← var "__sr_2") "size" []) (← lit 1)).truthy then (do dispatch call (← var "__sr_2") "[]" [← lit 1]) else (do lit 1)))
    assign "sum" (← binop .add (← var "sum") (← binop .mul (← var "price") (← var "count"))))
  have hstep : ∀ i (hi : i < (as.map (Value.ref "Array")).length) (s : St), s = S i → ∃ v s',
      body.run [(as.map (Value.ref "Array"))[i]] c s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    have hi' : i < es.length := by simpa [hlen] using hi
    have ha := hes i hi'
    have hm := hmul es[i] (List.getElem_mem hi')
    have hadd : Fits c.mode (totalSpec (es.take i) + amount es[i]) := by rw [← totalSpec_take_succ es hi']; exact hsum (i + 1)
    refine ⟨.int (totalSpec (es.take (i + 1))), S (i + 1), ?_, rfl⟩
    rw [totalSpec_take_succ es hi']
    simp only [List.getElem_map]
    generalize as[i]'(by simpa using hi) = a at ha ⊢
    have hisa : isAVH st.heap (.ref "Array" a) "Array" = true := rfl
    have hsize : ∀ st' : St, st'.heap = st.heap → dispatch call (.ref "Array" a) "size" [] c st' = (.ok (.int (entryValues es[i]).length), st') :=
      fun st' hs => by rw [dispatch_array]; exact arr_size_run hs ha
    have hget : ∀ (j : Int) (st' : St), st'.heap = st.heap → inInt64 j = true →
        dispatch call (.ref "Array" a) "[]" [.int j] c st' = (.ok (arrIndex (entryValues es[i]) j), st') :=
      fun j st' hs hj => by rw [dispatch_array]; exact arr_index_lit_run hs ha hj
    rcases he : es[i] with ⟨p, _ | n⟩ <;> rw [he] at hm hadd hsize hget
    · have hm' : Fits c.mode (p * 1) := hm
      have hadd' : Fits c.mode (totalSpec (es.take i) + p) := by simpa [amount] using hadd
      simp [body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, Env.lookup_cons, isAM, hisa, strDeref,
        hsize, hget, entryValues, arrIndex, normIndex, evalBinOp_add hadd', evalBinOp_mul hm', amount, totalSpec_take_succ es hi', he]
    · have hm' : Fits c.mode (p * n) := hm
      have hadd' : Fits c.mode (totalSpec (es.take i) + p * n) := hadd
      simp [body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, Env.lookup_cons, isAM, hisa, strDeref,
        hsize, hget, entryValues, arrIndex, normIndex, evalBinOp_add hadd', evalBinOp_mul hm', amount, totalSpec_take_succ es hi', he]
  obtain ⟨s', h, hs'⟩ := each_arr_inv (mode := c.mode) (blk := fun ws s => body.run ws c s) (ys := as.map (.ref "Array")) (bound := c.fuel)
    (st := S 0) (fun i s => s = S i) (fun i s hs => by subst hs; exact hb) hstep (by simpa [hlen] using hfuel) rfl
  have hE : sendBlock call (.ref "Array" b) "each" [] body c (S 0) = (.ok (.ref "Array" b), S es.length) := by
    rw [sendBlock_array, ← hlen, ← List.length_map (f := Value.ref "Array"), ← hs']; exact h
  refine table_call_pure (m := BlockDefaultTotal.«total») (S es.length) rfl rfl ?_ rfl
  rw [BlockDefaultTotal.Code.«total_eq»]
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hs0 : ({ env := Env.set (["items"].zip [Value.ref "Array" b]) "sum" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, totalSpec]
  have hp : BlockDefaultTotal.«total».params = ["items"] := rfl
  simp only [BlockDefaultTotal.Code.«total», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hv : var "items" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hs0, hv, bindO_ok]
  erw [hE]
  rw [bindO_ok]
  simp [rubym, S, Env.lookup_cons]

/-- 引数の1つの例: `[[100, 2], [50], [30, 3]]` の合計は 340。 -/
theorem totalSpec_example : totalSpec [(100, some 2), (50, none), (30, some 3)] = 340 := by decide

end SpinelSem.Specs.BlockDefaultTotal
