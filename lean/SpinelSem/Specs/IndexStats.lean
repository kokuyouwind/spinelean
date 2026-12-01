import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IndexStats
import SpinelSem.IndexLemmas

/-!
# tests/programs/index_stats.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IndexStats.Code.<メソッド名>`）と、
それが評価器と一致すること（`IndexStats.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IndexStats.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IndexStats

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/index_stats.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IndexStats.program =
      { stdout := "14\n131\n4\ntrue\n{3 => 0, 1 => 3, 4 => 2, 5 => 4, 9 => 5, 2 => 6, 6 => 7}\n{\"one\" => 1, \"two\" => 0.6, \"none\" => nil}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階20: each_with_index・Hash の puts・Float の sum を使う Ruby のプログラムの定理

`tests/programs/index_stats.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-each-with-index.md）。

- `even_pos_sum_call`: `even_pos_sum(xs)` は添字が偶数の位置の要素の和を返し、状態を変えない
- `weighted_sum_call`: `weighted_sum(xs)` は要素と添字の積の和を返し、状態を変えない
- `index_at_least_call`: `index_at_least(xs, t)` は t 以上の最初の要素の添字（`List.findIdx?`）を返す。なければ nil
- `program_output`: ファイル全体の出力（両モード。`last_index` の Hash の `puts` と、Float の `sum` を値に持つ Hash の `puts` を含む）
-/

/-! ## 添字つきの和を返すメソッドの共通の形 -/

/-- 添字が偶数の位置だけ残す。 -/
def evenPos (i : Nat) (x : Int) : Int := if i % 2 = 0 then x else 0

/-- 要素と添字の積。 -/
def weight (i : Nat) (x : Int) : Int := x * i

/-! ## even_pos_sum(xs) -/

/-- **`even_pos_sum(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、添字が偶数の位置の要素の和を返し、状態を変えない。
Spinel モードでは途中の和が int64 に収まること。繰り返しの上限が配列の長さより大きいこと。 -/
theorem even_pos_sum_call (ms : Methods) (hms : ms.find? "even_pos_sum" = some IndexStats.«even_pos_sum») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : ∀ i, Fits c.mode (idxSum evenPos (xs.take i))) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "even_pos_sum" [.ref "Array" b] c st = (.ok (.int (idxSum evenPos xs)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i => { st with env := [("s", .int (idxSum evenPos (xs.take i))), ("xs", .ref "Array" b)] }
  let body : RubyM Value := do
    if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then
      assign "s" (← binop .add (← var "s") (← var "x"))
    else
      pure .nil
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["x", "i"] ["x", "i"] body).run ws c s
  have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
      blk [(ints xs)[i], .int i] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [ints_length] at hi
    by_cases h2 : i % 2 = 0
    · have hadd : Fits c.mode (idxSum evenPos (xs.take i) + xs[i]) := by
        have := hm (i + 1); rw [idxSum_take_succ evenPos xs hi] at this; simpa [evenPos, h2] using this
      refine ⟨.int (idxSum evenPos (xs.take i) + xs[i]), S (i + 1), ?_, rfl⟩
      have hmod : ((i % 2 : Nat) : Int) = 0 := by omega
      simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, ints,
        List.lookup, evalBinOp_mod_nat i 2 (by decide) (by decide), hmod, lit_run hc0, lit_run hc2, evalBinOp_add hadd,
        idxSum_take_succ evenPos xs hi, evenPos, h2]
    · refine ⟨.nil, S (i + 1), ?_, rfl⟩
      have hmod : ((i % 2 : Nat) : Int) = 1 := by omega
      simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, ints,
        List.lookup, evalBinOp_mod_nat i 2 (by decide) (by decide), hmod, lit_run hc0, lit_run hc2,
        idxSum_take_succ evenPos xs hi, evenPos, h2]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] body) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    obtain ⟨s', h, hs'⟩ := each_with_index_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0)
      (fun i s => s = S i) (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := IndexStats.«even_pos_sum») (S xs.length) hms rfl ?_ rfl rfl
  rw [IndexStats.Code.«even_pos_sum_eq»]
  have hp : IndexStats.«even_pos_sum».params = ["xs"] := rfl
  simp only [IndexStats.Code.«even_pos_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ st with env := Env.set (["xs"].zip [Value.ref "Array" b]) "s" (.int 0) } : St) = S 0 := by
    simp [S, Env.set, idxSum, idxSumFrom]
  have hv : var "xs" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, List.take_length]

/-! ## weighted_sum(xs) -/

/-- **`weighted_sum(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、要素と添字の積の和 `Σ xs[i] * i` を返し、状態を変えない。
Spinel モードでは、各回の積と途中の和が int64 に収まること。 -/
theorem weighted_sum_call (ms : Methods) (hms : ms.find? "weighted_sum" = some IndexStats.«weighted_sum») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : ∀ i, Fits c.mode (idxSum weight (xs.take i))) (hmul : ∀ i (hi : i < xs.length), Fits c.mode (xs[i] * i))
    (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "weighted_sum" [.ref "Array" b] c st = (.ok (.int (idxSum weight xs)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i => { st with env := [("t", .int (idxSum weight (xs.take i))), ("xs", .ref "Array" b)] }
  let body : RubyM Value := do assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["x", "i"] ["x", "i"] body).run ws c s
  have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
      blk [(ints xs)[i], .int i] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [ints_length] at hi
    have hadd : Fits c.mode (idxSum weight (xs.take i) + xs[i] * i) := by
      have := hm (i + 1); rwa [idxSum_take_succ weight xs hi, weight] at this
    refine ⟨.int (idxSum weight (xs.take i) + xs[i] * i), S (i + 1), ?_, rfl⟩
    simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, ints,
      List.lookup, evalBinOp_mul (hmul i hi), evalBinOp_add hadd, idxSum_take_succ weight xs hi, weight]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] body) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    obtain ⟨s', h, hs'⟩ := each_with_index_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0)
      (fun i s => s = S i) (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := IndexStats.«weighted_sum») (S xs.length) hms rfl ?_ rfl rfl
  rw [IndexStats.Code.«weighted_sum_eq»]
  have hp : IndexStats.«weighted_sum».params = ["xs"] := rfl
  simp only [IndexStats.Code.«weighted_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ st with env := Env.set (["xs"].zip [Value.ref "Array" b]) "t" (.int 0) } : St) = S 0 := by
    simp [S, Env.set, idxSum, idxSumFrom]
  have hv : var "xs" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, List.take_length]

/-! ## index_at_least(xs, t) -/

/-- 仕様の値: t 以上の最初の要素の添字（なければ nil）。 -/
def indexAtLeastSpec (xs : List Int) (t : Int) : Value :=
  match xs.findIdx? (fun x => decide (x ≥ t)) with
  | some j => .int j
  | none => .nil

/-- **`index_at_least(xs, t)` の仕様**: 番地 `b` の整数の配列 `xs` について、t 以上の最初の要素の添字を返し（なければ nil）、
状態を変えない。ブロックの中の `return` でメソッドから戻る。 -/
theorem index_at_least_call (ms : Methods) (hms : ms.find? "index_at_least" = some IndexStats.«index_at_least»)
    (b k : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "index_at_least" [.ref "Array" b, .int t] c st = (.ok (indexAtLeastSpec xs t), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let body : RubyM Value := do
    if (← binop .ge (← var "x") (← var "t")).truthy then returnM (← var "i") else pure .nil
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["x", "i"] ["x", "i"] body).run ws c s
  have hgo : ∀ (i : Nat) (x : Int), ¬ (x ≥ t) → blk [.int x, .int i] S = (.ok .nil, S) := by
    intro i x hx
    simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
      List.lookup, hx]
  have hret : ∀ (i : Nat) (x : Int), x ≥ t → ∃ s', blk [.int x, .int i] S = (.error (.ret (.int i)), s') ∧
      s'.out = st.out ∧ s'.heap = st.heap := by
    intro i x hx
    refine ⟨{ S with env := bindParams S.env ["x", "i"] [.int x, .int i] }, ?_, rfl, rfl⟩
    simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
      List.lookup, hx]
  have hcode : IndexStats.Code.«index_at_least» (table ms k) c S =
      bindO (blockSendO c.mode blk c.fuel (.ref "Array" b) "each_with_index" [] S) (fun _ s => (.ok .nil, s)) := by
    simp only [IndexStats.Code.«index_at_least», RubyM.bind_run, var_run, S, Env.lookup_cons, ite_true, ite_false,
      bindO_ok, sendBlock_array]
    rfl
  refine table_call_ret_pure (m := IndexStats.«index_at_least») hms rfl ?_
  rw [IndexStats.Code.«index_at_least_eq»]
  have hS : ({ st with env := IndexStats.«index_at_least».params.zip [.ref "Array" b, .int t] } : St) = S := rfl
  rw [hS, hcode]
  cases hf : xs.findIdx? (fun x => decide (x ≥ t)) with
  | none =>
    have hall := List.findIdx?_eq_none_iff.1 hf
    obtain ⟨s', h, hs'⟩ := each_with_index_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S)
      (fun _ s => s = S) (fun _ s hs => by subst hs; exact ha)
      (fun i hi s hs => ⟨.nil, S, by
        simp only [ints_length] at hi
        have := hall xs[i] (List.getElem_mem hi)
        simp only [decide_eq_false_iff_not] at this
        rw [hs]; simpa [ints] using hgo i xs[i] this, rfl⟩) (by simpa using hfuel) rfl
    refine ⟨S, .inl ?_, rfl, rfl⟩
    rw [h, hs']
    simp [indexAtLeastSpec, hf]
  | some j =>
    obtain ⟨hj, hpj, hlt⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
    simp only [decide_eq_true_eq] at hpj
    obtain ⟨s2, hs2, ho2, hh2⟩ := hret j xs[j] hpj
    obtain ⟨e, s', h, he, hs'⟩ := each_with_index_arr_stop (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S)
      (fun _ s => s = S) (fun _ s hs => by subst hs; exact ha) (j := j) (by simpa using hj)
      (fun i hi s hs => ⟨.nil, S, by
        have := hlt i hi
        simp only [decide_eq_true_eq] at this
        rw [hs]; simpa [ints] using hgo i _ this, rfl⟩)
      (fun e s => e = .ret (.int j) ∧ s = s2)
      (fun s hs => ⟨_, _, by rw [hs]; simpa [ints] using hs2, ret_ne_brk _, rfl, rfl⟩)
      (by simpa using hfuel) rfl
    refine ⟨s2, .inr ?_, ho2, hh2⟩
    rw [h, he, hs']
    simp [indexAtLeastSpec, hf]

end SpinelSem.Specs.IndexStats
