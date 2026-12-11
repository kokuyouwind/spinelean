import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InjectBreak
import SpinelSem.AseqSizeLemmas
import SpinelSem.BlockCtlLemmas
import SpinelSem.InjectBreakLemmas
import SpinelSem.Specs.FoldStats

/-!
# tests/programs/inject_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InjectBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`InjectBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InjectBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InjectBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inject_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InjectBreak.program =
      { stdout := "6\n6\n0\n7\n4\nnil\n10\n6\n8\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-! ## first_big(xs, u) -/

/-- `first_big` のブロックの値: `u` より大きい要素で `break x`、ほかは途中の値をそのまま。 -/
def bigG (u : Int) (a x : Value) : Except Value Value := match x with
  | .int x => if x > u then .error (.int x) else .ok a
  | _ => .ok .nil

theorem injBrk_big (u : Int) (a : Value) : ∀ l : List Int,
    injBrk (bigG u) (some a) (ints l) =
      match l.find? (fun x => decide (x > u)) with
      | some x => .error (.int x)
      | none => .ok (some a)
  | [] => rfl
  | x :: l => by
    simp only [ints, List.map_cons, injBrk, bigG, List.find?_cons]
    by_cases hx : x > u
    · simp [hx]
    · simp only [hx, ite_false, decide_false]
      exact injBrk_big u a l

/-- **`first_big(xs, u)` の仕様**: `xs` のうち最初の `u` より大きい要素（なければ 0）を返し、状態を変えない。 -/
theorem first_big_call (ms : Methods) (hms : ms.find? "first_big" = some InjectBreak.«first_big») (b k : Nat)
    (xs : List Int) (u : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "first_big" [.ref "Array" b, .int u] c st =
      (.ok (.int ((xs.find? (fun x => decide (x > u))).getD 0)), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("u", .int u)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m, injBrk (bigG u) (some (.int 0)) ((ints xs).take i) = .ok (some m) →
      (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "x")) else (do pure .nil)
        var "a")).run [m, (ints xs)[i]] c S = ((bigG u m (ints xs)[i]).mapError .brk, S) := by
    intro i hi m hm
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti, injBrk_big] at hm
    have hm0 : m = .int 0 := by
      split at hm
      · cases hm
      · cases hm; rfl
    subst hm0
    have hxi : (ints xs)[i] = .int (xs[i]'(by simpa [ints] using hi)) := by simp [ints]
    rw [hxi]
    by_cases hgt : xs[i]'(by simpa [ints] using hi) > u
    · simp [S, bigG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, breakM_run, handleO, excO, Except.mapError]
    · simp [S, bigG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, breakM_run, handleO, excO, Except.mapError]
  have hinj := injectO_brk (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "x")) else (do pure .nil)
        var "a")) ws c s) (next := arrNext b) (ys := ints xs) (g := bigG u) (init := some (.int 0)) (st := S)
    (bound := c.fuel) (arrNext_eq ha') hb (by simpa [ints] using hfuel)
  have hres : injBrkVal (injBrk (bigG u) (some (.int 0)) (ints xs)) = .int ((xs.find? (fun x => decide (x > u))).getD 0) := by
    rw [injBrk_big]
    cases xs.find? (fun x => decide (x > u)) <;> rfl
  refine table_call_pure (m := InjectBreak.«first_big») S hms rfl ?_ rfl rfl
  rw [InjectBreak.Code.«first_big_eq»]
  have hp : InjectBreak.«first_big».params = ["xs", "u"] := rfl
  simp only [InjectBreak.Code.«first_big», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc0]
  rw [show ({ st with env := [("xs", Value.ref "Array" b), ("u", Value.int u)] } : St) = S from rfl, sendBlock_array]
  simp only [blockSendO]
  rw [hinj, hres]


/-! ## sum_until(xs, u) -/

/-- `sum_until` のブロックの値: `u` より大きい要素で `break a`、ほかは途中の値に足す。 -/
def sumG (u : Int) (a x : Value) : Except Value Value := match a, x with
  | .int a, .int x => if x > u then .error (.int a) else .ok (.int (a + x))
  | _, _ => .ok .nil

theorem injBrk_sum (u : Int) : ∀ (a : Int) (l : List Int),
    injBrk (sumG u) (some (.int a)) (ints l) =
      if l.all (fun x => decide (x ≤ u)) then .ok (some (.int (a + l.sum)))
      else .error (.int (a + (l.takeWhile (fun x => decide (x ≤ u))).sum))
  | a, [] => by simp [injBrk, ints]
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrk, sumG, List.all_cons, List.takeWhile_cons, List.sum_cons]
    by_cases hx : x > u
    · have hx' : ¬ x ≤ u := by omega
      simp [hx, hx']
    · have hx' : x ≤ u := by omega
      have ih := injBrk_sum u (a + x) l
      simp only [ints] at ih
      simp only [hx, ite_false, hx', decide_true, Bool.true_and, ite_true, ih, Int.add_assoc, List.sum_cons]

theorem takeWhile_take_of_all {p : Int → Bool} : ∀ (l : List Int) (i : Nat), (∀ x ∈ l.take i, p x = true) →
    (l.takeWhile p).take i = l.take i
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: l, i + 1, h => by
    have hx : p x = true := h x (by simp)
    simp only [List.takeWhile_cons, hx, ite_true, List.take_succ_cons]
    rw [takeWhile_take_of_all l i (fun y hy => h y (by simp [hy]))]

theorem takeWhile_of_all {p : Int → Bool} : ∀ l : List Int, l.all p = true → l.takeWhile p = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, takeWhile_of_all l h.2]

/-- **`sum_until(xs, u)` の仕様**: `xs` の先頭から `u` 以下の要素が続くあいだの和を返し、状態を変えない。
Spinel モードでは、その途中の和が int64 に収まること。 -/
theorem sum_until_call (ms : Methods) (hms : ms.find? "sum_until" = some InjectBreak.«sum_until») (b k : Nat)
    (xs : List Int) (u : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i, Fits c.mode ((xs.takeWhile (fun x => decide (x ≤ u))).take i).sum) :
    table ms (k + 1) "sum_until" [.ref "Array" b, .int u] c st =
      (.ok (.int (xs.takeWhile (fun x => decide (x ≤ u))).sum), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("u", .int u)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m, injBrk (sumG u) (some (.int 0)) ((ints xs).take i) = .ok (some m) →
      (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "x"))).run [m, (ints xs)[i]] c S = ((sumG u m (ints xs)[i]).mapError .brk, S) := by
    intro i hi m hm
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti, injBrk_sum] at hm
    have hil : i < xs.length := by simpa [ints] using hi
    split at hm
    · rename_i hall
      cases hm
      have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
      rw [hxi]
      by_cases hgt : xs[i] > u
      · simp [S, sumG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          breakM_run, handleO, excO, Except.mapError]
      · have hall' : ∀ x ∈ xs.take (i + 1), decide (x ≤ u) = true := by
          rw [List.take_succ_eq_append_getElem hil]
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · simpa using List.all_eq_true.mp hall x hx
          · simp; omega
        have hfi : Fits c.mode ((xs.take i).sum + xs[i]) := by
          have := hfit (i + 1)
          rw [takeWhile_take_of_all xs (i + 1) hall', List.take_succ_eq_append_getElem hil, List.sum_append] at this
          simpa only [List.sum_cons, List.sum_nil, Int.add_zero] using this
        simp [S, sumG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          evalBinOp_add hfi, Except.mapError]
    · cases hm
  have hinj := injectO_brk (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "x"))) ws c s) (next := arrNext b) (ys := ints xs) (g := sumG u)
    (init := some (.int 0)) (st := S) (bound := c.fuel) (arrNext_eq ha') hb (by simpa [ints] using hfuel)
  have hres : injBrkVal (injBrk (sumG u) (some (.int 0)) (ints xs)) = .int (xs.takeWhile (fun x => decide (x ≤ u))).sum := by
    rw [injBrk_sum]
    split
    · rename_i hall
      rw [takeWhile_of_all xs hall]
      simp [injBrkVal]
    · simp [injBrkVal]
  refine table_call_pure (m := InjectBreak.«sum_until») S hms rfl ?_ rfl rfl
  rw [InjectBreak.Code.«sum_until_eq»]
  have hp : InjectBreak.«sum_until».params = ["xs", "u"] := rfl
  simp only [InjectBreak.Code.«sum_until», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc0]
  rw [show ({ st with env := [("xs", Value.ref "Array" b), ("u", Value.int u)] } : St) = S from rfl, sendBlock_array]
  simp only [blockSendO]
  rw [hinj, hres]


/-! ## max_until_neg(xs) -/

/-- `max_until_neg` のブロックの値: 負の要素で `break a`、ほかは大きいほう。 -/
def maxNegG (a x : Value) : Except Value Value := match a, x with
  | .int a, .int x => if x < 0 then .error (.int a) else .ok (.int (if a > x then a else x))
  | _, _ => .ok .nil

theorem injBrk_maxNeg : ∀ (a : Int) (l : List Int),
    injBrk maxNegG (some (.int a)) (ints l) =
      if l.all (fun x => decide (0 ≤ x)) then .ok (some (.int (l.foldl max a)))
      else .error (.int ((l.takeWhile (fun x => decide (0 ≤ x))).foldl max a))
  | a, [] => by simp [injBrk, ints]
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrk, maxNegG, List.all_cons, List.takeWhile_cons, List.foldl_cons]
    by_cases hx : x < 0
    · have hx' : ¬ 0 ≤ x := by omega
      simp [hx, hx']
    · have hx' : 0 ≤ x := by omega
      have h : (if a > x then a else x) = max a x := by
        rw [Int.max_def]; split <;> split <;> omega
      have ih := injBrk_maxNeg (max a x) l
      simp only [ints] at ih
      simp only [hx, ite_false, hx', decide_true, Bool.true_and, ite_true, h, ih, List.foldl_cons]

/-- `max_until_neg` の値: 空なら nil、そうでなければ先頭と、2つ目から負の要素の手前までのうち最大のもの
（先頭は負でも調べない）。 -/
def maxUntilNeg : List Int → Value
  | [] => .nil
  | x :: l => .int ((l.takeWhile (fun y => decide (0 ≤ y))).foldl max x)

/-- **`max_until_neg(xs)` の仕様**: 先頭と、2つ目から負の要素の手前までのうち最大のもの（空なら nil）を返し、状態を変えない。 -/
theorem max_until_neg_call (ms : Methods) (hms : ms.find? "max_until_neg" = some InjectBreak.«max_until_neg») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "max_until_neg" [.ref "Array" b] c st = (.ok (maxUntilNeg xs), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m, injBrk maxNegG none ((ints xs).take i) = .ok (some m) →
      (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")).run [m, (ints xs)[i]] c S =
        ((maxNegG m (ints xs)[i]).mapError .brk, S) := by
    intro i hi m hm
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti] at hm
    have hm' : ∃ a, m = .int a := by
      cases hxs : xs.take i with
      | nil => rw [hxs] at hm; cases hm
      | cons y ys =>
        rw [hxs] at hm
        simp only [ints, List.map_cons, injBrk] at hm
        have := injBrk_maxNeg y ys
        simp only [ints] at this
        rw [this] at hm
        split at hm
        · cases hm; exact ⟨_, rfl⟩
        · cases hm
    obtain ⟨a, rfl⟩ := hm'
    have hil : i < xs.length := by simpa [ints] using hi
    have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
    rw [hxi]
    by_cases hlt : xs[i] < 0
    · simp [S, maxNegG, hlt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
        lit_run hc0, breakM_run, handleO, excO, Except.mapError]
    · by_cases hgt : a > xs[i]
      · simp [S, maxNegG, hlt, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          lit_run hc0, Except.mapError]
      · simp [S, maxNegG, hlt, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          lit_run hc0, Except.mapError]
  have hinj := injectO_brk (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")) ws c s)
    (next := arrNext b) (ys := ints xs) (g := maxNegG) (init := none) (st := S) (bound := c.fuel)
    (arrNext_eq ha') hb (by simpa [ints] using hfuel)
  have hres : injBrkVal (injBrk maxNegG none (ints xs)) = maxUntilNeg xs := by
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [ints, List.map_cons, injBrk]
      have := injBrk_maxNeg y ys
      simp only [ints] at this
      rw [this]
      split
      · rename_i hall
        simp only [maxUntilNeg, takeWhile_of_all ys hall]
        rfl
      · rfl
  refine table_call_pure (m := InjectBreak.«max_until_neg») S hms rfl ?_ rfl rfl
  rw [InjectBreak.Code.«max_until_neg_eq»]
  have hp : InjectBreak.«max_until_neg».params = ["xs"] := rfl
  simp only [InjectBreak.Code.«max_until_neg», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl, sendBlock_array]
  simp only [blockSendO]
  rw [hinj, hres]


/-! ## tri_below(n, u) -/

/-- `tri_below` のブロックの値: 足すと `u` を超えるなら `break a`、そうでなければ足す。 -/
def triG (u : Int) (a x : Value) : Except Value Value := match a, x with
  | .int a, .int x => if a + x > u then .error (.int a) else .ok (.int (a + x))
  | _, _ => .ok .nil

/-- 左から足していき、`u` を超える手前で止めた和。 -/
def capSum (u : Int) : Int → List Int → Int
  | a, [] => a
  | a, x :: l => if a + x > u then a else capSum u (a + x) l

/-- `1..n` の要素。 -/
def oneToI (n : Nat) : List Int := (List.range n).map (fun k : Nat => 1 + (k : Int))

theorem injBrk_tri_val (u : Int) : ∀ (a : Int) (l : List Int),
    injBrkVal (injBrk (triG u) (some (.int a)) (ints l)) = .int (capSum u a l)
  | a, [] => rfl
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrk, triG, capSum]
    by_cases hx : a + x > u
    · simp [hx, injBrkVal]
    · simp only [hx, ite_false]
      exact injBrk_tri_val u (a + x) l

theorem injBrk_tri_acc (u : Int) : ∀ (a : Int) (l : List Int) (m : Value), 0 ≤ a → a ≤ max u 0 → (∀ x ∈ l, 0 ≤ x) →
    injBrk (triG u) (some (.int a)) (ints l) = .ok (some m) → ∃ a', m = .int a' ∧ 0 ≤ a' ∧ a' ≤ max u 0
  | a, [], m, h0, h1, _, h => by
    simp only [ints, List.map_nil, injBrk, Except.ok.injEq, Option.some.injEq] at h
    exact ⟨a, h.symm, h0, h1⟩
  | a, x :: l, m, h0, h1, hl, h => by
    simp only [ints, List.map_cons, injBrk, triG] at h
    by_cases hx : a + x > u
    · simp [hx] at h
    · simp only [hx, ite_false] at h
      have hx0 : 0 ≤ x := hl x (by simp)
      exact injBrk_tri_acc u (a + x) l m (by omega) (by omega) (fun y hy => hl y (by simp [hy])) h

/-- **`tri_below(n, u)` の仕様**: `1 + 2 + … ` を `n` まで、和が `u` を超える手前まで足した値を返し、状態を変えない。
Spinel モードでは `max u 0 + n` が int64 に収まること。 -/
theorem tri_below_call (ms : Methods) (hms : ms.find? "tri_below" = some InjectBreak.«tri_below») (k n : Nat) (u : Int)
    (c : Ctx) (st : St) (hfit : Fits c.mode (max u 0 + n)) (hfuel : n < c.fuel) :
    table ms (k + 1) "tri_below" [.int n, .int u] c st = (.ok (.int (capSum u 0 (oneToI n))), st) := by
  let S : St := { st with env := [("n", .int n), ("u", .int u)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hlen : (ints (oneToI n)).length = n := by simp [ints, oneToI]
  have hnext : ∀ i, rangeNext 1 n false i S = (ints (oneToI n))[i]? := by
    intro i
    rw [rangeNext_one]
    simp [ints, oneToI]
    rfl
  have hb : ∀ i (hi : i < (ints (oneToI n)).length) m, injBrk (triG u) (some (.int 0)) ((ints (oneToI n)).take i) = .ok (some m) →
      (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do breakM (← var "a"))
          else (do pure .nil)
        binop .add (← var "a") (← var "x"))).run [m, (ints (oneToI n))[i]] c S =
        ((triG u m (ints (oneToI n))[i]).mapError .brk, S) := by
    intro i hi m hm
    rw [hlen] at hi
    have hti : (ints (oneToI n)).take i = ints ((oneToI n).take i) := by simp [ints, List.map_take]
    rw [hti] at hm
    obtain ⟨a, rfl, ha0, ha1⟩ := injBrk_tri_acc u 0 _ m (Int.le_refl 0) (by omega)
      (fun y hy => by
        have := List.mem_of_mem_take hy
        simp only [oneToI, List.mem_map, List.mem_range] at this
        omega) hm
    have hxi : (ints (oneToI n))[i] = .int (1 + (i : Int)) := by simp [ints, oneToI]
    rw [hxi]
    have hfi : Fits c.mode (a + (1 + (i : Int))) := fits_of_le_fits hfit (by omega) (by omega)
    by_cases hgt : a + (1 + (i : Int)) > u
    · simp [S, triG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
        evalBinOp_add hfi, breakM_run, handleO, excO, Except.mapError]
    · simp [S, triG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
        evalBinOp_add hfi, Except.mapError]
  have hinj := injectO_brk (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do breakM (← var "a"))
          else (do pure .nil)
        binop .add (← var "a") (← var "x"))) ws c s)
    (next := rangeNext 1 n false) (ys := ints (oneToI n)) (g := triG u) (init := some (.int 0)) (st := S)
    (bound := c.fuel) hnext hb (by rw [hlen]; exact hfuel)
  refine table_call_pure (m := InjectBreak.«tri_below») S hms rfl ?_ rfl rfl
  rw [InjectBreak.Code.«tri_below_eq»]
  have hp : InjectBreak.«tri_below».params = ["n", "u"] := rfl
  simp only [InjectBreak.Code.«tri_below», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc0, lit_run hc1, rangeM_run]
  rw [show ({ st with env := [("n", Value.int n), ("u", Value.int u)] } : St) = S from rfl, sendBlock_range]
  simp only [blockSendO]
  rw [hinj, injBrk_tri_val]

end SpinelSem.Specs.InjectBreak
