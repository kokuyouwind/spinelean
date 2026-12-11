import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InjectBreakState
import SpinelSem.Specs.InjectBreak

/-!
# tests/programs/inject_break_state.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InjectBreakState.Code.<メソッド名>`）と、
それが評価器と一致すること（`InjectBreakState.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InjectBreakState.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InjectBreakState

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inject_break_state.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InjectBreakState.program =
      { stdout := "4\n3\n0\n[1, 2, 3, 4, 5]\n[1, 2, 3]\n[]\n3\n0\n0\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.InjectBreak


/-! ## seen_until(xs, u) -/

/-- 先頭から `p` を満たす要素が続くなら全部の数、そうでなければ最初の `p` を満たさない要素までの数。 -/
def stopCnt (p : Int → Bool) (xs : List Int) : Nat :=
  if xs.all p then xs.length else (xs.takeWhile p).length + 1

/-- `seen_until` が調べる要素の数: 先頭から `u` 以下の要素が続くなら全部、そうでなければ最初の `u` より大きい要素まで。 -/
abbrev seenCnt (u : Int) (xs : List Int) : Nat := stopCnt (fun x => decide (x ≤ u)) xs

theorem injBrkCnt_sum (u : Int) : ∀ (a : Int) (l : List Int), injBrkCnt (sumG u) (some (.int a)) (ints l) = seenCnt u l
  | a, [] => rfl
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrkCnt, sumG]
    by_cases hx : x > u
    · have hx' : ¬ x ≤ u := by omega
      simp [seenCnt, stopCnt, hx, hx']
    · have hx' : x ≤ u := by omega
      have ih := injBrkCnt_sum u (a + x) l
      simp only [ints] at ih
      simp only [hx, ite_false, ih, seenCnt, stopCnt, List.all_cons, hx', decide_true, Bool.true_and, List.takeWhile_cons,
        ite_true, List.length_cons]
      split <;> rfl

/-- **`seen_until(xs, u)` の仕様**: 調べた要素の数（`u` 以下の要素が続くあいだと、止めた要素）を返し、状態を変えない。
ブロックは外の変数 `n` を数え上げてから `break` する。Spinel モードでは、途中の和と `xs` の長さが int64 に収まること。 -/
theorem seen_until_call (ms : Methods) (hms : ms.find? "seen_until" = some InjectBreakState.«seen_until») (b k : Nat)
    (xs : List Int) (u : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i, Fits c.mode ((xs.takeWhile (fun x => decide (x ≤ u))).take i).sum) (hfitL : Fits c.mode xs.length) :
    table ms (k + 1) "seen_until" [.ref "Array" b, .int u] c st = (.ok (.int (seenCnt u xs)), st) := by
  let Sn : Nat → St := fun j => { st with env := [("n", .int j), ("xs", .ref "Array" b), ("u", .int u)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m s, s = Sn i →
      injBrk (sumG u) (some (.int 0)) ((ints xs).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "x"))).run [m, (ints xs)[i]] c s = ((sumG u m (ints xs)[i]).mapError .brk, s') ∧
        s' = Sn (i + 1) := by
    intro i hi m s hs hm
    subst hs
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti, injBrk_sum] at hm
    have hil : i < xs.length := by simpa [ints] using hi
    have hfn : Fits c.mode ((i : Int) + 1) := fits_of_le_fits hfitL (by omega) (by omega)
    refine ⟨Sn (i + 1), ?_, rfl⟩
    split at hm
    · rename_i hall
      cases hm
      have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
      rw [hxi]
      by_cases hgt : xs[i] > u
      · simp [Sn, sumG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc1, evalBinOp_add hfn, breakM_run, handleO, excO, Except.mapError]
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
        simp [Sn, sumG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc1, evalBinOp_add hfn, evalBinOp_add hfi, Except.mapError]
    · cases hm
  obtain ⟨s', hinj, rfl⟩ := injectO_brkS (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "x"))) ws c s) (next := arrNext b) (ys := ints xs) (g := sumG u)
    (init := some (.int 0)) (I := fun j s => s = Sn j)
    (st := { st with env := Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "n" (.int 0) }) (bound := c.fuel)
    (fun i s hs => by subst hs; exact arrNext_eq (st := Sn i) ha i) (fun h => by cases h) hb
    (by simpa [ints] using hfuel) rfl
  refine table_call_pure (m := InjectBreakState.«seen_until») (Sn (injBrkCnt (sumG u) (some (.int 0)) (ints xs)))
    hms rfl ?_ rfl rfl
  rw [InjectBreakState.Code.«seen_until_eq»]
  have hp : InjectBreakState.«seen_until».params = ["xs", "u"] := rfl
  simp only [InjectBreakState.Code.«seen_until», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    bindO_ok, lit_run hc0, assign_run]
  rw [show (Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "n" (.int 0)).lookup "xs" = .ref "Array" b from rfl,
    sendBlock_array]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj]
  simp [Sn, injBrkCnt_sum, Env.lookup_cons]


/-! ## compared_until_neg(xs) -/

/-- `compared_until_neg` がブロックに渡す要素の数: 空なら 0、そうでなければ2つ目から、負でない要素が続くなら全部、
そうでなければ最初の負の要素まで（先頭はブロックに渡さない）。 -/
def cmpCnt : List Int → Nat
  | [] => 0
  | _ :: l => stopCnt (fun y => decide (0 ≤ y)) l

theorem injBrkCnt_maxNeg : ∀ (a : Int) (l : List Int),
    injBrkCnt maxNegG (some (.int a)) (ints l) = stopCnt (fun y => decide (0 ≤ y)) l
  | a, [] => rfl
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrkCnt, maxNegG]
    by_cases hx : x < 0
    · have hx' : ¬ 0 ≤ x := by omega
      simp [stopCnt, hx, hx']
    · have hx' : 0 ≤ x := by omega
      have ih := injBrkCnt_maxNeg (if a > x then a else x) l
      simp only [ints] at ih
      simp only [hx, ite_false, ih, stopCnt, List.all_cons, hx', decide_true, Bool.true_and, List.takeWhile_cons,
        ite_true, List.length_cons]
      split <;> rfl

theorem injBrkCnt_maxNeg_none (xs : List Int) : injBrkCnt maxNegG none (ints xs) - 1 = cmpCnt xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have := injBrkCnt_maxNeg y ys
    simp only [ints] at this
    simp only [ints, List.map_cons, injBrkCnt, this, cmpCnt, Nat.add_sub_cancel]

/-- **`compared_until_neg(xs)` の仕様**: 初期値なしの `reduce` がブロックに渡した要素の数（負の要素で止めたときはその要素まで）を
返し、状態を変えない。ブロックは外の変数 `n` を数え上げてから `break` する。Spinel モードでは `xs` の長さが int64 に収まること。 -/
theorem compared_until_neg_call (ms : Methods) (hms : ms.find? "compared_until_neg" = some InjectBreakState.«compared_until_neg»)
    (b k : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hfitL : Fits c.mode xs.length) :
    table ms (k + 1) "compared_until_neg" [.ref "Array" b] c st = (.ok (.int (cmpCnt xs)), st) := by
  let Sn : Nat → St := fun j => { st with env := [("n", .int j), ("xs", .ref "Array" b)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m s, s = Sn (i - 1) →
      injBrk maxNegG none ((ints xs).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")).run [m, (ints xs)[i]] c s =
        ((maxNegG m (ints xs)[i]).mapError .brk, s') ∧ s' = Sn (i + 1 - 1) := by
    intro i hi m s hs hm
    subst hs
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti] at hm
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp [ints, injBrk] at hm
      · exact h0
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
    have hfn : Fits c.mode (((i - 1 : Nat) : Int) + 1) := fits_of_le_fits hfitL (by omega) (by omega)
    have hn1 : (((i - 1 : Nat) : Int) + 1) = ((i + 1 - 1 : Nat) : Int) := by omega
    have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
    rw [hxi]
    refine ⟨Sn (i + 1 - 1), ?_, rfl⟩
    by_cases hlt : xs[i] < 0
    · simp [Sn, maxNegG, hlt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
        assign_run, lit_run hc0, lit_run hc1, evalBinOp_add hfn, hn1, breakM_run, handleO, excO, Except.mapError]
    · by_cases hgt : a > xs[i]
      · simp [Sn, maxNegG, hlt, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc0, lit_run hc1, evalBinOp_add hfn, hn1, Except.mapError]
      · simp [Sn, maxNegG, hlt, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc0, lit_run hc1, evalBinOp_add hfn, hn1, Except.mapError]
  obtain ⟨s', hinj, rfl⟩ := injectO_brkS (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")) ws c s)
    (next := arrNext b) (ys := ints xs) (g := maxNegG) (init := none) (I := fun j s => s = Sn (j - 1))
    (st := { st with env := Env.set [("xs", Value.ref "Array" b)] "n" (.int 0) }) (bound := c.fuel)
    (fun i s hs => by subst hs; exact arrNext_eq (st := Sn (i - 1)) ha i) (fun _ s h => h) hb
    (by simpa [ints] using hfuel) rfl
  refine table_call_pure (m := InjectBreakState.«compared_until_neg») (Sn (injBrkCnt maxNegG none (ints xs) - 1))
    hms rfl ?_ rfl rfl
  rw [InjectBreakState.Code.«compared_until_neg_eq»]
  have hp : InjectBreakState.«compared_until_neg».params = ["xs"] := rfl
  simp only [InjectBreakState.Code.«compared_until_neg», hp, RubyM.bind_run, var_run, List.zip_cons_cons,
    List.zip_nil_left, bindO_ok, lit_run hc0, assign_run]
  rw [show (Env.set [("xs", Value.ref "Array" b)] "n" (.int 0)).lookup "xs" = .ref "Array" b from rfl, sendBlock_array]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj]
  simp [Sn, injBrkCnt_maxNeg_none, Env.lookup_cons]


/-! ## push_until(k, u) -/

/-- 左から足していき、`u` を超える要素で止めたときに調べた要素の数（超えた要素まで数える）。 -/
def capCnt (u : Int) : Int → List Int → Nat
  | _, [] => 0
  | a, x :: l => if a + x > u then 1 else capCnt u (a + x) l + 1

theorem injBrkCnt_tri (u : Int) : ∀ (a : Int) (l : List Int), injBrkCnt (triG u) (some (.int a)) (ints l) = capCnt u a l
  | a, [] => rfl
  | a, x :: l => by
    simp only [ints, List.map_cons, injBrkCnt, triG, capCnt]
    by_cases hx : a + x > u
    · simp [hx]
    · simp only [hx, ite_false]
      have ih := injBrkCnt_tri u (a + x) l
      simp only [ints] at ih
      rw [ih]

/-- **`push_until(k, u)` の仕様**: `1, 2, …, k` を足していき、和が `u` を超える要素で止める。調べた要素（超えた要素も含む）を
順に積んだ新しい配列（ヒープの末尾）を返す。ほかの状態は変えない。ブロックは外の配列 `out` に積んでから `break` する。
Spinel モードでは `max u 0 + n` が int64 に収まること。 -/
theorem push_until_call (ms : Methods) (hms : ms.find? "push_until" = some InjectBreakState.«push_until») (kk n : Nat) (u : Int)
    (c : Ctx) (st : St) (hfit : Fits c.mode (max u 0 + n)) (hfuel : n < c.fuel) :
    table ms (kk + 1) "push_until" [.int n, .int u] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (ints ((oneToI n).take (capCnt u 0 (oneToI n))))] }) := by
  let r := st.heap.length
  let Sn : Nat → St := fun j =>
    { st with env := [("out", .ref "Array" r), ("k", .int n), ("u", .int u)]
              heap := st.heap ++ [.arr (ints ((oneToI n).take j))] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hlen : (ints (oneToI n)).length = n := by simp [ints, oneToI]
  have hnext : ∀ i (s : St), rangeNext 1 n false i s = (ints (oneToI n))[i]? := by
    intro i s
    rw [rangeNext_one]
    simp [ints, oneToI]
    rfl
  have hpush : ∀ (L : List Value) (x : Value) (s : St), s.heap = st.heap ++ [.arr L] →
      dispatch (table ms kk) (.ref "Array" r) "<<" [x] c s = (.ok (.ref "Array" r), { s with heap := st.heap ++ [.arr (L ++ [x])] }) := by
    intro L x s hs
    rw [dispatch_array]
    simp [arraySendO, arrGet, hs, r, St.setHeap]
  have hb : ∀ i (hi : i < (ints (oneToI n)).length) m s, s = Sn i →
      injBrk (triG u) (some (.int 0)) ((ints (oneToI n)).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← dispatch (table ms kk) (← var "out") "<<" [← var "x"]
        let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do breakM (← var "a"))
          else (do pure .nil)
        binop .add (← var "a") (← var "x"))).run [m, (ints (oneToI n))[i]] c s =
        ((triG u m (ints (oneToI n))[i]).mapError .brk, s') ∧ s' = Sn (i + 1) := by
    intro i hi m s hs hm
    subst hs
    rw [hlen] at hi
    have hti : (ints (oneToI n)).take i = ints ((oneToI n).take i) := by simp [ints, List.map_take]
    rw [hti] at hm
    obtain ⟨a, rfl, ha0, ha1⟩ := injBrk_tri_acc u 0 _ m (Int.le_refl 0) (by omega)
      (fun y hy => by
        have := List.mem_of_mem_take hy
        simp only [oneToI, List.mem_map, List.mem_range] at this
        omega) hm
    have hxi : (ints (oneToI n))[i] = .int (1 + (i : Int)) := by simp [ints, oneToI]
    have htk : ints ((oneToI n).take (i + 1)) = ints ((oneToI n).take i) ++ [.int (1 + (i : Int))] := by
      rw [List.take_succ_eq_append_getElem (by simp [oneToI]; omega)]
      simp [ints, oneToI]
    rw [hxi]
    have hfi : Fits c.mode (a + (1 + (i : Int))) := fits_of_le_fits hfit (by omega) (by omega)
    have hp := hpush (ints ((oneToI n).take i)) (.int (1 + (i : Int)))
    refine ⟨Sn (i + 1), ?_, rfl⟩
    by_cases hgt : a + (1 + (i : Int)) > u
    · simp [Sn, triG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, hp, htk,
        evalBinOp_add hfi, breakM_run, handleO, excO, Except.mapError]
    · simp [Sn, triG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, hp, htk,
        evalBinOp_add hfi, Except.mapError]
  obtain ⟨s', hinj, rfl⟩ := injectO_brkS (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← dispatch (table ms kk) (← var "out") "<<" [← var "x"]
        let _ ← if (← binop .gt (← binop .add (← var "a") (← var "x")) (← var "u")).truthy then (do breakM (← var "a"))
          else (do pure .nil)
        binop .add (← var "a") (← var "x"))) ws c s)
    (next := rangeNext 1 n false) (ys := ints (oneToI n)) (g := triG u) (init := some (.int 0)) (I := fun j s => s = Sn j)
    (st := { st with env := Env.set [("k", Value.int n), ("u", Value.int u)] "out" (.ref "Array" r)
                     heap := st.heap ++ [.arr []] }) (bound := c.fuel)
    (fun i s _ => hnext i s) (fun h => by cases h) hb (by rw [hlen]; exact hfuel) rfl
  have hcall := table_call (ms := ms) (k := kk) (m := InjectBreakState.«push_until») (vs := [.int n, .int u]) (c := c)
    (st := st) (st2 := Sn (injBrkCnt (triG u) (some (.int 0)) (ints (oneToI n)))) (v := .ref "Array" r) hms rfl ?_
  · rw [hcall, injBrkCnt_tri]
  rw [InjectBreakState.Code.«push_until_eq»]
  have hp : InjectBreakState.«push_until».params = ["k", "u"] := rfl
  simp only [InjectBreakState.Code.«push_until», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    bindO_ok, lit_run hc0, lit_run hc1, assign_run, arrLit, allocO]
  rw [show (Env.set [("k", Value.int n), ("u", Value.int u)] "out" (.ref "Array" st.heap.length)).lookup "k" = .int n from rfl]
  simp only [rangeM_run, bindO_ok]
  rw [sendBlock_range]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj]
  simp [Sn, Env.lookup_cons, r]

end SpinelSem.Specs.InjectBreakState
