import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InjectBreakReadState
import SpinelSem.Specs.InjectBreak

/-!
# tests/programs/inject_break_read_state.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InjectBreakReadState.Code.<メソッド名>`）と、
それが評価器と一致すること（`InjectBreakReadState.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InjectBreakReadState.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InjectBreakReadState

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inject_break_read_state.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InjectBreakReadState.program =
      { stdout := "17\n14\n0\n10\n9\n0\n17\n12\nnil\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.InjectBreak


/-! ## 位置で重みをつけた和 -/

/-- `l` の `j` 番目（0 から）に `n + j` の重みをつけた和。 -/
def wsum (n : Nat) (l : List Int) : Int := ((l.zipIdx n).map (fun q => (q.2 : Int) * q.1)).sum

theorem wsum_nil (n : Nat) : wsum n [] = 0 := rfl

theorem wsum_cons (n : Nat) (x : Int) (l : List Int) : wsum n (x :: l) = n * x + wsum (n + 1) l := by
  simp [wsum, List.zipIdx_cons]

theorem wsum_append_single (n : Nat) (l : List Int) (x : Int) : wsum n (l ++ [x]) = wsum n l + ((n + l.length : Nat) : Int) * x := by
  simp [wsum, List.zipIdx_append]

/-- ブロックの値: `i` 番目の要素 `x` が `p` を満たせば途中の値に `(i + 1) * x` を足し、満たさなければ途中の値で `break`。
`(i + 1)` はブロックが外の変数 `n` を数え上げた値。 -/
def wG (p : Int → Bool) (i : Nat) (a x : Value) : Except Value Value := match a, x with
  | .int a, .int x => if p x then .ok (.int (a + ((i : Int) + 1) * x)) else .error (.int a)
  | _, _ => .ok .nil

theorem injBrkI_w (p : Int → Bool) : ∀ (i : Nat) (a : Int) (l : List Int),
    injBrkI (wG p) i (some (.int a)) (ints l) =
      if l.all p then .ok (some (.int (a + wsum (i + 1) l))) else .error (.int (a + wsum (i + 1) (l.takeWhile p)))
  | i, a, [] => by simp [injBrkI, ints, wsum_nil]
  | i, a, x :: l => by
    simp only [ints, List.map_cons, injBrkI, wG, List.all_cons, List.takeWhile_cons]
    by_cases hx : p x = true
    · have ih := injBrkI_w p (i + 1) (a + ((i : Int) + 1) * x) l
      simp only [ints] at ih
      simp only [hx, ite_true, ih, Bool.true_and, wsum_cons]
      push_cast
      split <;> simp [Int.add_assoc]
    · simp [hx, wsum_nil]

/-! ## weighted_until(xs, u) -/

/-- **`weighted_until(xs, u)` の仕様**: 先頭から `u` 以下の要素が続くあいだ、`j` 番目（0 から）に `j + 1` の重みをつけた和を返し、
状態を変えない。ブロックの値は、ブロックが数え上げる外の変数 `n` を読む。Spinel モードでは、途中の和・重みをつけた要素・`xs` の長さが
int64 に収まること。 -/
theorem weighted_until_call (ms : Methods) (hms : ms.find? "weighted_until" = some InjectBreakReadState.«weighted_until»)
    (b k : Nat) (xs : List Int) (u : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hfuel : xs.length < c.fuel)
    (hfit : ∀ i, Fits c.mode (wsum 1 ((xs.takeWhile (fun x => decide (x ≤ u))).take i)))
    (hfitM : ∀ i (hi : i < xs.length), Fits c.mode (((i : Int) + 1) * xs[i])) (hfitL : Fits c.mode xs.length) :
    table ms (k + 1) "weighted_until" [.ref "Array" b, .int u] c st =
      (.ok (.int (wsum 1 (xs.takeWhile (fun x => decide (x ≤ u))))), st) := by
  let p : Int → Bool := fun x => decide (x ≤ u)
  let Sn : Nat → St := fun j => { st with env := [("n", .int j), ("xs", .ref "Array" b), ("u", .int u)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m s, s = Sn i →
      injBrkI (wG p) 0 (some (.int 0)) ((ints xs).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← binop .mul (← var "n") (← var "x")))).run [m, (ints xs)[i]] c s =
        ((wG p i m (ints xs)[i]).mapError .brk, s') ∧ s' = Sn (i + 1) := by
    intro i hi m s hs hm
    subst hs
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti, injBrkI_w] at hm
    have hil : i < xs.length := by simpa [ints] using hi
    have hfn : Fits c.mode ((i : Int) + 1) := fits_of_le_fits hfitL (by omega) (by omega)
    refine ⟨Sn (i + 1), ?_, rfl⟩
    split at hm
    · rename_i hall
      cases hm
      have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
      rw [hxi]
      by_cases hgt : xs[i] > u
      · have hp : p xs[i] = false := by simp [p]; omega
        simp [Sn, wG, hp, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc1, evalBinOp_add hfn, breakM_run, handleO, excO, Except.mapError]
      · have hp : p xs[i] = true := by simp [p]; omega
        have hall' : ∀ x ∈ xs.take (i + 1), p x = true := by
          rw [List.take_succ_eq_append_getElem hil]
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact List.all_eq_true.mp hall x hx
          · exact hp
        have hfi : Fits c.mode (wsum 1 (xs.take i) + ((i : Int) + 1) * xs[i]) := by
          have := hfit (i + 1)
          rw [takeWhile_take_of_all xs (i + 1) hall', List.take_succ_eq_append_getElem hil, wsum_append_single] at this
          have hl : (xs.take i).length = i := by simp; omega
          rw [hl] at this
          push_cast at this
          simpa [Int.add_comm 1] using this
        simp [Sn, wG, hp, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, lit_run hc1, evalBinOp_add hfn, evalBinOp_mul (hfitM i hil), evalBinOp_add hfi, Except.mapError]
    · cases hm
  obtain ⟨s', hinj, rfl⟩ := injectO_brkSI (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .gt (← var "x") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← binop .mul (← var "n") (← var "x")))) ws c s) (next := arrNext b) (ys := ints xs)
    (g := wG p) (init := some (.int 0)) (I := fun j s => s = Sn j)
    (st := { st with env := Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "n" (.int 0) }) (bound := c.fuel)
    (fun i s hs => by subst hs; exact arrNext_eq (st := Sn i) ha i) (fun h => by cases h) hb
    (by simpa [ints] using hfuel) rfl
  refine table_call_pure (m := InjectBreakReadState.«weighted_until») (Sn (injBrkCntI (wG p) 0 (some (.int 0)) (ints xs)))
    hms rfl ?_ rfl rfl
  rw [InjectBreakReadState.Code.«weighted_until_eq»]
  have hp : InjectBreakReadState.«weighted_until».params = ["xs", "u"] := rfl
  simp only [InjectBreakReadState.Code.«weighted_until», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    bindO_ok, lit_run hc0, assign_run]
  rw [show (Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "n" (.int 0)).lookup "xs" = .ref "Array" b from rfl,
    sendBlock_array]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj, injBrkI_w]
  split
  · rename_i hall
    simp only [injBrkVal, Option.getD_some, Int.zero_add]
    rw [takeWhile_of_all xs hall]
  · simp only [injBrkVal, Int.zero_add]
    rfl


/-! ## weighted_until_neg(xs) -/

/-- 先頭の要素と、2つ目から `p` を満たす要素が続くあいだ（初期値なしの `reduce` は先頭をブロックに渡さない）。 -/
def headWhile (p : Int → Bool) : List Int → List Int
  | [] => []
  | y :: ys => y :: ys.takeWhile p

/-- **`weighted_until_neg(xs)` の仕様**: 空なら nil、そうでなければ先頭と、2つ目から負でない要素が続くあいだの、`j` 番目（0 から）に
`j + 1` の重みをつけた和を返し、状態を変えない。初期値なしの `reduce` で、ブロックの値はブロックが数え上げる外の変数 `n`
（1 から始める）を読む。Spinel モードでは、途中の和・重みをつけた要素・`xs` の長さに 1 を足したものが int64 に収まること。 -/
theorem weighted_until_neg_call (ms : Methods)
    (hms : ms.find? "weighted_until_neg" = some InjectBreakReadState.«weighted_until_neg»)
    (b k : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i, Fits c.mode (wsum 1 ((headWhile (fun x => decide (0 ≤ x)) xs).take i)))
    (hfitM : ∀ i (hi : i < xs.length), Fits c.mode (((i : Int) + 1) * xs[i])) (hfitL : Fits c.mode (xs.length + 1)) :
    table ms (k + 1) "weighted_until_neg" [.ref "Array" b] c st =
      (.ok (if xs = [] then .nil else .int (wsum 1 (headWhile (fun x => decide (0 ≤ x)) xs))), st) := by
  let p : Int → Bool := fun x => decide (0 ≤ x)
  let Sn : Nat → St := fun j => { st with env := [("n", .int j), ("xs", .ref "Array" b)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m s, s = Sn (i - 1 + 1) →
      injBrkI (wG p) 0 none ((ints xs).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← binop .mul (← var "n") (← var "x")))).run [m, (ints xs)[i]] c s =
        ((wG p i m (ints xs)[i]).mapError .brk, s') ∧ s' = Sn (i + 1 - 1 + 1) := by
    intro i hi m s hs hm
    subst hs
    have hil : i < xs.length := by simpa [ints] using hi
    cases xs with
    | nil => simp at hil
    | cons y ys =>
      cases i with
      | zero => simp [ints, injBrkI] at hm
      | succ j =>
        have hjl : j < ys.length := by simp at hil; omega
        have hti : (ints (y :: ys)).take (j + 1) = .int y :: ints (ys.take j) := by simp [ints, List.map_take]
        rw [hti] at hm
        simp only [injBrkI] at hm
        rw [injBrkI_w] at hm
        have hn : j + 1 - 1 + 1 = j + 1 := by omega
        have hn' : j + 1 + 1 - 1 + 1 = j + 1 + 1 := by omega
        rw [hn, hn']
        have hfn : Fits c.mode ((j : Int) + 1 + 1) := fits_of_le_fits hfitL (by omega) (by simp; omega)
        have hxi : (ints (y :: ys))[j + 1] = .int ys[j] := by simp [ints]
        rw [hxi]
        refine ⟨Sn (j + 1 + 1), ?_, rfl⟩
        split at hm
        · rename_i hall
          cases hm
          by_cases hlt : ys[j] < 0
          · have hp : p ys[j] = false := by simp [p]; omega
            simp [Sn, wG, hp, hlt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
              assign_run, lit_run hc0, lit_run hc1, evalBinOp_add hfn, breakM_run, handleO, excO, Except.mapError]
          · have hp : p ys[j] = true := by simp [p]; omega
            have hall' : ∀ x ∈ ys.take (j + 1), p x = true := by
              rw [List.take_succ_eq_append_getElem hjl]
              intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact List.all_eq_true.mp hall x hx
              · exact hp
            have hM : Fits c.mode (((j : Int) + 1 + 1) * ys[j]) := by simpa using hfitM (j + 1) hil
            have hfi : Fits c.mode (y + wsum 2 (ys.take j) + ((j : Int) + 1 + 1) * ys[j]) := by
              have := hfit (j + 2)
              simp only [headWhile, List.take_succ_cons] at this
              rw [takeWhile_take_of_all ys (j + 1) hall', List.take_succ_eq_append_getElem hjl, wsum_cons,
                wsum_append_single] at this
              have hl : (ys.take j).length = j := by simp; omega
              rw [hl] at this
              push_cast at this
              have he : (2 + (j : Int)) = (j : Int) + 1 + 1 := by omega
              rw [he, Int.one_mul, ← Int.add_assoc] at this
              exact this
            simp [Sn, wG, hp, hlt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
              assign_run, lit_run hc0, lit_run hc1, evalBinOp_add hfn, evalBinOp_mul hM, evalBinOp_add hfi, Except.mapError]
        · cases hm
  obtain ⟨s', hinj, rfl⟩ := injectO_brkSI (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
        let _ ← if (← binop .lt (← var "x") (← lit 0)).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← binop .mul (← var "n") (← var "x")))) ws c s) (next := arrNext b) (ys := ints xs)
    (g := wG p) (init := none) (I := fun j s => s = Sn (j - 1 + 1))
    (st := { st with env := Env.set [("xs", Value.ref "Array" b)] "n" (.int 1) }) (bound := c.fuel)
    (fun i s hs => by subst hs; exact arrNext_eq (st := Sn (i - 1 + 1)) ha i) (fun _ s h => h) hb
    (by simpa [ints] using hfuel) rfl
  refine table_call_pure (m := InjectBreakReadState.«weighted_until_neg»)
    (Sn (injBrkCntI (wG p) 0 none (ints xs) - 1 + 1)) hms rfl ?_ rfl rfl
  rw [InjectBreakReadState.Code.«weighted_until_neg_eq»]
  have hp : InjectBreakReadState.«weighted_until_neg».params = ["xs"] := rfl
  simp only [InjectBreakReadState.Code.«weighted_until_neg», hp, RubyM.bind_run, var_run, List.zip_cons_cons,
    List.zip_nil_left, bindO_ok, lit_run hc1, assign_run]
  rw [show (Env.set [("xs", Value.ref "Array" b)] "n" (.int 1)).lookup "xs" = .ref "Array" b from rfl, sendBlock_array]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj]
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [ints, List.map_cons, injBrkI]
    have := injBrkI_w p 1 y ys
    simp only [ints] at this
    rw [this]
    split
    · rename_i hall
      simp only [injBrkVal, Option.getD_some, headWhile, wsum_cons, reduceCtorEq, ite_false]
      rw [takeWhile_of_all ys hall]
      simp
    · simp only [injBrkVal, headWhile, wsum_cons, reduceCtorEq, ite_false]
      simp
      rfl


/-! ## prefix_total(xs, u) -/

/-- 先頭からの和の列: `j` 番目は `xs` の先頭 `j + 1` 個の和。 -/
def prefs (xs : List Int) : List Int := (List.range xs.length).map (fun j => (xs.take (j + 1)).sum)

/-- ブロックの値: `i` 番目の要素では、外の変数の値 `Q i` が `u` 以下なら途中の値に `Q i` を足し、超えたら途中の値で `break`。
要素そのものは読まない（`Q i` はブロックが外の変数を書き換えたあとの値）。 -/
def capG (u : Int) (Q : Nat → Int) (i : Nat) (a _x : Value) : Except Value Value := match a with
  | .int a => if Q i ≤ u then .ok (.int (a + Q i)) else .error (.int a)
  | _ => .ok .nil

theorem injBrkI_cap (u : Int) (Q : Nat → Int) : ∀ (i : Nat) (a : Int) (l : List Value),
    injBrkI (capG u Q) i (some (.int a)) l =
      if ((List.range' i l.length).map Q).all (fun q => decide (q ≤ u)) then
        .ok (some (.int (a + ((List.range' i l.length).map Q).sum)))
      else .error (.int (a + (((List.range' i l.length).map Q).takeWhile (fun q => decide (q ≤ u))).sum))
  | i, a, [] => by simp [injBrkI]
  | i, a, x :: l => by
    simp only [injBrkI, capG, List.length_cons, List.range'_succ, List.map_cons, List.all_cons, List.takeWhile_cons,
      List.sum_cons]
    by_cases hq : Q i ≤ u
    · have ih := injBrkI_cap u Q (i + 1) (a + Q i) l
      simp only [hq, decide_true, ite_true, Bool.true_and, ih]
      split <;> simp [Int.add_assoc]
    · simp [hq]

theorem range'_map_prefs (xs : List Int) :
    (List.range' 0 xs.length).map (fun j => (xs.take (j + 1)).sum) = prefs xs := by
  simp [prefs, List.range_eq_range']

/-- **`prefix_total(xs, u)` の仕様**: 先頭からの和の列のうち、`u` 以下が続くあいだの和を返し、状態を変えない。
ブロックの値は、ブロックが書き換える外の変数 `s`（先頭からの和）を読む。Spinel モードでは、先頭からの和と途中の値が
int64 に収まること。 -/
theorem prefix_total_call (ms : Methods) (hms : ms.find? "prefix_total" = some InjectBreakReadState.«prefix_total»)
    (b k : Nat) (xs : List Int) (u : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hfuel : xs.length < c.fuel) (hfitP : ∀ i, Fits c.mode (xs.take i).sum)
    (hfitA : ∀ i, Fits c.mode ((((prefs xs).takeWhile (fun q => decide (q ≤ u))).take i).sum)) :
    table ms (k + 1) "prefix_total" [.ref "Array" b, .int u] c st =
      (.ok (.int (((prefs xs).takeWhile (fun q => decide (q ≤ u))).sum)), st) := by
  let Q : Nat → Int := fun j => (xs.take (j + 1)).sum
  let Sn : Nat → St := fun j => { st with env := [("s", .int (xs.take j).sum), ("xs", .ref "Array" b), ("u", .int u)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m s, s = Sn i →
      injBrkI (capG u Q) 0 (some (.int 0)) ((ints xs).take i) = .ok (some m) →
      ∃ s', (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "s" (← binop .add (← var "s") (← var "x"))
        let _ ← if (← binop .gt (← var "s") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "s"))).run [m, (ints xs)[i]] c s =
        ((capG u Q i m (ints xs)[i]).mapError .brk, s') ∧ s' = Sn (i + 1) := by
    intro i hi m s hs hm
    subst hs
    have hil : i < xs.length := by simpa [ints] using hi
    have hlen : ((ints xs).take i).length = i := by simp [ints]; omega
    rw [injBrkI_cap, hlen] at hm
    have hsum : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
      rw [List.take_succ_eq_append_getElem hil, List.sum_append]; simp
    have hQ : Q i = (xs.take i).sum + xs[i] := hsum
    have hfs : Fits c.mode ((xs.take i).sum + xs[i]) := hsum ▸ hfitP (i + 1)
    have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
    rw [hxi]
    refine ⟨Sn (i + 1), ?_, rfl⟩
    split at hm
    · rename_i hall
      cases hm
      by_cases hgt : (xs.take i).sum + xs[i] > u
      · have hq : ¬ Q i ≤ u := by omega
        simp [Sn, capG, hq, hgt, hsum, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, evalBinOp_add hfs, breakM_run, handleO, excO, Except.mapError]
      · have hq : Q i ≤ u := by omega
        have hr : List.range' 0 (i + 1) = List.range' 0 i ++ [i] := by
          rw [← List.range_eq_range', ← List.range_eq_range', List.range_succ]
        have hpre : (List.range' 0 (i + 1)).map Q = (prefs xs).take (i + 1) := by
          rw [← range'_map_prefs, ← List.map_take, ← List.range_eq_range', ← List.range_eq_range', List.take_range,
            Nat.min_eq_left (by omega)]
        have hall' : ∀ q ∈ (prefs xs).take (i + 1), decide (q ≤ u) = true := by
          rw [← hpre, hr, List.map_append]
          intro q hq'
          simp only [List.mem_append, List.mem_singleton, List.map_cons, List.map_nil] at hq'
          rcases hq' with hq' | rfl
          · exact List.all_eq_true.mp hall q hq'
          · simpa using hq
        have hfa : Fits c.mode (((List.range' 0 i).map Q).sum + ((xs.take i).sum + xs[i])) := by
          have := hfitA (i + 1)
          rw [takeWhile_take_of_all _ (i + 1) hall', ← hpre, hr, List.map_append, List.sum_append] at this
          simpa [hQ] using this
        have hq2 : (xs.take i).sum + xs[i] ≤ u := by omega
        simp [Sn, capG, hq2, hgt, hsum, hQ, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
          assign_run, evalBinOp_add hfs, evalBinOp_add hfa, Except.mapError]
    · cases hm
  obtain ⟨s', hinj, rfl⟩ := injectO_brkSI (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        let _ ← assign "s" (← binop .add (← var "s") (← var "x"))
        let _ ← if (← binop .gt (← var "s") (← var "u")).truthy then (do breakM (← var "a")) else (do pure .nil)
        binop .add (← var "a") (← var "s"))) ws c s) (next := arrNext b) (ys := ints xs)
    (g := capG u Q) (init := some (.int 0)) (I := fun j s => s = Sn j)
    (st := { st with env := Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "s" (.int 0) }) (bound := c.fuel)
    (fun i s hs => by subst hs; exact arrNext_eq (st := Sn i) ha i) (fun h => by cases h) hb
    (by simpa [ints] using hfuel) rfl
  refine table_call_pure (m := InjectBreakReadState.«prefix_total») (Sn (injBrkCntI (capG u Q) 0 (some (.int 0)) (ints xs)))
    hms rfl ?_ rfl rfl
  rw [InjectBreakReadState.Code.«prefix_total_eq»]
  have hp : InjectBreakReadState.«prefix_total».params = ["xs", "u"] := rfl
  simp only [InjectBreakReadState.Code.«prefix_total», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    bindO_ok, lit_run hc0, assign_run]
  rw [show (Env.set [("xs", Value.ref "Array" b), ("u", Value.int u)] "s" (.int 0)).lookup "xs" = .ref "Array" b from rfl,
    sendBlock_array]
  simp only [blockSendO]
  simp only at hinj
  rw [hinj, injBrkI_cap]
  have hl : (ints xs).length = xs.length := by simp [ints]
  have hQp : (List.range' 0 xs.length).map Q = prefs xs := range'_map_prefs xs
  simp only [hl, hQp]
  split
  · rename_i hall
    simp only [injBrkVal, Option.getD_some, Int.zero_add]
    rw [takeWhile_of_all _ hall]
  · simp only [injBrkVal, Int.zero_add]

end SpinelSem.Specs.InjectBreakReadState
