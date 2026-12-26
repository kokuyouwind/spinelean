import SpinelSem.FoldLemmas
import SpinelSem.FromRuby.FoldStats
import SpinelSem.RangeLemmas
import SpinelSem.SpecSupport

/-!
# tests/programs/fold_stats.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FoldStats.Code.<メソッド名>`）と、
それが評価器と一致すること（`FoldStats.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FoldStats.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FoldStats

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fold_stats.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FoldStats.program =
      { stdout := "4\n8\n4\n3628800\n1\n9\ntrue\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem SpinelSem.FromRuby

/-!
### count・min・max・sort・inject を使う Ruby のプログラムの定理

`tests/programs/fold_stats.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-count-sort-inject.md）。

- `count_at_least_call`: `count_at_least(xs, t)`（`xs.count { |x| x >= t }`）は t 以上の要素の数を返し、状態を変えない
- `spread_call`: `spread(xs)`（`xs.max - xs.min`、空なら 0）は最大と最小の差
- `median_call`: `median(xs)`（`s = xs.sort; s[s.size / 2]`）は小さい順に並べた真ん中の要素。並べた配列はヒープの末尾に残る。
  `median_mem`・`median_sorted`: その値は xs の要素で、並べた配列は小さい順で xs の並べ替え
- `fact_call`: `fact(n)`（`(1..n).inject(1) { |a, x| a * x }`）は n の階乗（Spinel モードでは途中の階乗が int64 に収まるとき）
- `my_max_call`: `my_max(xs)`（`xs.inject { |a, x| a > x ? a : x }`）は組み込みの `xs.max` と同じ値（空なら nil）
- `program_output`: ファイル全体の出力（両モード）
-/

/-! ## count_at_least(xs, t) -/

/-- 比べるブロックの値: 整数なら `x >= t` の真偽。 -/
def geT (t : Int) (v : Value) : Value := match v with
  | .int x => .bool (decide (x ≥ t))
  | _ => .nil

theorem countP_ints_ge (xs : List Int) (t : Int) :
    (ints xs).countP (fun v => (geT t v).truthy) = xs.countP (fun x => decide (x ≥ t)) := by
  simp only [ints, List.countP_map]
  apply List.countP_congr
  intro x _
  by_cases h : t ≤ x <;> simp [geT, Value.truthy, h]

/-- **`count_at_least(xs, t)` の仕様**: 番地 `b` の整数の配列 `xs` について、t 以上の要素の数を返し、状態を変えない。 -/
theorem count_at_least_call (ms : Methods) (hms : ms.find? "count_at_least" = some FoldStats.«count_at_least») (b k : Nat)
    (xs : List Int) (t : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "count_at_least" [.ref "Array" b, .int t] c st =
      (.ok (.int (xs.countP (fun x => decide (x ≥ t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  have hb : ∀ v ∈ ints xs, (blockM ["x"] ["x"] (do binop .ge (← var "x") (← var "t"))).run [v] c S = (.ok (geT t v), S) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    simp [S, geT, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  refine table_call_pure (m := FoldStats.«count_at_least») S hms rfl ?_ rfl rfl
  rw [FoldStats.Code.«count_at_least_eq»]
  have hp : FoldStats.«count_at_least».params = ["xs", "t"] := rfl
  simp only [FoldStats.Code.«count_at_least», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b), ("t", Value.int t)] } : St) = S from rfl, sendBlock_array,
    count_arr_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := geT t) ha hb (by simpa using hfuel),
    countP_ints_ge]

/-! ## spread(xs) -/

/-- 最大と最小の差（空なら 0）。 -/
def spreadSpec : List Int → Int
  | [] => 0
  | n :: ns => ns.foldl max n - ns.foldl min n

/-- **`spread(xs)` の仕様**: 最大と最小の差（空なら 0）を返し、状態を変えない。Spinel モードでは、差と長さが int64 に収まること。 -/
theorem spread_call (ms : Methods) (hms : ms.find? "spread" = some FoldStats.«spread») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hfit : Fits c.mode (spreadSpec xs)) :
    table ms (k + 1) "spread" [.ref "Array" b] c st = (.ok (.int (spreadSpec xs)), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  refine table_call_pure (m := FoldStats.«spread») S hms rfl ?_ rfl rfl
  rw [FoldStats.Code.«spread_eq»]
  have hp : FoldStats.«spread».params = ["xs"] := rfl
  simp only [FoldStats.Code.«spread», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl]
  cases xs with
  | nil =>
    simp [dispatch_array, arr_size_run rfl ha', lit_run hc0, rubym, spreadSpec, ints]
  | cons n ns =>
    have hl : S.env.lookup "xs" = .ref "Array" b := rfl
    simp only [dispatch_array, arr_size_run rfl ha', lit_run hc0, bindO_ok]
    have hne : ((ints (n :: ns)).length : Int) ≠ 0 := by simp [ints]; omega
    simp only [rubym, hne, decide_false, Bool.false_eq_true, ite_false]
    have hr : objCmpRoute [] (arrGet S.heap b) = false := objCmpRoute_ints [] ha'
    simp only [hl, dispatch_array, dispatch_array_cmp (f := "max") _ _ (by decide) _ hr,
      dispatch_array_cmp (f := "min") _ _ (by decide) _ hr, arr_max_run ha', arr_min_run ha', aryOrderO_ok, intsMax, intsMin, bindO_ok, binop_int,
      evalBinOp_sub (by simpa [spreadSpec] using hfit), liftE, spreadSpec]

/-! ## median(xs) -/

/-- **`median(xs)` の仕様**: 小さい順に並べた新しい配列をヒープの末尾に置き、その真ん中（`xs.length / 2` 番目）を返す。
Spinel モードでは長さが int64 に収まること。 -/
theorem median_call (ms : Methods) (hms : ms.find? "median" = some FoldStats.«median») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hlen : Fits c.mode (xs.length : Int)) :
    table ms (k + 1) "median" [.ref "Array" b] c st =
      (.ok (arrIndex (ints (intSort xs)) ((xs.length / 2 : Nat) : Int)),
        { st with heap := st.heap ++ [.arr (ints (intSort xs))] }) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  let S1 : St := { S with heap := st.heap ++ [.arr (ints (intSort xs))], env := Env.set S.env "s" (.ref "Array" st.heap.length) }
  have hs1 : arrGet S1.heap st.heap.length = some (ints (intSort xs)) := by simp [S1, arrGet]
  have hlen' : (ints (intSort xs)).length = xs.length := by simp [ints]
  have hidx : arrIndexE (ints (intSort xs)) ((xs.length / 2 : Nat) : Int) =
      .ok (arrIndex (ints (intSort xs)) ((xs.length / 2 : Nat) : Int)) := by
    by_cases h0 : xs.length = 0
    · rw [h0]; rfl
    · exact arrIndexE_of_lt (by rw [hlen']; omega)
  have hbody : denote (table ms k) FoldStats.«median».body c { st with env := FoldStats.«median».params.zip [.ref "Array" b] } =
      (.ok (arrIndex (ints (intSort xs)) ((xs.length / 2 : Nat) : Int)), S1) := by
    rw [FoldStats.Code.«median_eq»]
    have hp : FoldStats.«median».params = ["xs"] := rfl
    simp only [FoldStats.Code.«median», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
      Env.lookup_cons, ite_true, bindO_ok]
    rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl,
      dispatch_array_cmp (f := "sort") _ _ (by decide) _ (objCmpRoute_ints [] ha'), arr_sort_run ha', aryOrderO_ok]
    rw [bindO_ok]
    simp only [assign_run]
    rw [show ({ ({ S with heap := S.heap ++ [HeapObj.arr (ints (intSort xs))] } : St) with
        env := Env.set S.env "s" (.ref "Array" S.heap.length) } : St) = S1 from rfl]
    have hl : S1.env.lookup "s" = .ref "Array" st.heap.length := by simp [S1, S, Env.set, Env.lookup]
    simp only [hl, dispatch_array, arr_size_run rfl hs1, bindO_ok, lit_run hc2, hlen',
      evalBinOp_div_nat _ 2 (by decide) hlen, rubym]
    rw [arr_index_run rfl hs1]
    exact congrArg (·, S1) hidx
  rw [table_call hms rfl hbody]

theorem arrIndex_ints_nat (L : List Int) (j : Nat) (h : j < L.length) : arrIndex (ints L) (j : Int) = .int L[j] := by
  have h0 : ¬ ((j : Int) < 0) := by omega
  simp [arrIndex, normIndex, h0, ints, h]

/-- 空でない配列の真ん中の値は、元の配列の要素。 -/
theorem median_mem (xs : List Int) (hne : xs ≠ []) :
    ∃ m, arrIndex (ints (intSort xs)) ((xs.length / 2 : Nat) : Int) = .int m ∧ m ∈ xs := by
  have hlt : xs.length / 2 < (intSort xs).length := by
    rw [intSort_length]
    have : 0 < xs.length := List.length_pos_iff.2 hne
    omega
  refine ⟨(intSort xs)[xs.length / 2], ?_, (intSort_perm xs).mem_iff.1 (List.getElem_mem hlt)⟩
  exact arrIndex_ints_nat _ _ hlt

/-- `sort` の結果は小さい順で、元の配列の並べ替え。 -/
theorem median_sorted (xs : List Int) : (intSort xs).Pairwise (· ≤ ·) ∧ (intSort xs).Perm xs :=
  ⟨intSort_sorted xs, intSort_perm xs⟩

/-! ## fact(n) -/

/-- n の階乗。 -/
def factI : Nat → Int
  | 0 => 1
  | n + 1 => factI n * (n + 1)

/-- 掛けるブロックの値。 -/
def mulG (a x : Value) : Value := match a, x with
  | .int a, .int x => .int (a * x)
  | _, _ => .nil

/-- `1..n` の要素。 -/
def oneTo (n : Nat) : List Value := (List.range n).map (fun k : Nat => Value.int (1 + k))

theorem injFold_fact (n : Nat) : ∀ i, i ≤ n → injFold mulG (some (.int 1)) ((oneTo n).take i) = some (.int (factI i))
  | 0, _ => rfl
  | i + 1, hi => by
    have hlt : i < (oneTo n).length := by simp [oneTo]; omega
    rw [List.take_succ_eq_append_getElem hlt, injFold_snoc, injFold_fact n i (by omega)]
    simp [oneTo, mulG, factI, Int.add_comm]

/-- **`fact(n)` の仕様**: n の階乗を返し、状態を変えない。Spinel モードでは n 以下の階乗が int64 に収まること（n ≦ 20）。 -/
theorem fact_call (ms : Methods) (hms : ms.find? "fact" = some FoldStats.«fact») (k n : Nat) (c : Ctx) (st : St)
    (hfit : ∀ i, i ≤ n → Fits c.mode (factI i)) (hfuel : n < c.fuel) :
    table ms (k + 1) "fact" [.int n] c st = (.ok (.int (factI n)), st) := by
  let S : St := { st with env := [("n", .int n)] }
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hlen : (oneTo n).length = n := by simp [oneTo]
  have hb : ∀ i (hi : i < (oneTo n).length) m, injFold mulG (some (.int 1)) ((oneTo n).take i) = some m →
      (blockM ["a", "x"] ["a", "x"] (do binop .mul (← var "a") (← var "x"))).run [m, (oneTo n)[i]] c S =
        (.ok (mulG m (oneTo n)[i]), S) := by
    intro i hi m hm
    rw [hlen] at hi
    rw [injFold_fact n i (by omega)] at hm
    cases hm
    have hfi : Fits c.mode (factI i * (1 + (i : Int))) := by
      have := hfit (i + 1) (by omega)
      simp only [factI] at this
      rwa [Int.add_comm (i : Int) 1] at this
    simp [S, oneTo, mulG, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym,
      evalBinOp_mul hfi]
  have hinj := injectO_pure (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do binop .mul (← var "a") (← var "x"))) ws c s)
    (next := rangeNext 1 n false) (ys := oneTo n) (g := mulG) (init := some (.int 1)) (st := S) (bound := c.fuel)
    (fun i => rangeNext_one n i S) hb (by rw [hlen]; exact hfuel)
  have hall : injFold mulG (some (.int 1)) (oneTo n) = some (.int (factI n)) := by
    have := injFold_fact n n (Nat.le_refl n)
    rwa [List.take_of_length_le (by simp [hlen])] at this
  refine table_call_pure (m := FoldStats.«fact») S hms rfl ?_ rfl rfl
  rw [FoldStats.Code.«fact_eq»]
  have hp : FoldStats.«fact».params = ["n"] := rfl
  simp only [FoldStats.Code.«fact», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc1, rangeM_run]
  rw [show ({ st with env := [("n", Value.int n)] } : St) = S from rfl, sendBlock_range]
  simp only [blockSendO]
  rw [hinj, hall]
  rfl

/-! ## my_max(xs) -/

/-- 大きいほうを選ぶブロックの値。 -/
def maxG (a x : Value) : Value := match a, x with
  | .int a, .int x => .int (if a > x then a else x)
  | _, _ => .nil

theorem injFold_max_some : ∀ (a : Int) (l : List Int), injFold maxG (some (.int a)) (ints l) = some (.int (l.foldl max a))
  | a, [] => rfl
  | a, x :: l => by
    have h : (if a > x then a else x) = max a x := by
      rw [Int.max_def]; split <;> split <;> omega
    simp only [ints, List.map_cons] at *
    simp only [injFold, maxG, h, List.foldl_cons]
    exact injFold_max_some (max a x) l

theorem injFold_max : ∀ l : List Int, injFold maxG none (ints l) = match intsMax l with | .int m => some (.int m) | _ => none
  | [] => rfl
  | x :: l => by
    simp only [ints, List.map_cons, injFold]
    exact injFold_max_some x l

/-- **`my_max(xs)` の仕様**: 組み込みの `xs.max` と同じ値（空なら nil）を返し、状態を変えない。 -/
theorem my_max_call (ms : Methods) (hms : ms.find? "my_max" = some FoldStats.«my_max») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "my_max" [.ref "Array" b] c st = (.ok (intsMax xs), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hb : ∀ i (hi : i < (ints xs).length) m, injFold maxG none ((ints xs).take i) = some m →
      (blockM ["a", "x"] ["a", "x"] (do
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")).run [m, (ints xs)[i]] c S =
        (.ok (maxG m (ints xs)[i]), S) := by
    intro i hi m hm
    have hti : (ints xs).take i = ints (xs.take i) := by simp [ints, List.map_take]
    rw [hti, injFold_max] at hm
    have hm' : ∃ a, m = .int a := by
      cases hxs : xs.take i with
      | nil => rw [hxs] at hm; cases hm
      | cons y ys =>
        rw [hxs] at hm
        exact ⟨_, (Option.some.inj hm).symm⟩
    obtain ⟨a, rfl⟩ := hm'
    have hxi : (ints xs)[i] = .int (xs[i]'(by simpa [ints] using hi)) := by simp [ints]
    rw [hxi]
    by_cases hgt : a > xs[i]'(by simpa [ints] using hi)
    · simp [S, maxG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
    · simp [S, maxG, hgt, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  have hinj := injectO_pure (blk := fun ws s => Block.run (blockM ["a", "x"] ["a", "x"] (do
        if (← binop .gt (← var "a") (← var "x")).truthy then var "a" else var "x")) ws c s) (next := arrNext b) (ys := ints xs) (g := maxG) (init := none) (st := S) (bound := c.fuel)
    (arrNext_eq ha') hb (by simpa [ints] using hfuel)
  have hres : (injFold maxG none (ints xs)).getD .nil = intsMax xs := by
    rw [injFold_max]
    cases xs with
    | nil => rfl
    | cons y ys => rfl
  refine table_call_pure (m := FoldStats.«my_max») S hms rfl ?_ rfl rfl
  rw [FoldStats.Code.«my_max_eq»]
  have hp : FoldStats.«my_max».params = ["xs"] := rfl
  simp only [FoldStats.Code.«my_max», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl, sendBlock_array]
  simp only [blockSendO]
  rw [hinj, hres]

/-- `my_max(xs)` と組み込みの `xs.max` は同じ値を返す（どちらも状態を変えない）。 -/
theorem my_max_eq_max (ms : Methods) (hms : ms.find? "my_max" = some FoldStats.«my_max») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "my_max" [.ref "Array" b] c st = arraySendO c.mode b "max" [] st := by
  rw [my_max_call ms hms b k xs c st ha hfuel, arr_max_run ha]

end SpinelSem.Specs.FoldStats
