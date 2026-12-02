import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumStats
import SpinelSem.EnumLemmas

/-!
# tests/programs/enum_stats.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumStats.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumStats.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumStats.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumStats

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_stats.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumStats.program =
      { stdout := "173\n4\n24\n7\n50\n140\n5050\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階18: map・select・reject・sum を使う Ruby のプログラムの定理

`tests/programs/enum_stats.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-map-select-sum.md）。

- `sum_squares_call`: `sum_squares(xs)`（`xs.sum { |x| x * x }`）は二乗の和を返し、状態を変えない
- `at_least_call`・`below_call`: `at_least(xs, t)`（`select`）と `below(xs, t)`（`reject`）は、t 以上・t より小さい要素だけの
  新しい配列をヒープの末尾に置いて返す
- `at_least_below_sum`: 2つの結果の和を足すと、元の配列の和（`select` と `reject` は要素を分ける）
- `total_at_least_call`: `total_at_least(h, t)`（`h.select { ... }.sum { ... }`）は値が t 以上の組の値の合計
- `triangle_call`: `triangle(n)`（`(1..n).sum`）は n(n+1)/2（n が 1 より小さければ 0）
- `program_output`: ファイル全体の出力（両モード）
-/

/-! ## sum_squares(xs) -/

/-- **`sum_squares(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、二乗の和を返し、状態を変えない。
Spinel モードでは各要素の二乗と途中の和が int64 に収まり、繰り返しの上限が長さより大きいこと。 -/
theorem sum_squares_call (ms : Methods) (hms : ms.find? "sum_squares" = some EnumStats.«sum_squares») (b k : Nat)
    (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hsq : ∀ x ∈ xs, Fits c.mode (x * x)) (hs : ∀ i, Fits c.mode (0 + ((xs.map (fun x => x * x)).take i).sum))
    (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "sum_squares" [.ref "Array" b] c st = (.ok (.int (xs.map (fun x => x * x)).sum), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  let g : Value → Value := fun v => match v with
    | .int x => .int (x * x)
    | _ => .nil
  have hb : ∀ v ∈ ints xs, (blockM ["x"] ["x"] (do binop .mul (← var "x") (← var "x"))).run [v] c S = (.ok (g v), S) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    simp [S, g, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, evalBinOp_mul (hsq x hx)]
  have hmap : (ints xs).map g = ints (xs.map (fun x => x * x)) := by simp [ints, g]
  have hsum : sumInts c.mode (.int 0) ((ints xs).map g) = .ok (.int (0 + (xs.map (fun x => x * x)).sum)) := by
    rw [hmap]; exact sumInts_ints 0 _ hs
  refine table_call_pure (m := EnumStats.«sum_squares») S hms rfl ?_ rfl rfl
  rw [EnumStats.Code.«sum_squares_eq»]
  have hp : EnumStats.«sum_squares».params = ["xs"] := rfl
  simp only [EnumStats.Code.«sum_squares», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl, sendBlock_array,
    sum_arr_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := g) ha hb (by simpa using hfuel) hsum]
  simp

/-! ## at_least(xs, t)・below(xs, t) -/

/-- 比べるブロックの値: 整数なら `x >= t` の真偽。 -/
def geT (t : Int) (v : Value) : Value := match v with
  | .int x => .bool (decide (x ≥ t))
  | _ => .nil

theorem filter_ints_ge (xs : List Int) (t : Int) :
    (ints xs).filter (fun v => (geT t v).truthy) = ints (xs.filter (fun x => decide (x ≥ t))) := by
  simp only [ints, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [geT]

theorem filter_ints_lt (xs : List Int) (t : Int) :
    (ints xs).filter (fun v => !(geT t v).truthy) = ints (xs.filter (fun x => decide (x < t))) := by
  simp only [ints, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [geT, Function.comp, Value.truthy]
  by_cases h : t ≤ x
  · simp [h]
  · simp [h]; omega

/-- **`at_least(xs, t)` の仕様**: t 以上の要素だけの新しい配列をヒープの末尾に置いて返す。出力とほかのヒープは変えない。 -/
theorem at_least_call (ms : Methods) (hms : ms.find? "at_least" = some EnumStats.«at_least») (b k : Nat)
    (xs : List Int) (t : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "at_least" [.ref "Array" b, .int t] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ints (xs.filter (fun x => decide (x ≥ t))))] }) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  have hb : ∀ v ∈ ints xs, (blockM ["x"] ["x"] (do binop .ge (← var "x") (← var "t"))).run [v] c S = (.ok (geT t v), S) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    simp [S, geT, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  have hbody : denote (table ms k) EnumStats.«at_least».body c { st with env := EnumStats.«at_least».params.zip [.ref "Array" b, .int t] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr (ints (xs.filter (fun x => decide (x ≥ t))))] }) := by
    rw [EnumStats.Code.«at_least_eq»]
    have hp : EnumStats.«at_least».params = ["xs", "t"] := rfl
    simp only [EnumStats.Code.«at_least», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
      Env.lookup_cons, ite_true, bindO_ok]
    rw [show ({ st with env := [("xs", Value.ref "Array" b), ("t", Value.int t)] } : St) = S from rfl, sendBlock_array,
      select_arr_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := geT t) ha hb (by simpa using hfuel), filter_ints_ge]
  rw [table_call hms rfl hbody]

/-- **`below(xs, t)` の仕様**: t より小さい要素だけの新しい配列をヒープの末尾に置いて返す。 -/
theorem below_call (ms : Methods) (hms : ms.find? "below" = some EnumStats.«below») (b k : Nat)
    (xs : List Int) (t : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "below" [.ref "Array" b, .int t] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ints (xs.filter (fun x => decide (x < t))))] }) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  have hb : ∀ v ∈ ints xs, (blockM ["x"] ["x"] (do binop .ge (← var "x") (← var "t"))).run [v] c S = (.ok (geT t v), S) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    simp [S, geT, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  have hbody : denote (table ms k) EnumStats.«below».body c { st with env := EnumStats.«below».params.zip [.ref "Array" b, .int t] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr (ints (xs.filter (fun x => decide (x < t))))] }) := by
    rw [EnumStats.Code.«below_eq»]
    have hp : EnumStats.«below».params = ["xs", "t"] := rfl
    simp only [EnumStats.Code.«below», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
      Env.lookup_cons, ite_true, bindO_ok]
    rw [show ({ st with env := [("xs", Value.ref "Array" b), ("t", Value.int t)] } : St) = S from rfl, sendBlock_array,
      reject_arr_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := geT t) ha hb (by simpa using hfuel), filter_ints_lt]
  rw [table_call hms rfl hbody]

/-- `select` と `reject` は要素を分けるので、和を足すと元の和になる（Lean の関数の性質）。 -/
theorem at_least_below_sum (xs : List Int) (t : Int) :
    (xs.filter (fun x => decide (x ≥ t))).sum + (xs.filter (fun x => decide (x < t))).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≥ t
    · have : ¬ x < t := by omega
      rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using this),
        List.sum_cons, List.sum_cons]
      omega
    · have : x < t := by omega
      rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using this),
        List.sum_cons, List.sum_cons]
      omega

/-! ## total_at_least(h, t) -/

/-- 値の合計。 -/
def vsum (ps : List (Int × Int)) : Int := (ps.map (·.2)).sum

theorem filter_intEntries (ps : List (Int × Int)) (t : Int) :
    (intEntries ps).filter (fun e => (geT t e.2).truthy) = intEntries (ps.filter (fun p => decide (p.2 ≥ t))) := by
  simp only [intEntries, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [geT]

/-- **`total_at_least(h, t)` の仕様**: 番地 `a` の Hash の組がキーも値も Integer（`intEntries ps`）なら、値が t 以上の組の値の合計を返す。
途中で作る Hash（`select` の結果）がヒープの末尾に残る。Spinel モードでは途中の和が int64 に収まり、繰り返しの上限が組の数より大きいこと。 -/
theorem total_at_least_call (ms : Methods) (hms : ms.find? "total_at_least" = some EnumStats.«total_at_least»)
    (a k : Nat) (ps : List (Int × Int)) (d : Value) (m : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : st.heap[a]? = some (.hash (intEntries ps) d m))
    (hs : ∀ i, Fits c.mode (0 + (((ps.filter (fun p => decide (p.2 ≥ t))).map (·.2)).take i).sum))
    (hfuel : ps.length < c.fuel) :
    table ms (k + 1) "total_at_least" [.ref "Hash" a, .int t] c st =
      (.ok (.int (vsum (ps.filter (fun p => decide (p.2 ≥ t))))),
        { st with heap := st.heap ++ [.hash (intEntries (ps.filter (fun p => decide (p.2 ≥ t)))) .nil 0] }) := by
  let qs := ps.filter (fun p => decide (p.2 ≥ t))
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let S1 : St := { S with heap := st.heap ++ [.hash (intEntries qs) .nil 0] }
  -- select
  have hb1 : ∀ e ∈ intEntries ps, (blockM ["k", "v"] ["k", "v"] (do binop .ge (← var "v") (← var "t"))).run [e.1, e.2] c S =
      (.ok (geT t e.2), S) := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    simp [S, geT, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  have hsel : blockSendO c.mode (fun ws s => (blockM ["k", "v"] ["k", "v"] (do binop .ge (← var "v") (← var "t"))).run ws c s)
      c.fuel (.ref "Hash" a) "select" [] S = (.ok (.ref "Hash" st.heap.length), S1) := by
    rw [select_hash_pure (st := S) (blk := fun ws s => Block.run _ ws c s) (g := fun e => geT t e.2) (hashGet_of_eq ha) hb1 (by simpa using hfuel)]
    rw [filter_intEntries]
  -- sum
  have hH : S1.heap[st.heap.length]? = some (.hash (intEntries qs) .nil 0) := by simp [S1]
  have hb2 : ∀ e ∈ intEntries qs, (blockM ["k", "v"] ["k", "v"] (var "v")).run [e.1, e.2] c
      (hashIterSet (· + 1) st.heap.length S1) = (.ok e.2, hashIterSet (· + 1) st.heap.length S1) := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    simp [S1, S, hashIterSet, St.setHeap, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym]
  have hmap : (intEntries qs).map (fun e => e.2) = ints (qs.map (·.2)) := by simp [intEntries, ints]
  have hsum : sumInts c.mode (.int 0) ((intEntries qs).map (fun e => e.2)) = .ok (.int (0 + (qs.map (·.2)).sum)) := by
    rw [hmap]; exact sumInts_ints 0 _ hs
  have hqs : qs.length < c.fuel := Nat.lt_of_le_of_lt (List.length_filter_le _ _) hfuel
  have hsum2 : blockSendO c.mode (fun ws s => (blockM ["k", "v"] ["k", "v"] (var "v")).run ws c s) c.fuel
      (.ref "Hash" st.heap.length) "sum" [] S1 = (.ok (.int (0 + (qs.map (·.2)).sum)), S1) :=
    sum_hash_pure (blk := fun ws s => Block.run _ ws c s) (g := fun e => e.2) hH hb2 (by simpa using hqs) hsum
  have hbody : denote (table ms k) EnumStats.«total_at_least».body c
      { st with env := EnumStats.«total_at_least».params.zip [.ref "Hash" a, .int t] } =
      (.ok (.int (vsum qs)), S1) := by
    rw [EnumStats.Code.«total_at_least_eq»]
    have hp : EnumStats.«total_at_least».params = ["h", "t"] := rfl
    simp only [EnumStats.Code.«total_at_least», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
      Env.lookup_cons, ite_true, bindO_ok]
    rw [show ({ st with env := [("h", Value.ref "Hash" a), ("t", Value.int t)] } : St) = S from rfl, sendBlock_hash,
      hsel, bindO_ok, sendBlock_hash, hsum2]
    simp [vsum]
  rw [table_call hms rfl hbody]

/-! ## triangle(n) -/

/-- **`triangle(n)` の仕様**: `(1..n).sum` は n(n+1)/2（n が 1 より小さければ 0）。状態を変えない。
Spinel モードでは n が 2^30 以下のとき（Spinel は範囲を配列にするので、要素の数に上限がある）。 -/
theorem triangle_call (ms : Methods) (hms : ms.find? "triangle" = some EnumStats.«triangle») (k : Nat) (n : Int)
    (c : Ctx) (st : St) (hm : c.mode = .cruby ∨ n ≤ 2 ^ 30) :
    table ms (k + 1) "triangle" [.int n] c st = (.ok (.int (if n < 1 then 0 else n * (n + 1) / 2)), st) := by
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  refine table_call_pure (m := EnumStats.«triangle») { st with env := [("n", .int n)] } hms rfl ?_ rfl rfl
  rw [EnumStats.Code.«triangle_eq»]
  have hp : EnumStats.«triangle».params = ["n"] := rfl
  simp only [EnumStats.Code.«triangle», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc1, rangeM_run, dispatch_range (f := "sum") (hf := by simp)]
  simp only [evalSend, rangeSumE_one c.mode n hm, liftE]

end SpinelSem.Specs.EnumStats
