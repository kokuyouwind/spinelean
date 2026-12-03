import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeHashWhile
import SpinelSem.RangeHashWhileLemmas
import SpinelSem.Specs.RangeHashFind

/-!
# tests/programs/range_hash_while.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeHashWhile.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeHashWhile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeHashWhile.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeHashWhile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_hash_while.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeHashWhile.program =
      { stdout := "[1, 2, 3]\n[1, 2, 3]\n[]\n[]\n[7, 8, 9, 10]\n[]\n[5, 6, 7, 8, 9]\n[[1, 10], [2, 30]]\n[]\n[]\n[[3, 2], [4, 40]]\n[]\n[[1, 10], [2, 30], [3, 2], [4, 40]]\n2\nnil\n0\n[1]\n[2, 3, 4, 5]\n1\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

open SpinelSem.Specs.ArrFindAny (gtv)
open SpinelSem.Specs.RangeHashFind (kv_gt_block)

/-!
### 段階71: 組み込みの Range・Hash の `take_while`・`drop_while` と、Range の `find_index(obj)`

`below_prefix_r`・`from_r` は Range `lo..hi` に、`val_over_prefix`・`after_val_over` は Hash に、ブロックをつけて `take_while`・
`drop_while` を呼ぶ。一般の仕様 `range_take_while_call`・`range_drop_while_call`・`hash_take_while_call`・`hash_drop_while_call`
（RangeHashWhileLemmas.lean）に、ブロックの値（Range は `{ |x| x < t }` の `lt_block`、Hash は段階57 の `kv_gt_block`）を渡す。
Range の答えは閉じた形（`lo..min hi (t - 1)`・`max lo t..hi`）で、Hash の答えは Integer の組の列 `ps` の `takeWhile`・`dropWhile`
を表す組の配列（`HashPairs`）で書く。`index_of_r` は値を渡す `find_index(n)`（`range_find_index_int_call`）。
-/

/-- range_hash_while.rb のメソッド表。 -/
def rwMs : Methods := [RangeHashWhile.«below_prefix_r», RangeHashWhile.«from_r», RangeHashWhile.«val_over_prefix»,
  RangeHashWhile.«after_val_over», RangeHashWhile.«index_of_r»]

theorem rwMs_nodef (f : String) (hf : f ∈ ["Range#take_while&", "Range#drop_while&", "Hash#take_while&", "Hash#drop_while&",
    "Range#find_index"]) : NoDef rwMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `x < t` の値（Integer の要素について）。 -/
def ltv (t : Int) : Value → Value
  | .int n => .bool (decide (n < t))
  | _ => .nil

/-- ブロック `{ |x| x < t }` を `yield` で呼んだものは、Integer の要素について状態を変えずに `x < t` を返す。 -/
theorem lt_block (_call : Callee) (E : Env) (F : List Env) (t n : Int) (s : St) (c : Ctx)
    (hE : List.lookup "t" E = some (.int t)) (hx : List.lookup "x" E = none) (hs : s.frames = E :: F) :
    yieldBlkO ["x"] ["x"] ((do binop .lt (← var "x") (← var "t")) c) [.int n] s = (.ok (ltv t (.int n)), s) := by
  rw [yieldBlkO_cons hs]
  have ht : Env.lookup (E.set "x" (.int n)) "t" = .int t := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hE]
  simp [bindParams, yieldArgs_one, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, ht, binop, binopO, evalBinOp_lt, liftE,
    retToO, handleO, excO, ltv, restore_set_of_none hx]
  rw [← hs]

theorem ltv_comp (t lo : Int) :
    (fun v => (ltv t v).truthy) ∘ (fun i : Nat => Value.int (lo + (i : Int))) = fun i : Nat => decide (i < (t - lo).toNat) := by
  funext i; simp [ltv, Value.truthy]
  by_cases h : lo + (i : Int) < t
  · have : i < (t - lo).toNat := by omega
    simp [h, this]; omega
  · have : ¬ i < (t - lo).toNat := by omega
    simp [h, this]; omega

theorem range_takeWhile_lt (n m : Nat) : (List.range n).takeWhile (fun i => decide (i < m)) = List.range (min n m) := by
  rw [take_takeWhile_of_all (i := min n m) (by simp; omega)]
  · rw [List.take_range]; congr 1; omega
  · rw [List.take_range, List.all_eq_true]; intro i hi; simp at hi ⊢; omega
  · intro h; simp at h ⊢; omega

theorem range_dropWhile_lt (n m : Nat) :
    (List.range n).dropWhile (fun i => decide (i < m)) = (List.range (n - m)).map (fun j => min n m + j) := by
  rw [← drop_takeWhile_length, range_takeWhile_lt, List.length_range]
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2; simp

/-- `lo..hi` の先頭から続く `t` より小さい数は `lo..min hi (t - 1)`。 -/
theorem rangeVals_takeWhile_lt (lo hi t : Int) :
    (rangeVals lo hi false).takeWhile (fun v => (ltv t v).truthy) = rangeVals lo (min hi (t - 1)) false := by
  simp only [rangeVals, List.takeWhile_map, ltv_comp, range_takeWhile_lt, rangeLen, Bool.false_eq_true, ↓reduceIte]
  congr 2; omega

/-- `lo..hi` の先頭から続く `t` より小さい数を捨てた残りは `max lo t..hi`。 -/
theorem rangeVals_dropWhile_lt (lo hi t : Int) :
    (rangeVals lo hi false).dropWhile (fun v => (ltv t v).truthy) = rangeVals (max lo t) hi false := by
  simp only [rangeVals, List.dropWhile_map, ltv_comp, range_dropWhile_lt, rangeLen, Bool.false_eq_true, ↓reduceIte, List.map_map]
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2; simp at h1 ⊢; omega

/-! #### Range の `take_while`・`drop_while` -/

/-- **`below_prefix_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).take_while { |x| x < t }` は、`lo` から
`min hi (t - 1)` までの数の新しい配列を返し、ほかの状態は変えない。前提は、範囲の長さが繰り返しの上限より小さいこと。 -/
theorem below_prefix_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table rwMs (k + 3) "below_prefix_r" [.int lo, .int hi, .int t] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (rangeVals lo (min hi (t - 1)) false)] }) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .lt (← var "x") (← var "t")) c)) }
  have hcall := range_take_while_call (ms := rwMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := ltv t) (rwMs_nodef _ (by simp)) rfl hfuel
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact lt_block (table rwMs (k + 1)) S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table rwMs (k + 2)) RangeHashWhile.«below_prefix_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr (rangeVals lo (min hi (t - 1)) false)] }) := by
    rw [RangeHashWhile.Code.«below_prefix_r_eq»]
    simp only [RangeHashWhile.Code.«below_prefix_r», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    have hfb : enumFallback "Range" "take_while" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rwMs (k + 2) (blockName (methodKey "Range" "take_while")) [.range lo hi false] c' s)
      (st := S) hcall rfl, rangeVals_takeWhile_lt]
  have := table_call (m := RangeHashWhile.«below_prefix_r») (f := "below_prefix_r") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`from_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).drop_while { |x| x < t }` は、`max lo t` から `hi` までの
数の新しい配列を返し、ほかの状態は変えない。前提は `below_prefix_r_call` と同じ。 -/
theorem from_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table rwMs (k + 3) "from_r" [.int lo, .int hi, .int t] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (rangeVals (max lo t) hi false)] }) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .lt (← var "x") (← var "t")) c)) }
  have hcall := range_drop_while_call (ms := rwMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := ltv t) (rwMs_nodef _ (by simp)) rfl hfuel
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact lt_block (table rwMs (k + 1)) S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table rwMs (k + 2)) RangeHashWhile.«from_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr (rangeVals (max lo t) hi false)] }) := by
    rw [RangeHashWhile.Code.«from_r_eq»]
    simp only [RangeHashWhile.Code.«from_r», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    have hfb : enumFallback "Range" "drop_while" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rwMs (k + 2) (blockName (methodKey "Range" "drop_while")) [.range lo hi false] c' s)
      (st := S) hcall rfl, rangeVals_dropWhile_lt]
  have := table_call (m := RangeHashWhile.«from_r») (f := "from_r") (k := k + 2) rfl rfl hb
  rw [this]

/-! #### Hash の `take_while`・`drop_while` -/

theorem kv_gtv_comp' (t : Int) :
    (fun kv : Value × Value => (gtv t kv.2).truthy) ∘ (fun p : Int × Int => ((Value.int p.1, Value.int p.2) : Value × Value)) =
      fun p => decide (p.2 > t) := by
  funext p; simp [gtv, Value.truthy]; cases decide (t < p.2) <;> rfl

/-- **`val_over_prefix` の仕様**: キーも値も Integer のどんな Hash（組の列 `ps`）と `t` でも、`h.take_while { |k, v| v > t }` は
新しい配列を返し、その中身は、先頭から続く値が `t` より大きい組（`ps.takeWhile`）を順に表す組の配列（`HashPairs`）。
状態はヒープの末尾が伸びるだけ。 -/
theorem val_over_prefix_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ vs ys, table rwMs (k + 3) "val_over_prefix" [.ref "Hash" a, .int t] c st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr vs] ++ ys }) ∧
      HashPairs st.heap.length (st.heap ++ [.arr vs] ++ ys) vs (intEntries (ps.takeWhile (fun p => decide (p.2 > t)))) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨vs, ys, hcall, hpairs⟩ := hash_take_while_call (ms := rwMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) (rwMs_nodef _ (by simp)) rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨vs, ys, ?_, ?_⟩
  · have hb : denote (table rwMs (k + 2)) RangeHashWhile.«val_over_prefix».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
        (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr vs] ++ ys }) := by
      rw [RangeHashWhile.Code.«val_over_prefix_eq»]
      simp only [RangeHashWhile.Code.«val_over_prefix», RubyM.bind_run, var_run, bindO_ok]
      have hfb : enumFallback "Hash" "take_while" true = true := by decide
      simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
      simp only [blockM]
      rw [callBlockO_ok (inv := fun s => table rwMs (k + 2) (blockName (methodKey "Hash" "take_while")) [.ref "Hash" a] c' s)
        (st := S) hcall rfl]
      simp [S]
    have := table_call (m := RangeHashWhile.«val_over_prefix») (f := "val_over_prefix") (k := k + 2) rfl rfl hb
    rw [this]
  · simpa [intEntries, List.takeWhile_map, kv_gtv_comp'] using hpairs

/-- **`after_val_over` の仕様**: キーも値も Integer のどんな Hash（組の列 `ps`）と `t` でも、`h.drop_while { |k, v| v > t }` は
新しい配列を返し、その中身は、先頭から続く値が `t` より大きい組を捨てた残り（`ps.dropWhile`）を順に表す組の配列（`HashPairs`）。
状態はヒープの末尾が伸びるだけ。 -/
theorem after_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ vs ys, table rwMs (k + 3) "after_val_over" [.ref "Hash" a, .int t] c st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr vs] ++ ys }) ∧
      HashPairs st.heap.length (st.heap ++ [.arr vs] ++ ys) vs (intEntries (ps.dropWhile (fun p => decide (p.2 > t)))) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨vs, ys, hcall, hpairs⟩ := hash_drop_while_call (ms := rwMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) (rwMs_nodef _ (by simp)) rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨vs, ys, ?_, ?_⟩
  · have hb : denote (table rwMs (k + 2)) RangeHashWhile.«after_val_over».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
        (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr vs] ++ ys }) := by
      rw [RangeHashWhile.Code.«after_val_over_eq»]
      simp only [RangeHashWhile.Code.«after_val_over», RubyM.bind_run, var_run, bindO_ok]
      have hfb : enumFallback "Hash" "drop_while" true = true := by decide
      simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
      simp only [blockM]
      rw [callBlockO_ok (inv := fun s => table rwMs (k + 2) (blockName (methodKey "Hash" "drop_while")) [.ref "Hash" a] c' s)
        (st := S) hcall rfl]
      simp [S]
    have := table_call (m := RangeHashWhile.«after_val_over») (f := "after_val_over") (k := k + 2) rfl rfl hb
    rw [this]
  · simpa [intEntries, List.dropWhile_map, kv_gtv_comp'] using hpairs

/-! #### Range の `find_index(n)` -/

/-- **`index_of_r` の仕様**: どんな Integer の `lo`・`hi`・`n` でも、`(lo..hi).find_index(n)` は、`n` が `lo..hi` の中にあれば
`n - lo`、なければ nil を返し、状態を変えない。前提は、範囲の長さが繰り返しの上限より小さいことと、Spinel のモードでは
`2^63 - 1` より小さいこと。 -/
theorem index_of_r_call (k : Nat) (lo hi n : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel)
    (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    table rwMs (k + 3) "index_of_r" [.int lo, .int hi, .int n] c st =
      (.ok (if lo ≤ n ∧ n ≤ hi then .int (n - lo) else .nil), st) := by
  have hfi := range_find_index_int_call (ms := rwMs) (k := k) (lo := lo) (up := hi) (x := false) (n := n) (c := c)
    (st := { st with env := [("lo", .int lo), ("hi", .int hi), ("n", .int n)] }) (rwMs_nodef _ (by simp)) hfuel hmode
  have hiff : (lo ≤ n ∧ n < lo + (rangeLen lo hi false : Int)) ↔ (lo ≤ n ∧ n ≤ hi) := by
    simp only [rangeLen, Bool.false_eq_true, ↓reduceIte]; omega
  have hfb : enumFallback "Range" "find_index" false = true := by decide
  have hb : denote (table rwMs (k + 2)) RangeHashWhile.«index_of_r».body c
      { st with env := ["lo", "hi", "n"].zip [Value.int lo, Value.int hi, Value.int n] } =
      (.ok (if lo ≤ n ∧ n ≤ hi then .int (n - lo) else .nil), { st with env := [("lo", .int lo), ("hi", .int hi), ("n", .int n)] }) := by
    rw [RangeHashWhile.Code.«index_of_r_eq»]
    simp only [RangeHashWhile.Code.«index_of_r», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey, rangeM_run]
    simp only [hiff] at hfi
    simpa [methodKey] using hfi
  have := table_call (m := RangeHashWhile.«index_of_r») (f := "index_of_r") (k := k + 2) rfl rfl hb
  rw [this]

end SpinelSem.Specs.RangeHashWhile
