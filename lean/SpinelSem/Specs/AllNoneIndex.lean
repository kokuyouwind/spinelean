import SpinelSem.SpecSupport
import SpinelSem.FromRuby.AllNoneIndex
import SpinelSem.PredIndexLemmas
import SpinelSem.Specs.ArrFindAny
import SpinelSem.Specs.RangeHashFind

/-!
# tests/programs/all_none_index.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`AllNoneIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`AllNoneIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/AllNoneIndex.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.AllNoneIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/all_none_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel AllNoneIndex.program =
      { stdout := "true\nfalse\ntrue\ntrue\nfalse\n1\nnil\ntrue\nfalse\ntrue\n7\nnil\ntrue\nfalse\ntrue\nfalse\n1\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

open SpinelSem.Specs.ArrFindAny (gtv gt_block)
open SpinelSem.Specs.RangeHashFind (kv_gt_block)

/-!
### 段階58: 組み込みの Array・Range・Hash の `all?`・`none?`・`find_index`

どのメソッドも、ブロック `{ |x| x > t }`（Hash は `{ |k, v| v > t }`）をつけて `all?`・`none?`・`find_index` を呼ぶ。
一般の仕様（PredIndexLemmas.lean の `arr_all_call` など）に、段階54・57 のブロックの補題 `gt_block`・`kv_gt_block` を渡す。
Array と Hash は Integer の列 `ns`・組の列 `ps` で、Range は答えを閉じた形で書く。
-/

/-- all_none_index.rb のメソッド表。 -/
def aniMs : Methods := [AllNoneIndex.«all_over», AllNoneIndex.«none_over», AllNoneIndex.«index_over», AllNoneIndex.«all_over_r»,
  AllNoneIndex.«index_over_r», AllNoneIndex.«all_val_over», AllNoneIndex.«none_val_over», AllNoneIndex.«index_val_over»]

theorem aniMs_aall : NoDef aniMs "Array#all?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_anone : NoDef aniMs "Array#none?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_aidx : NoDef aniMs "Array#find_index&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_rall : NoDef aniMs "Range#all?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_ridx : NoDef aniMs "Range#find_index&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_hall : NoDef aniMs "Hash#all?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_hnone : NoDef aniMs "Hash#none?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aniMs_hidx : NoDef aniMs "Hash#find_index&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem gtv_comp (t : Int) : (fun x => (gtv t x).truthy) ∘ Value.int = fun n => decide (n > t) := by
  funext n; simp [gtv, Value.truthy]; cases decide (t < n) <;> rfl

theorem kv_gtv_comp (t : Int) :
    (fun kv : Value × Value => (gtv t kv.2).truthy) ∘ (fun p : Int × Int => ((Value.int p.1, Value.int p.2) : Value × Value)) =
      fun p => decide (p.2 > t) := by
  funext p; simp [gtv, Value.truthy]; cases decide (t < p.2) <;> rfl

/-! #### Array -/

/-- **`all_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.all? { |x| x > t }` は全部の要素が `t` より大きいかを返し、
状態を変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem all_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    table aniMs (k + 3) "all_over" [.ref "Array" b, .int t] c st =
      (.ok (.bool (ns.all (fun n => decide (n > t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_all_call (ms := aniMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aniMs_aall rfl ha (by simpa using hfuel)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table aniMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«all_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (.bool (ns.all (fun n => decide (n > t)))), S) := by
    rw [AllNoneIndex.Code.«all_over_eq»]
    simp only [AllNoneIndex.Code.«all_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "all?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Array" "all?")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.all_map, gtv_comp]
  have := table_call (m := AllNoneIndex.«all_over») (f := "all_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`none_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.none? { |x| x > t }` は `t` より大きい要素がないかを返し、
状態を変えない。 -/
theorem none_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    table aniMs (k + 3) "none_over" [.ref "Array" b, .int t] c st =
      (.ok (.bool (!ns.any (fun n => decide (n > t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_none_call (ms := aniMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aniMs_anone rfl ha (by simpa using hfuel)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table aniMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«none_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (.bool (!ns.any (fun n => decide (n > t)))), S) := by
    rw [AllNoneIndex.Code.«none_over_eq»]
    simp only [AllNoneIndex.Code.«none_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "none?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Array" "none?")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.any_map, gtv_comp]
  have := table_call (m := AllNoneIndex.«none_over») (f := "none_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`index_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.find_index { |x| x > t }` は `t` より大きい最初の要素の
添字（なければ nil）を返し、状態を変えない。Spinel のモードでは要素の数が `2^63 - 1` より小さいことも前提にする。 -/
theorem index_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    table aniMs (k + 3) "index_over" [.ref "Array" b, .int t] c st =
      (.ok (idxVal (ns.findIdx? (fun n => decide (n > t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_find_index_call (ms := aniMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aniMs_aidx rfl ha (by simpa using hfuel) (by simpa [c'] using hmode)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table aniMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«index_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (idxVal (ns.findIdx? (fun n => decide (n > t)))), S) := by
    rw [AllNoneIndex.Code.«index_over_eq»]
    simp only [AllNoneIndex.Code.«index_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "find_index" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Array" "find_index")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.findIdx?_map, gtv_comp]
  have := table_call (m := AllNoneIndex.«index_over») (f := "index_over") (k := k + 2) rfl rfl hb
  rw [this]

/-! #### Range -/

theorem gtv_comp' (t lo : Int) :
    (fun v => (gtv t v).truthy) ∘ (fun i : Nat => Value.int (lo + (i : Int))) = fun i : Nat => decide (lo + (i : Int) > t) := by
  funext i; simp [gtv, Value.truthy]; cases decide (t < lo + i) <;> rfl

/-- `lo..hi` の数が全部 `t` より大きいのは、空（`hi < lo`）か `t < lo` のとき。 -/
theorem rangeVals_all_gt (lo hi t : Int) :
    (rangeVals lo hi false).all (fun v => (gtv t v).truthy) = decide (hi < lo ∨ t < lo) := by
  simp only [rangeVals, List.all_map, gtv_comp' t lo, rangeLen, Bool.false_eq_true, ↓reduceIte]
  by_cases h : hi < lo ∨ t < lo
  · simp only [h, decide_true]
    rw [List.all_eq_true]; intro i hi'; simp at hi' ⊢; omega
  · simp only [h, decide_false]
    rw [List.all_eq_false]; exact ⟨0, by simp; omega, by simp; omega⟩

/-- `lo..hi` の中で `t` より大きい最初の数の添字は `max lo (t + 1) - lo`（それが範囲の中のとき）。 -/
theorem rangeVals_findIdx_gt (lo hi t : Int) :
    idxVal ((rangeVals lo hi false).findIdx? (fun v => (gtv t v).truthy)) =
      if max lo (t + 1) ≤ hi then .int (max lo (t + 1) - lo) else .nil := by
  simp only [rangeVals, List.findIdx?_map, gtv_comp' t lo, rangeLen, Bool.false_eq_true, ↓reduceIte]
  by_cases hle : max lo (t + 1) ≤ hi
  · simp only [hle, ↓reduceIte]
    have : (List.range (hi - lo + 1).toNat).findIdx? (fun i : Nat => decide (lo + (i : Int) > t)) = some (max lo (t + 1) - lo).toNat := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      intro j hj; simp; omega
    rw [this]
    have h1 : lo ≤ max lo (t + 1) := Int.le_max_left _ _
    simp [idxVal]
    omega
  · simp only [hle, ↓reduceIte]
    have : (List.range (hi - lo + 1).toNat).findIdx? (fun i : Nat => decide (lo + (i : Int) > t)) = none := by
      rw [List.findIdx?_eq_none_iff]; intro i hi; simp at hi ⊢; omega
    rw [this]; rfl

/-- **`all_over_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).all? { |x| x > t }` は、範囲が空か `t < lo` のときに
true を返し、状態を変えない。 -/
theorem all_over_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table aniMs (k + 3) "all_over_r" [.int lo, .int hi, .int t] c st =
      (.ok (.bool (decide (hi < lo ∨ t < lo))), st) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := range_all_call (ms := aniMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aniMs_rall rfl hfuel
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact gt_block (table aniMs (k + 1)) S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«all_over_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (.bool (decide (hi < lo ∨ t < lo))), S) := by
    rw [AllNoneIndex.Code.«all_over_r_eq»]
    simp only [AllNoneIndex.Code.«all_over_r», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    have hfb : enumFallback "Range" "all?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Range" "all?")) [.range lo hi false] c' s)
      (st := S) hcall rfl, rangeVals_all_gt, Bool.decide_or]
  have := table_call (m := AllNoneIndex.«all_over_r») (f := "all_over_r") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`index_over_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).find_index { |x| x > t }` は
`max lo (t + 1) - lo`（`max lo (t + 1)` が `hi` 以下のとき。そうでなければ nil）を返し、状態を変えない。
Spinel のモードでは範囲の長さが `2^63 - 1` より小さいことも前提にする。 -/
theorem index_over_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel)
    (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    table aniMs (k + 3) "index_over_r" [.int lo, .int hi, .int t] c st =
      (.ok (if max lo (t + 1) ≤ hi then .int (max lo (t + 1) - lo) else .nil), st) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := range_find_index_call (ms := aniMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aniMs_ridx rfl hfuel (by simpa [c'] using hmode)
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact gt_block (table aniMs (k + 1)) S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«index_over_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (if max lo (t + 1) ≤ hi then .int (max lo (t + 1) - lo) else .nil), S) := by
    rw [AllNoneIndex.Code.«index_over_r_eq»]
    simp only [AllNoneIndex.Code.«index_over_r», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    have hfb : enumFallback "Range" "find_index" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Range" "find_index")) [.range lo hi false] c' s)
      (st := S) hcall rfl, rangeVals_findIdx_gt]
  have := table_call (m := AllNoneIndex.«index_over_r») (f := "index_over_r") (k := k + 2) rfl rfl hb
  rw [this]

/-! #### Hash -/

/-- **`all_val_over` の仕様**: キーも値も Integer のどんな Hash（組の列 `ps`）と `t` でも、`h.all? { |k, v| v > t }` は、
全部の組の値が `t` より大きいかを返す。状態はヒープの末尾が伸びるだけ（組の配列）。 -/
theorem all_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ ys, table aniMs (k + 3) "all_val_over" [.ref "Hash" a, .int t] c st =
      (.ok (.bool (ps.all (fun p => decide (p.2 > t)))), { st with heap := st.heap ++ ys }) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨ys, hcall⟩ := hash_all_call (ms := aniMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) aniMs_hall rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨ys, ?_⟩
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«all_val_over».body c
      { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
      (.ok (.bool (ps.all (fun p => decide (p.2 > t)))), { S with heap := st.heap ++ ys }) := by
    rw [AllNoneIndex.Code.«all_val_over_eq»]
    simp only [AllNoneIndex.Code.«all_val_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "all?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Hash" "all?")) [.ref "Hash" a] c' s)
      (st := S) hcall rfl, intEntries, List.all_map, kv_gtv_comp]
  have := table_call (m := AllNoneIndex.«all_val_over») (f := "all_val_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`none_val_over` の仕様**: 同じく、`h.none? { |k, v| v > t }` は、値が `t` より大きい組がないかを返す。 -/
theorem none_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ ys, table aniMs (k + 3) "none_val_over" [.ref "Hash" a, .int t] c st =
      (.ok (.bool (!ps.any (fun p => decide (p.2 > t)))), { st with heap := st.heap ++ ys }) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨ys, hcall⟩ := hash_none_call (ms := aniMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) aniMs_hnone rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨ys, ?_⟩
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«none_val_over».body c
      { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
      (.ok (.bool (!ps.any (fun p => decide (p.2 > t)))), { S with heap := st.heap ++ ys }) := by
    rw [AllNoneIndex.Code.«none_val_over_eq»]
    simp only [AllNoneIndex.Code.«none_val_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "none?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Hash" "none?")) [.ref "Hash" a] c' s)
      (st := S) hcall rfl, intEntries, List.any_map, kv_gtv_comp]
  have := table_call (m := AllNoneIndex.«none_val_over») (f := "none_val_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`index_val_over` の仕様**: 同じく、`h.find_index { |k, v| v > t }` は、値が `t` より大きい最初の組の添字（なければ nil）を返す。
Spinel のモードでは組の数が `2^63 - 1` より小さいことも前提にする。 -/
theorem index_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ps.length < 9223372036854775807) :
    ∃ ys, table aniMs (k + 3) "index_val_over" [.ref "Hash" a, .int t] c st =
      (.ok (idxVal (ps.findIdx? (fun p => decide (p.2 > t)))), { st with heap := st.heap ++ ys }) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨ys, hcall⟩ := hash_find_index_call (ms := aniMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) aniMs_hidx rfl ha (by simpa using hfuel)
    (by simpa [c', intEntries] using hmode)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨ys, ?_⟩
  have hb : denote (table aniMs (k + 2)) AllNoneIndex.«index_val_over».body c
      { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
      (.ok (idxVal (ps.findIdx? (fun p => decide (p.2 > t)))), { S with heap := st.heap ++ ys }) := by
    rw [AllNoneIndex.Code.«index_val_over_eq»]
    simp only [AllNoneIndex.Code.«index_val_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "find_index" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aniMs (k + 2) (blockName (methodKey "Hash" "find_index")) [.ref "Hash" a] c' s)
      (st := S) hcall rfl, intEntries, List.findIdx?_map, kv_gtv_comp]
  have := table_call (m := AllNoneIndex.«index_val_over») (f := "index_val_over") (k := k + 2) rfl rfl hb
  rw [this]

end SpinelSem.Specs.AllNoneIndex
