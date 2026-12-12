import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeHashFind
import SpinelSem.RangeHashFindLemmas
import SpinelSem.Specs.ArrFindAny
import SpinelSem.PairReadLemmas

/-!
# tests/programs/range_hash_find.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeHashFind.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeHashFind.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeHashFind.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeHashFind

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_hash_find.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeHashFind.program =
      { stdout := "8\nnil\ntrue\nfalse\n[2, 30]\nnil\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


open SpinelSem.Specs.ArrFindAny (gtv gt_block)

/-!
### 組み込みの Range と Hash の `find`・`any?`

`first_over_r`・`any_over_r` は Range `lo..hi` に、`first_val_over`・`any_val_over` は Hash に、ブロックをつけて `find`・`any?` を呼ぶ。
一般の仕様 `range_find_call`・`range_any_call`・`hash_find_call`・`hash_any_call`（RangeHashFindLemmas.lean）に、ブロックの値
（Range は`gt_block`、Hash は `{ |k, v| v > t }` を組の配列に呼んだ `kv_gt_block`）を渡す。
Range は答えを閉じた形（`max lo (t + 1)` など）で、Hash は Integer の組の列 `ps` の `find?`・`any` で書く。
-/

/-- range_hash_find.rb のメソッド表。 -/
def rhMs : Methods := [RangeHashFind.«first_over_r», RangeHashFind.«any_over_r», RangeHashFind.«first_val_over»,
  RangeHashFind.«any_val_over»]

theorem rhMs_rfind : NoDef rhMs "Range#find&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem rhMs_rany : NoDef rhMs "Range#any?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem rhMs_hfind : NoDef rhMs "Hash#find&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem rhMs_hany : NoDef rhMs "Hash#any?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩


/-- `lo..hi` の中で `t` より大きい最初の数は `max lo (t + 1)`（それが `hi` 以下のとき）。 -/
theorem rangeVals_find_gt (lo hi t : Int) :
    ((rangeVals lo hi false).find? (fun v => (gtv t v).truthy)).getD .nil =
      if max lo (t + 1) ≤ hi then .int (max lo (t + 1)) else .nil := by
  have hf : (fun v => (gtv t v).truthy) ∘ (fun i : Nat => Value.int (lo + (i : Int))) = fun i : Nat => decide (lo + (i : Int) > t) := by
    funext i; simp [gtv, Value.truthy]; cases decide (t < lo + i) <;> rfl
  simp only [rangeVals, List.find?_map, hf, rangeLen, Bool.false_eq_true, ↓reduceIte]
  by_cases hle : max lo (t + 1) ≤ hi
  · simp only [hle, ↓reduceIte]
    have : (List.range (hi - lo + 1).toNat).find? (fun i : Nat => decide (lo + (i : Int) > t)) = some (max lo (t + 1) - lo).toNat := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      intro j hj; simp; omega
    rw [this]; simp only [Option.map_some, Option.getD_some, Value.int.injEq]; omega
  · simp only [hle, ↓reduceIte]
    have : (List.range (hi - lo + 1).toNat).find? (fun i : Nat => decide (lo + (i : Int) > t)) = none := by
      rw [List.find?_range_eq_none]; intro i hi; simp; omega
    rw [this]; rfl

/-- `lo..hi` の中に `t` より大きい数があるのは、空でなく `t < hi` のとき。 -/
theorem rangeVals_any_gt (lo hi t : Int) :
    (rangeVals lo hi false).any (fun v => (gtv t v).truthy) = decide (lo ≤ hi ∧ t < hi) := by
  have hf : (fun v => (gtv t v).truthy) ∘ (fun i : Nat => Value.int (lo + (i : Int))) = fun i : Nat => decide (lo + (i : Int) > t) := by
    funext i; simp [gtv, Value.truthy]; cases decide (t < lo + i) <;> rfl
  simp only [rangeVals, List.any_map, hf, rangeLen, Bool.false_eq_true, ↓reduceIte]
  by_cases h : lo ≤ hi ∧ t < hi
  · simp only [h, and_self, decide_true]
    rw [List.any_eq_true]
    refine ⟨(hi - lo).toNat, by simp; omega, by simp; omega⟩
  · simp only [h, decide_false]
    rw [List.any_eq_false]; intro i hi; simp at hi ⊢; omega

/-- **`first_over_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).find { |x| x > t }` は `max lo (t + 1)`
（それが `hi` 以下のとき。そうでなければ nil）を返し、状態を変えない。前提は、範囲の長さが繰り返しの上限より小さいこと。 -/
theorem first_over_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table rhMs (k + 3) "first_over_r" [.int lo, .int hi, .int t] c st =
      (.ok (if max lo (t + 1) ≤ hi then .int (max lo (t + 1)) else .nil), st) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hfind := range_find_call (ms := rhMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) rhMs_rfind rfl hfuel
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact gt_block S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table rhMs (k + 2)) RangeHashFind.«first_over_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (if max lo (t + 1) ≤ hi then .int (max lo (t + 1)) else .nil), S) := by
    rw [RangeHashFind.Code.«first_over_r_eq»]
    simp only [RangeHashFind.Code.«first_over_r», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Range" "find" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rhMs (k + 2) (blockName (methodKey "Range" "find")) [.range lo hi false] c' s)
      (st := S) hfind rfl, rangeVals_find_gt]
  have := table_call (m := RangeHashFind.«first_over_r») (f := "first_over_r") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`any_over_r` の仕様**: どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).any? { |x| x > t }` は `lo ≤ hi` かつ `t < hi`
のときに true を返し、状態を変えない。 -/
theorem any_over_r_call (k : Nat) (lo hi t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table rhMs (k + 3) "any_over_r" [.int lo, .int hi, .int t] c st =
      (.ok (.bool (decide (lo ≤ hi ∧ t < hi))), st) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hany := range_any_call (ms := rhMs) (k := k) (lo := lo) (up := hi) (x := false) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) rhMs_rany rfl hfuel
    (fun v hv s hs _ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact gt_block S.env S.frames t _ s c rfl rfl hs)
  have hb : denote (table rhMs (k + 2)) RangeHashFind.«any_over_r».body c
      { st with env := ["lo", "hi", "t"].zip [Value.int lo, Value.int hi, Value.int t] } =
      (.ok (.bool (decide (lo ≤ hi ∧ t < hi))), S) := by
    rw [RangeHashFind.Code.«any_over_r_eq»]
    simp only [RangeHashFind.Code.«any_over_r», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Range" "any?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup, rangeM_run]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rhMs (k + 2) (blockName (methodKey "Range" "any?")) [.range lo hi false] c' s)
      (st := S) hany rfl, rangeVals_any_gt, Bool.decide_and]
  have := table_call (m := RangeHashFind.«any_over_r») (f := "any_over_r") (k := k + 2) rfl rfl hb
  rw [this]

/-- ブロック `{ |k, v| v > t }` を `yield` で組の配列 `[k, v]` に呼んだもの（Hash の `find`・`any?` の中から呼ぶ）は、
状態を変えずに `v > t` を返す。 -/
theorem kv_gt_block (E : Env) (F : List Env) (t x y : Int) (b : Nat) (s : St) (c : Ctx)
    (hE : List.lookup "t" E = some (.int t)) (hk : List.lookup "k" E = none) (hv : List.lookup "v" E = none)
    (hs : s.frames = E :: F) (hb : arrGet s.heap b = some [.int x, .int y]) :
    yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c) [.ref "Array" b] s =
      (.ok (gtv t (.int y)), s) := by
  rw [yieldBlkO_cons hs]
  have ht : Env.lookup ((E.set "k" (.int x)).set "v" (.int y)) "t" = .int t := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hE]
  simp [yieldArgs, hb, bindParams, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, ht, binop, binopO, evalBinOp_gt,
    liftE, retToO, handleO, excO, gtv]
  have hr : restoreVars E ["k", "v"] ((E.set "k" (Value.int x)).set "v" (Value.int y)) = E := by
    simp only [restoreVars, hk, hv, Env.set, List.filter_cons]
    simp [filter_ne_of_lookup_none hk, filter_ne_of_lookup_none hv]
  rw [hr, ← hs]


/-- Integer の組の Hash で `{ |k, v| v > t }` の `find` が見つけるもの（組の列 `ps` で書く）。 -/
theorem hashFound_intEntries (ps : List (Int × Int)) (t : Int) (r : Value) (h : Heap) :
    HashFound ((intEntries ps).find? (fun kv => (gtv t kv.2).truthy)) r h ↔
      (match ps.find? (fun p => decide (p.2 > t)) with
        | some (x, y) => ∃ b, r = .ref "Array" b ∧ arrGet h b = some [.int x, .int y]
        | none => r = .nil) := by
  have hf : (fun kv : Value × Value => (gtv t kv.2).truthy) ∘ (fun p : Int × Int => ((Value.int p.1, Value.int p.2) : Value × Value)) =
      fun p => decide (p.2 > t) := by
    funext p; simp [gtv, Value.truthy]; cases decide (t < p.2) <;> rfl
  simp only [intEntries, List.find?_map, hf]
  cases ps.find? (fun p => decide (p.2 > t)) with
  | none => simp [HashFound]
  | some p => simp [HashFound]

theorem any_intEntries (ps : List (Int × Int)) (t : Int) :
    (intEntries ps).any (fun kv => (gtv t kv.2).truthy) = ps.any (fun p => decide (p.2 > t)) := by
  have hf : (fun kv : Value × Value => (gtv t kv.2).truthy) ∘ (fun p : Int × Int => ((Value.int p.1, Value.int p.2) : Value × Value)) =
      fun p => decide (p.2 > t) := by
    funext p; simp [gtv, Value.truthy]; cases decide (t < p.2) <;> rfl
  simp only [intEntries, List.any_map, hf]

/-- **`first_val_over` の仕様**: キーも値も Integer のどんな Hash（組の列 `ps`）と `t` でも、`h.find { |k, v| v > t }` は、
値が `t` より大きい最初の組 `(x, y)` の配列 `[x, y]`（なければ nil）を返す。状態はヒープの末尾が伸びるだけ（組の配列）。 -/
theorem first_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ r ys, table rhMs (k + 3) "first_val_over" [.ref "Hash" a, .int t] c st = (.ok r, { st with heap := st.heap ++ ys }) ∧
      (match ps.find? (fun p => decide (p.2 > t)) with
        | some (x, y) => ∃ b, r = .ref "Array" b ∧ arrGet (st.heap ++ ys) b = some [.int x, .int y]
        | none => r = .nil) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨r, ys, hfind, hfound⟩ := hash_find_call (ms := rhMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) rhMs_hfind rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨r, ys, ?_, (hashFound_intEntries ps t r _).1 hfound⟩
  have hb : denote (table rhMs (k + 2)) RangeHashFind.«first_val_over».body c
      { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } = (.ok r, { S with heap := st.heap ++ ys }) := by
    rw [RangeHashFind.Code.«first_val_over_eq»]
    simp only [RangeHashFind.Code.«first_val_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "find" true = true := by decide
    simp [sendBlock, blockDispatchO, pairBlockName_of_fallback hfb, hfb, Env.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rhMs (k + 2) (blockName (methodKey "Hash" "find")) [.ref "Hash" a] c' s)
      (st := S) hfind rfl]
  have := table_call (m := RangeHashFind.«first_val_over») (f := "first_val_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`any_val_over` の仕様**: キーも値も Integer のどんな Hash（組の列 `ps`）と `t` でも、`h.any? { |k, v| v > t }` は、
値が `t` より大きい組があるかを返す。状態はヒープの末尾が伸びるだけ（組の配列）。 -/
theorem any_val_over_call (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ ys, table rhMs (k + 3) "any_val_over" [.ref "Hash" a, .int t] c st =
      (.ok (.bool (ps.any (fun p => decide (p.2 > t)))), { st with heap := st.heap ++ ys }) := by
  let S : St := { st with env := [("h", .ref "Hash" a), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] ((do binop .gt (← var "v") (← var "t")) c)) }
  obtain ⟨ys, hany⟩ := hash_any_call (ms := rhMs) (k := k) (a := a) (es := intEntries ps) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := fun _ v => gtv t v) rhMs_hany rfl ha (by simpa using hfuel)
    (fun kv hkv b s hs hb => by
      obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.1 hkv
      exact kv_gt_block S.env S.frames t x y b s c rfl rfl rfl hs hb)
  refine ⟨ys, ?_⟩
  have hb : denote (table rhMs (k + 2)) RangeHashFind.«any_val_over».body c
      { st with env := ["h", "t"].zip [Value.ref "Hash" a, Value.int t] } =
      (.ok (.bool (ps.any (fun p => decide (p.2 > t)))), { S with heap := st.heap ++ ys }) := by
    rw [RangeHashFind.Code.«any_val_over_eq»]
    simp only [RangeHashFind.Code.«any_val_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "any?" true = true := by decide
    simp [sendBlock, blockDispatchO, pairBlockName_of_fallback hfb, hfb, Env.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table rhMs (k + 2) (blockName (methodKey "Hash" "any?")) [.ref "Hash" a] c' s)
      (st := S) hany rfl, any_intEntries]
  have := table_call (m := RangeHashFind.«any_val_over») (f := "any_val_over") (k := k + 2) rfl rfl hb
  rw [this]


/-! ### 見つけた組を組として読む -/

/-- **`first_val_over` が返す組**: `first_val_over_call` の戻り値をヒープから組に読み戻すと（`readPair`）、値が `t` より大きい最初の
組（`ps.find?` を値に写したもの）になる。見つからなければ戻り値は nil で、読み戻しも `none`。場合分けのない1つの式で言える。 -/
theorem first_val_over_pair (k a : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (t : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (intEntries ps, d, n)) (hfuel : ps.length < c.fuel) :
    ∃ r ys, table rhMs (k + 3) "first_val_over" [.ref "Hash" a, .int t] c st = (.ok r, { st with heap := st.heap ++ ys }) ∧
      readPair (st.heap ++ ys) r = (ps.find? (fun p => decide (p.2 > t))).map (fun p => (Value.int p.1, Value.int p.2)) := by
  obtain ⟨r, ys, hr, hs⟩ := first_val_over_call k a ps d n t c st ha hfuel
  refine ⟨r, ys, hr, ?_⟩
  revert hs
  cases ps.find? (fun p => decide (p.2 > t)) with
  | none => intro hs; subst hs; rfl
  | some p =>
    obtain ⟨x, y⟩ := p
    intro ⟨b, hb, hg⟩
    subst hb
    simp [readPair, hg]

end SpinelSem.Specs.RangeHashFind
