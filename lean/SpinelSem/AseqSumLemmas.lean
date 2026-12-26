import SpinelSem.AseqLemmas

/-!
# Enumerator の `sum` と ArithmeticSequence の `sum`

docs/decisions/2026-12-04-aseq-sum.md。Enumerator の `sum` は、Enumerable の `sum` の本体（`enumSumE`）の `each` を
`%each_pack` にしたもの。

- `enumr_sum_yieldsW`: **一般の仕様**。`%each_pack` が整数 `xs` を順に渡すなら（`ChunkYieldsW`）、`sum` は `xs.sum` を返す
  （Spinel モードでは途中の和が int64 に収まること）。ArithmeticSequence によらない形
- `enumr_aseq_sum`: ArithmeticSequence の場合（値の列は `stepInts`）
- `stepInts_sum`: その和の閉じた式（`2 * 和 = 個数 * (2 * 始まり + (個数 - 1) * 幅)`）
-/

namespace SpinelSem

/-- Enumerator の `sum` の本体（Enumerable の `sum` の `each` を `%each_pack` にしたもの）。 -/
def enumrSumBody : Expr := enumSumE.eachTo "%each_pack"

theorem builtinEnumTarget_enumrSum :
    builtinEnumTarget? "Enumerator#sum" = some (enumMethod "Enumerator" "sum" [cmpA] [.int 0] enumrSumBody, false) := by
  kernel_rfl

/-- **Enumerator の `sum` の一般の仕様**（ブロックと引数なし）: `%each_pack` が整数 `xs` を順に渡すなら、`sum` は `xs.sum` を返す。
出力とローカル変数は変えず、ヒープは `%each_pack` が変えてよい番地 `W` だけを変える。前提は、途中の和（先頭 `i` 個の和）が
どれも整数のモードに収まること。 -/
theorem enumr_sum_yieldsW {W : Nat → Prop} {ms : Methods} {k a : Nat} {c : Ctx} {h : Heap}
    {R : Nat → Heap → Value → Prop} {xs : List Int}
    (hms : NoDef ms "Enumerator#sum")
    (hpack : ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) h xs.length R)
    (hR : ∀ i (hi : i < xs.length) hh v, R i hh v → v = .int xs[i])
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (xs.take i).sum)
    (st : St) (hst : HeapUpd W h st.heap) :
    ∃ s', table ms (k + 5) "Enumerator#sum" [.ref "Enumerator" a] c st = (.ok (.int xs.sum), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ HeapUpd W h s'.heap := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp [invokeO, h1, h2, h3, show ¬ "Enumerator#sum" = procCallName from by decide, builtinEnumTarget_enumrSum]
  simp [invokeBuiltinO, invokeDefO, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumrSumBody,
    enumSumE, enumPushE, enumEachE, Expr.eachTo, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k + 4)) B c
      { env := [(selfKey, Value.ref "Enumerator" a)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.int xs.sum), S) ∧ S.out = st.out ∧ HeapUpd W h S.heap := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, denoteArgs_nil]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
    generalize hY : yieldBlkO _ _ _ = Y
    let E0 : Env := [("%r", Value.int 0), ("%a", Value.int 0), ("self", Value.ref "Enumerator" a)]
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.int (xs.take i).sum) ∧ List.lookup blockMarker E = none ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none ∧ List.lookup "%s" E = none
    have hE := hpack Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J trivial hst
      (fun i s e h => h) (fun i s t h => h)
      ⟨rfl, E0, rfl, by simp [E0], by simp [E0, blockMarker], by simp [E0], by simp [E0], by simp [E0], by simp [E0]⟩ ?step
    case step =>
      intro i hi s v ⟨hso, E, hsf, hr, hm, hx, hy, hc, hs0⟩ _ hRv
      subst hY
      have hv := hR i hi _ v hRv
      subst hv
      rw [yieldBlkO_cons hsf]
      have hs1 : (List.take (i+1) xs).sum = (List.take i xs).sum + xs[i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append]; simp
      have hf1 : Fits c.mode ((List.take i xs).sum + xs[i]) := hs1 ▸ hfit (i+1) (by omega)
      have hm1 : List.lookup blockMarker (E.set "%x" (.int xs[i])) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hfl : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Float" = false := fun h n => by
        rw [isAVH_reserved h _ (by decide)]; rfl
      simp [hfl, yieldArgs, bindParams, blockGivenM_run, hm1, rubym, isAM_run, orM_run, andM_run, enumX, enumY, cmpVar,
        Env.lookup_set_self, Env.lookup_set_of_ne, Env.lookup_of_lookup hr, evalBinOp_add hf1]
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, HeapUpd.refl _ _, hso, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hx, hy, hc]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self, hs1]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hm]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hs0]
    obtain ⟨r, s', hcall, hse, hu, hso, E, hsf, hr, -, -, -, -, hs0⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
    rw [callBlockO_ok (by rw [← hcb]; exact hcall) hsf]
    simp [hr, hs0, enumS, List.take_of_length_le (by simp : xs.length ≤ xs.length)]
    exact ⟨hso, hu⟩
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]
  exact ⟨_, rfl, rfl, h2, h3⟩

/-! ## ArithmeticSequence の `sum` -/

/-- `stepVals` の整数の列: `a, a + s, a + 2s, ...` を `aseqIntSize` 個。 -/
def stepInts (a b : Int) (x : Bool) (s : Int) : List Int :=
  (List.range (aseqIntSize a b s x).toNat).map (fun i : Nat => a + i * s)

theorem stepVals_eq_map (a b : Int) (x : Bool) (s : Int) : stepVals a b x s = (stepInts a b x s).map .int := by
  simp [stepVals, stepInts, List.map_map, Function.comp_def]

@[simp] theorem stepInts_length (a b : Int) (x : Bool) (s : Int) :
    (stepInts a b x s).length = (aseqIntSize a b s x).toNat := by simp [stepInts]

@[simp] theorem stepInts_getElem (a b : Int) (x : Bool) (s : Int) (i : Nat) (hi : i < (stepInts a b x s).length) :
    (stepInts a b x s)[i] = a + i * s := by simp [stepInts]

/-- 等差数列の和の閉じた式: `n` 項の和の 2 倍は `n * (2a + (n - 1) s)`。 -/
theorem range_map_sum_two (a s : Int) (n : Nat) :
    2 * ((List.range n).map (fun i : Nat => a + i * s)).sum = n * (2 * a + (n - 1) * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Int.mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    push_cast
    grind

/-- **ArithmeticSequence の和の閉じた式**: `a.step(b, s)`・`(a..b).step(s)` が渡す値の和の 2 倍は、個数を `n` として
`n * (2a + (n - 1) s)`。 -/
theorem stepInts_sum_two (a b : Int) (x : Bool) (s : Int) :
    2 * (stepInts a b x s).sum = (aseqIntSize a b s x) * (2 * a + (aseqIntSize a b s x - 1) * s) := by
  rw [stepInts, range_map_sum_two, Int.toNat_of_nonneg (aseqIntSize_nonneg a b s x)]

/-- **ArithmeticSequence の `sum`**: `a.step(b, s).sum`・`(a..b).step(s).sum` は `stepInts a b x s` の和を返す（状態は変えない。
Spinel モードでは途中の和が int64 に収まること）。 -/
theorem enumr_aseq_sum {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    (hms : NoDef ms "Enumerator#sum") (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel)
    (hfit : ∀ i, i ≤ (stepInts a' b x s).length → Fits c.mode ((stepInts a' b x s).take i).sum)
    (st : St) (hst : st.heap = h) :
    ∃ s', table ms (k + 5) "Enumerator#sum" [.ref "Enumerator" a] c st = (.ok (.int (stepInts a' b x s).sum), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ HeapUpd (fun _ => False) h s'.heap := by
  have hpack := chunkYieldsW_of_packStopsW (enumr_aseq_packW (W := fun _ => False) (k := k) hms0 hms1 (by simp) (by simp)
    hf hrecv hmeth hw hr hs hfuel)
  have hlen : (stepVals a' b x s).length = (stepInts a' b x s).length := by simp
  rw [hlen] at hpack
  exact enumr_sum_yieldsW hms hpack (fun i hi _ v ⟨hi', hv⟩ => by rw [hv]; simp) hfit st (hst ▸ HeapUpd.refl _ _)

/-! ## ArithmeticSequence の `map`（引数1つのブロック） -/

/-- 引数1つのブロック `|z|`（本体 `body`）の1回: 本体が状態を変えずに値を返すなら、ブロックもその値を返し、呼び出し元の変数
（`frames` の先頭）は `z` を除いて変わらない。 -/
theorem yieldBlk1_pure (z : String) {body : St → Outcome Value} {s : St} {E : Env} {F : List Env} {v w : Value}
    (hF : s.frames = E :: F) (hz : List.lookup z E = none)
    (hbody : body { s with env := E.set z v, frames := F } = (.ok w, { s with env := E.set z v, frames := F })) :
    ∃ E', yieldBlkO [z] [z] body [v] s = (.ok w, { s with frames := E' :: F }) ∧ ∀ y, List.lookup y E' = List.lookup y E := by
  refine ⟨restoreVars E [z] (E.set z v), ?_, fun y => ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, hbody, handleO, retToO, excO]
  · by_cases hy : y = z
    · subst hy
      rw [hz]; exact restoreVars_lookup_none _ hz _ (.inr (by simp))
    · rw [restoreVars_lookup_notin _ (by simp [hy]), lookup_set_ne _ _ hy]

/-- **ArithmeticSequence の `map`（引数1つのブロック）**: `a.step(b, s).map { |z| ... }` で、ブロックの本体が `z` が列の値 `v` の
ときに状態を変えずに `g v` を返すなら、`map` は `stepVals` に `g` を写した新しい配列を返す。呼び出し元の変数は変わらない
（`enumr_aseq_map_mem` はブロックが状態をまったく変えない形。こちらは `yield` がブロックの引数を出し入れする形）。 -/
theorem enumr_aseq_map_blk1 {ms : Methods} {k a w : Nat} {fs : List (String × Value)} {r : Value}
    {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap} {g : Value → Value} (z : String) (body : St → Outcome Value)
    (hms : NoDef ms "Enumerator#map&") (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&")
    (ha : a < h.length) (hwl : w < h.length)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel)
    (hbody : ∀ v ∈ stepVals a' b x s, ∀ (s0 : St), List.lookup z s0.env = some v → body s0 = (.ok (g v), s0))
    (st : St) (hst : st.heap = h) {E : Env} {F : List Env} (hF : st.frames = E :: F) (hz : List.lookup z E = none) :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some (yieldBlkO [z] [z] body) } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ (∃ E', s'.frames = E' :: F ∧ ∀ y, List.lookup y E' = List.lookup y E) ∧
      arrGet s'.heap h.length = some ((stepVals a' b x s).map g) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := chunkYieldsW_of_packStopsW (enumr_aseq_packW (W := (· = h.length)) (k := k) hms0 hms1 (by omega) (by omega)
    (fieldsGet_append_list hf [.arr []]) hrecv hmeth (arrGet_append_list hw [.arr []]) hr hs hfuel)
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, hJ⟩ := enumr_map_yieldsW hms (ValsOther.of_meth hf hmeth) hpack (yieldBlkO [z] [z] body) st
    (fun i vs t => vs = ((stepVals a' b x s).take i).map g ∧ t.out = st.out ∧
      ∃ E', t.frames = E' :: F ∧ ∀ y, List.lookup y E' = List.lookup y E) hst
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) ⟨rfl, rfl, E, hF, fun _ => rfl⟩
    (fun i hi vs t v ⟨hJ, ho, E', hF', hE'⟩ _ _ hv => by
      obtain ⟨hi', rfl⟩ := hv
      have hz' : List.lookup z E' = none := by rw [hE']; exact hz
      obtain ⟨E'', hy, hE''⟩ := yieldBlk1_pure z (v := (stepVals a' b x s)[i]) hF' hz'
        (hbody _ (List.getElem_mem hi') _ (lookup_set_self _ _ _))
      refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ?_, ho, E'', rfl, fun y => by rw [hE'', hE']⟩
      rw [hJ, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append]; rfl)
  refine ⟨s', hrun, he, hJ.2.1, hJ.2.2, ?_, hu⟩
  rw [hva, hJ.1, List.take_of_length_le (Nat.le_refl _)]

end SpinelSem
