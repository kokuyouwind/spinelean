import SpinelSem.UniqEnumLemmas

/-!
# ブロックなしの Range・include Enumerable の `uniq`（段階93）

Range とユーザー定義の `include Enumerable` のクラスの `uniq`（ブロックなし）は、Enumerable#uniq の本体（`enumUniqE`）を
ブロックなしで呼ぶ。`each` に渡す本体のブロック（`uniqBodyE`）は、要素そのものを作業用の Hash のキーにする。
ブロックつきの形（UniqEnumLemmas.lean）と違い、ローカル変数にブロックの印（`blockMarker`）がない。
-/

namespace SpinelSem

/-- ブロックなしの `uniq` の繰り返しの途中の状態（`UniqInv` のブロックの印がない形）。 -/
def UniqInvN (L : Nat) (U : List Value) (s : St) : Prop :=
  s.heap[L]? = some (.hash (U.map (fun y => (y, .bool true))) .nil 0) ∧
  s.heap[L + 1]? = some (.arr U) ∧
  List.lookup "%r" s.env = some (.ref "Array" (L + 1)) ∧
  List.lookup "%s" s.env = some (.ref "Hash" L) ∧ List.lookup blockMarker s.env = none ∧
  List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none

/-- ブロックなしの `uniq` の本体のブロックの1回: 要素 `x` を作業用の Hash（番地 `L`）で引き、`eql?` ではじめて出たなら Hash と結果の
配列（番地 `L + 1`）に足す。ヒープの書き換えは番地 `L`・`L + 1` だけで、`P` はそれとローカル変数の書き換えで変わらないものにする。 -/
theorem uniq_nb_step {call : Callee} {c : Ctx} {L : Nat} (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPs : ∀ s j o, P s → (j = L ∨ j = L + 1) → P { s with heap := s.heap.set j o })
    {U : List Value} {x : Value} {s : St} (hI : UniqInvN L U s)
    (hin : hashKeyIn (U.map (fun y => (y, .bool true))) x = true) (hP : P s) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call uniqBodyE)).run [x] c s = (.ok v, s2) ∧
      UniqInvN L (if keyNorm x ∈ U.map keyNorm then U else U ++ [x]) s2 ∧ P s2 := by
  obtain ⟨hL0, hL1, hr, hS, hm, hx, hy, hc'⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = none := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [uniqBodyE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumS, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self]
  have hS2 : List.lookup "%s" ((s.env.set "%x" x).set "%y" x) = some (.ref "Hash" L) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
  have hr2 : List.lookup "%r" ((s.env.set "%x" x).set "%y" x) = some (.ref "Array" (L + 1)) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet s.heap L = some (U.map (fun y => (y, .bool true)), .nil, 0) := by
    simp [hashGet, hL0]
  simp [bindO, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hhg, hin, hS2]
  have hx2 : List.lookup "%x" ((s.env.set "%x" x).set "%y" x) = some x := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  have hy2 : List.lookup "%y" ((s.env.set "%x" x).set "%y" x) = some x := lookup_set_self _ _ _
  have hm' : List.lookup "%block" s.env = none := hm
  have hlk : hashLookup (U.map (fun y => (y, Value.bool true))) x =
      if keyNorm x ∈ U.map keyNorm then some (.bool true) else none := hashLookup_map_pair _ _ _
  simp only [hlk, hy2, hin, Option.getD_some]
  by_cases hmem : keyNorm x ∈ U.map keyNorm
  · have hmem' := hmem
    simp only [List.mem_map] at hmem'
    simp only [hmem, hmem', ite_true]
    simp [handleO, excO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨hL0, hL1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hPe _ _ hP⟩
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]
  · have hmem' := hmem
    simp only [List.mem_map] at hmem'
    simp only [hmem, hmem', ite_false]
    have hins : hashInsert (U.map (fun y => (y, Value.bool true))) x (.bool true) =
        ((U ++ [x]).map (fun y => (y, Value.bool true))) := by
      simp [hashInsert, hlk, hmem]
    have harr : ∀ o, arrGet (s.heap.set L o) (L + 1) = some U := by
      intro o; simp [arrGet, hL1]
    simp [hx2, hins, St.setHeap, hr2, arraySendO, harr, handleO, excO]
    have hlt : L + 1 < s.heap.length := by
      rcases Nat.lt_or_ge (L + 1) s.heap.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hL1; cases hL1
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hPe _ _ (hPs _ _ _ (hPs _ _ _ hP (.inl rfl)) (.inr rfl))⟩
    · have hlt0 : L < s.heap.length := by omega
      simp [hlt0]
    · simp [hlt]
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]

theorem builtinEnumTarget_rangeUniqNB :
    builtinEnumTarget? "Range#uniq" = some (enumMethod "Range" "uniq" [] [] enumUniqE, false) := by
  with_unfolding_all rfl

/-- 番地 `L` 以降だけを書き換えても、`L` より前の番地は変わらない（`HeapUpd` の形）。 -/
theorem HeapUpd.set_ge {W : Nat → Prop} {H0 H : Heap} {j : Nat} (o : HeapObj) (hj : H0.length ≤ j) (h : HeapUpd W H0 H) :
    HeapUpd W H0 (H.set j o) :=
  ⟨by simpa using h.1, fun q hq hw => by rw [List.getElem?_set_ne (by omega)]; exact h.2 q hq hw⟩

/-- 要素のキーがどれも違うなら、`uniqByL` は元の列のまま。 -/
theorem uniqByL_of_nodup {α β : Type} [DecidableEq β] {f : α → β} {xs : List α} (h : (xs.map f).Nodup) :
    uniqByL f xs = xs := by
  induction xs using listSnocInd with
  | nil => rfl
  | snoc l x ih =>
    rw [List.map_append, List.nodup_append] at h
    rw [uniqByL_snoc, ih h.1]
    have : f x ∉ l.map f := fun hm => h.2.2 _ hm _ (by simp) rfl
    simp [this]

/-- **組み込みの Range の `uniq`（ブロックなし、段階93）**: Integer の Range の値 `rangeVals lo up x` はどれも違うので、`uniq` は
値をそのまま並べた新しい配列（番地 `st.heap.length + 1`）を返す。出力は変えず、ヒープは末尾が伸びる（作業用の Hash と結果の配列）だけ。
Array と違い、値が1つ以下でも Enumerable#uniq の本体を通る。前提は、範囲の長さが繰り返しの上限より小さいこと。 -/
theorem range_uniq_call {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#uniq") (hfuel : rangeLen lo up x < c.fuel) :
    ∃ t, table ms (k + 1) (methodKey "Range" "uniq") [.range lo up x] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) (st.heap.length + 1) = some (rangeVals lo up x) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeUniqNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.hasProcRet, Expr.hasProcRetList]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_range]
  simp only [uniqBodyE_hasProcRet]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) uniqBodyE)).run ws c s) = BK
  let xs := rangeVals lo up x
  let L := st.heap.length
  let U : Nat → List Value := fun i => uniqByL keyNorm (xs.take i)
  let P : St → Prop := fun s => s.out = st.out ∧ s.frames = st.frames ∧ HeapUpd (fun _ => False) st.heap s.heap
  let I : Nat → St → Prop := fun i s => UniqInvN L (U i) s ∧ P s
  have hstep : ∀ i (hi : i < xs.length) s, I i s →
      (∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', BK [xs[i]] s = (.error e, s') ∧ False) := by
    intro i hi s ⟨hI, hP⟩
    subst hBK
    left
    have hxi : ∃ n : Int, xs[i] = .int n := ⟨_, rangeVals_getElem _ _ _ _ hi⟩
    obtain ⟨n, hn⟩ := hxi
    have hin : hashKeyIn ((U i).map (fun y => (y, .bool true))) xs[i] = true := by
      rw [hn]; rfl
    obtain ⟨v, s2, h, hI2, hP2⟩ := uniq_nb_step (call := table ms k) (c := c) (L := L) P
      (fun s e h => h) (fun s j o ⟨h1, h2, h3⟩ hj => ⟨h1, h2, HeapUpd.set_ge o (by rcases hj with rfl | rfl <;> omega) h3⟩)
      hI hin hP
    refine ⟨v, s2, h, ?_, hP2⟩
    have hU : U (i + 1) = if keyNorm xs[i] ∈ (U i).map keyNorm then U i else U i ++ [xs[i]] := by
      simp only [U]; rw [take_succ_snoc hi, uniqByL_snoc]
    rwa [hU]
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("self", Value.range lo up x)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
    ⟨⟨by simp [U, uniqByL, uniqByAcc, L], by simp [U, uniqByL, uniqByAcc, L], rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, HeapUpd.append _ _ _⟩
  rcases each_range_stops' (mode := c.mode) rfl I (fun _ _ => False) hstep (by simpa [xs] using hfuel) h0 with
    ⟨s', h, ⟨⟨-, hL1, hr, -⟩, ho, hf, hu⟩⟩ | ⟨_, _, _, hf⟩
  · simp only [E0, L] at h
    rw [h]
    obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hu
    refine ⟨t, ?_, ?_⟩
    · simp [bindO, hr, L, ← ht]; exact ho
    · rw [← ht]
      have hUn : U xs.length = xs := by
        simp only [U]; rw [List.take_of_length_le (Nat.le_refl _)]
        apply uniqByL_of_nodup
        simp only [xs, rangeVals, List.map_map]
        exact List.Pairwise.map _ (fun i j hij h => hij (by simp [keyNorm] at h; omega)) List.nodup_range
      simp [arrGet, hL1, L]; simpa [xs] using hUn
  · exact hf.elim

/-- 前から `i` 個の `uniqByL keyNorm` のキーの Hash で、`xs[i]` を引いてよい（NaN は列の中に多くても1つ）。 -/
theorem uniq_hin_nb {xs : List Value} (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1) {i : Nat}
    (hi : i < xs.length) :
    hashKeyIn ((uniqByL keyNorm (xs.take i)).map (fun y => (y, .bool true))) xs[i] = true := by
  simp only [hashKeyIn, hkey _ (List.getElem_mem hi), Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp]
  intro hn
  have hb := nan_before_none hnan hi hn
  simp only [hasNaNKey, List.any_eq_false, List.mem_map]
  rintro _ ⟨y, hy, rfl⟩
  simpa using hb y ((uniqByL_sublist keyNorm _).subset hy)

/-- **`include Enumerable` のクラスの `uniq`（ブロックなし、受け手を読み直す `each`、段階93）**: クラス `C` の `each` が、受け手を
読み直しながら要素 `xs` を順に渡す（`EachYieldsMW`）とし、`uniq` を呼ぶ前のヒープの末尾を伸ばしただけのヒープでは各回の条件
`Cur i` と終わりの条件 `Fin` が成り立つとする（`uniq` の本体が書くのは、新しく作る作業用の Hash と結果の配列だけ）。要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で、NaN が多くても1つなら、
`uniq` は前から見て `eql?` ではじめて出た要素だけを残した列 `uniqByL keyNorm xs` の新しい配列（番地 `st.heap.length + 1`）を返す。
出力とローカル変数は変えず、ヒープは末尾が伸びるだけ。 -/
theorem enum_uniq_mw_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St} {Cur : Nat → Heap → Prop} {Fin : Heap → Prop}
    (hf : ms.find? (methodKey C "uniq") = some (enumMethod C "uniq" [] [] enumUniqE))
    (he : EachYieldsMW ms k C (.obj C fs) xs Cur Fin c)
    (hcur : ∀ i (_ : i < xs.length) h, HeapUpd (fun _ => False) st.heap h → Cur i h)
    (hfin : ∀ h, HeapUpd (fun _ => False) st.heap h → Fin h)
    (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1) :
    ∃ t, table ms (k + 2) (methodKey C "uniq") [.obj C fs] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) (st.heap.length + 1) = some (uniqByL keyNorm xs) := by
  rw [table_succ]
  simp only [invokeO, hf]
  simp [enumUniqE_eq, enumMethod, invokeDefO, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.hasProcRet,
    Expr.hasProcRetList, uniqBodyE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_obj _ _ _ (by decide)]
  simp only [blockM]
  generalize hY : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) uniqBodyE c) = Y
  let L := st.heap.length
  let U : Nat → List Value := fun i => uniqByL keyNorm (xs.take i)
  let P : St → Prop := fun s => s.out = st.out ∧ s.frames = st.frames ∧ HeapUpd (fun _ => False) st.heap s.heap
  let I : Nat → St → Prop := fun i s => UniqInvN L (U i) s ∧ P s
  let J' : Nat → St → Prop := fun i s => ∃ E, s.frames = E :: st.frames ∧
    I i { env := E, out := s.out, heap := s.heap, frames := st.frames }
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("self", Value.obj C fs)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames }
  have h0 : I 0 S0 :=
    ⟨⟨by simp [S0, U, uniqByL, uniqByAcc, L], by simp [S0, U, uniqByL, uniqByAcc, L], rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, HeapUpd.append _ _ _⟩
  obtain ⟨r, s', hcall, -, E', hsF', ⟨-, hL1, hr, -⟩, ho, -, hu⟩ := he Y { S0 with frames := S0.env :: S0.frames } J'
    (fun i s e h => h) ⟨E0, rfl, h0⟩ (fun i hi s ⟨_, _, _, hP⟩ => hcur i hi s.heap hP.2.2)
      (fun s ⟨_, _, _, hP⟩ => hfin s.heap hP.2.2) (by
      intro i hi s ⟨E, hsF, hI, hP⟩
      subst hY
      obtain ⟨v, s2, h, hI2, hP2⟩ := uniq_nb_step (call := table ms (k + 1)) (c := c) (L := L) P
        (fun s e h => h) (fun s j o ⟨h1, h2, h3⟩ hj => ⟨h1, h2, HeapUpd.set_ge o (by rcases hj with rfl | rfl <;> omega) h3⟩)
        hI (uniq_hin_nb hkey hnan hi) hP
      have hF2 : s2.frames = st.frames := hP2.2.1
      refine ⟨v, { s2 with env := s.env, frames := s2.env :: s2.frames }, yieldBlkO_of_blockO hsF h, rfl,
        s2.env, by rw [hF2], ?_⟩
      have hU : U (i + 1) = if keyNorm xs[i] ∈ (U i).map keyNorm then U i else U i ++ [xs[i]] := by
        simp only [U]; rw [take_succ_snoc hi, uniqByL_snoc]
      obtain ⟨e2, o2, h2, f2⟩ := s2
      simp only at hF2; subst hF2
      refine ⟨?_, hP2⟩
      show UniqInvN L (U (i + 1)) _
      rw [hU]; exact hI2)
  have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
  rw [← hcb, callBlockO_ok hcall hsF']
  obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hu
  refine ⟨t, ?_, ?_⟩
  · simp [bindO, hr, L, ← ht]; exact ho
  · rw [← ht]
    have hUn : U xs.length = uniqByL keyNorm xs := by
      simp only [U]; rw [List.take_of_length_le (Nat.le_refl _)]
    simp [arrGet, hL1, L, hUn]

/-- **`include Enumerable` のクラスの `uniq`（ブロックなし、段階93）**: クラス `C` の `each` が、ブロックが状態を変えてもよい形で
要素 `xs` を順に渡す（`EachYieldsW`）とする。要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で、NaN が多くても1つなら、
`uniq` は前から見て `eql?` ではじめて出た要素だけを残した列 `uniqByL keyNorm xs` の新しい配列（番地 `st.heap.length + 1`）を返す。
出力とローカル変数は変えず、ヒープは末尾が伸びるだけ。`enum_uniq_mw_call` の系。 -/
theorem enum_uniq_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx}
    {st : St}
    (hf : ms.find? (methodKey C "uniq") = some (enumMethod C "uniq" [] [] enumUniqE))
    (he : EachYieldsW ms k C (.obj C fs) xs c)
    (hkey : ∀ v ∈ xs, hashKeyLike v = true) (hnan : xs.countP isNaNKey ≤ 1) :
    ∃ t, table ms (k + 2) (methodKey C "uniq") [.obj C fs] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) (st.heap.length + 1) = some (uniqByL keyNorm xs) :=
  enum_uniq_mw_call hf (eachYieldsMW_of_eachYieldsW he (fun _ _ => True) (fun _ => True)) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) hkey hnan

theorem enumUniqE_assocEach_hasProcRet : enumUniqE.assocEach.hasProcRet = false := rfl

theorem builtinEnumTarget_hashUniqNB :
    builtinEnumTarget? "Hash#uniq" =
      some ({ enumMethod "Hash" "uniq" [] [] hashUniqE with body := (enumMethod "Hash" "uniq" [] [] hashUniqE).body.assocEach },
        false) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `uniq`（ブロックなし、段階93）**: Hash（番地 `a`、組 `es`）について、`uniq` は組ごとの新しい配列
`[k, v]`（番地の列 `ps`）を順に並べた新しい配列（番地 `st.heap.length`）を返す（組のキーはどれも `eql?` で違うので、組の配列も
どれも違い、`to_a` と同じ結果）。出力は変えず、ヒープは末尾が伸びるだけ（Hash の `each` の数も元に戻る）。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem hash_uniq_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Hash#uniq") (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel) :
    ∃ t ps, table ms (k + 1) (methodKey "Hash" "uniq") [.ref "Hash" a] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ t }) ∧
      PairsAt (st.heap ++ t) ps es ∧ arrGet (st.heap ++ t) st.heap.length = some (ps.map (.ref "Array")) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashUniqNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [hashUniqE, enumToAE, enumMethod, withHomeO, catchRetO, enumEachE, Expr.assocEach, enumPushE,
    Expr.hasProcRet, Expr.hasProcRetList, enumUniqE_assocEach_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    blockMarker, arrLit, allocO, enumR, blockGivenM_run]
  rw [sendBlock_hash]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (do
      let r ← var "%r"
      let xs ← denoteArgs (table ms k) [Expr.var enumX]
      dispatch (table ms k) r "<<" xs)).run ws c s) = BK
  let L := st.heap.length
  let I : Nat → St → Prop := fun i s => ∃ ps, PairsAt s.heap ps (es.take i) ∧ (∀ p ∈ ps, L + 1 ≤ p) ∧
    arrGet s.heap L = some (ps.map (.ref "Array")) ∧ List.lookup "%r" s.env = some (.ref "Array" L) ∧
    s.out = st.out ∧ s.frames = st.frames ∧ s.heap[a]? = some (.hash es d (n + 1)) ∧
    HeapUpd (fun j => j = a) st.heap s.heap
  have hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        False) := by
    intro i hi s ⟨ps, hps, hpL, hr, hrv, ho, hf, hsa, hu⟩
    subst hBK
    left
    have hLs : L < s.heap.length := arrGet_lt hr
    have hrx : List.lookup "%r" (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.ref "Array" L) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hrv
    have hr1 : arrGet (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]) L = some (ps.map (.ref "Array")) :=
      arrGet_append_list hr _
    simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote, var,
      env_lookup_eq, lookup_set_self, hrx, dispatch, dispatchO, arraySendO, hr1, handleO, excO, St.setHeap]
    have hPL : L ≠ s.heap.length := by omega
    have hlt2 : L < (s.heap ++ [HeapObj.arr [es[i].1, es[i].2]]).length := by simp; omega
    refine ⟨_, _, ⟨rfl, rfl⟩, ps ++ [s.heap.length], ?_, ?_, ?_, ?_, ho, hf, ?_, ?_⟩
    · rw [take_succ_snoc hi]
      refine PairsAt.snoc ?_ (PairsAt.mono_mem (fun p hpm ys hy => ?_) hps)
      · simp only [arrGet]; rw [List.getElem?_set_ne hPL]; simp
      · have hp : p < s.heap.length := arrGet_lt hy
        have := hpL p hpm
        simp only [arrGet] at hy ⊢
        rw [List.getElem?_set_ne (show L ≠ p by omega), List.getElem?_append_left hp]; exact hy
    · intro p hp; simp at hp; rcases hp with hp | rfl
      · exact hpL p hp
      · omega
    · simp [arrGet, List.getElem?_set_self hlt2]
    · simp only; rw [restoreVars_lookup_notin _ (by decide), hrx]
    · have hal : a < s.heap.length := (List.getElem?_eq_some_iff.1 hsa).1
      simp only; rw [List.getElem?_set_ne (show L ≠ a by omega), List.getElem?_append_left hal]; exact hsa
    · exact HeapUpd.set_ge _ (Nat.le_refl _) (hu.trans (HeapUpd.append _ _ _))
  let E0 : Env := [("%r", Value.ref "Array" L), ("self", Value.ref "Hash" a)]
  have hA0 : (st.heap ++ [HeapObj.arr []])[a]? = some (.hash es d n) := by rw [List.getElem?_append_left hlt]; exact hA
  have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames }) := by
    simp only [hashIterSet, hA0, St.setHeap]
    refine ⟨[], trivial, by simp, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [arrGet, L]; rw [List.getElem?_set_ne (show a ≠ st.heap.length by omega)]; simp
    · simp [List.getElem?_set_self (show a < (st.heap ++ [HeapObj.arr []]).length by simp; omega)]
    · exact (HeapUpd.append _ _ _).trans (HeapUpd.set (W := fun j => j = a) (q := a) rfl _)
  rcases each_assoc_stops (mode := c.mode) (d := d) (m := n) I (fun _ _ => False) (st := { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames })
    (by simp [hashGet, hA0]) (fun i s ⟨_, _, _, _, _, _, _, hsa, _⟩ => by simp [hashGet, hsa]) hstep hfuel h0 with
    ⟨s', h, ⟨ps, hps, hpL, hr, hrv, ho, hf, hsa, hu⟩⟩ | ⟨_, _, _, hf⟩
  · simp only [E0, L] at h
    rw [h]
    have hsa' : s'.heap[a]? = some (.hash es d (n + 1)) := hsa
    have hlta : a < s'.heap.length := (List.getElem?_eq_some_iff.1 hsa').1
    have hH : HeapUpd (fun _ => False) st.heap (s'.heap.set a (.hash es d n)) := by
      refine ⟨by simpa using hu.1, fun j hj _ => ?_⟩
      by_cases hja : j = a
      · subst hja; rw [List.getElem?_set_self hlta, hA]
      · rw [List.getElem?_set_ne (Ne.symm hja)]; exact hu.2 j hj hja
    obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hH
    have hL : L < st.heap.length + 1 := by omega
    refine ⟨t, ?_, ps, ?_, ?_⟩
    · simp [bindO, hashIterSet, hsa', St.setHeap, hrv, ← ht, ho, hf]; rfl
    · rw [← ht]
      rw [List.take_of_length_le (Nat.le_refl _)] at hps
      refine PairsAt.mono_mem (fun p hp ys hy => ?_) hps
      have := hpL p hp
      simp only [arrGet] at hy ⊢
      rw [List.getElem?_set_ne (show a ≠ p by omega)]; exact hy
    · rw [← ht]
      simp only [arrGet] at hr ⊢
      rw [List.getElem?_set_ne (show a ≠ L by omega)]; exact hr
  · exact hf.elim

end SpinelSem

namespace SpinelSem

/-- **配列のインスタンス変数に `each` を任せる `each` の高階の仕様（段階93）**: クラス `C` の `each` が
`def each; @iv.each { |x| yield x }; end` の形で、値オブジェクト `.obj C fs` の `@iv` が配列（番地 `pa`）を指すなら、`each` は
受け手を読み直しながら（ブロックが配列を書き換えてもよい）要素 `xs` を順に渡す（`EachYieldsMW`。`i` 回目の前に配列の `i` 番目が
`xs[i]`、最後に配列の長さが `xs.length` 以下）。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem each_ivar_arr_yieldsMW {ms : Methods} {k : Nat} {C iv x : String} {m : MethodDef} {fs : List (String × Value)}
    {pa : Nat} {xs : List Value} {c : Ctx}
    (hn : ms.find? (blockName (methodKey C "each")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "each")) = some (methodKey C "each"))
    (hf : ms.find? (methodKey C "each") = some m) (hp : m.params = [selfKey])
    (hb : m.body = .sendBlock (.ivar iv) "each" [] [x] [x] (.yield [.var x])) (hx : x ≠ blockMarker)
    (hiv : Env.lookup fs iv = .ref "Array" pa) (hfuel : xs.length < c.fuel) :
    EachYieldsMW ms k C (.obj C fs) xs
      (fun i h => ∃ zs, arrGet h pa = some zs ∧ zs[i]? = xs[i]?)
      (fun h => ∃ zs, arrGet h pa = some zs ∧ zs.length ≤ xs.length) c := by
  intro y st J hJ h0 hcur hfin hy
  have hcb : ({ c with blk := some y } : Ctx).blk = some y := rfl
  let S0 : St := { st with env := (blockMarker, .bool true) :: m.params.zip [Value.obj C fs] }
  have hcf : curFields S0.env = some fs := by simp [S0, hp, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hfb : enumFallback "Array" "each" true = false := by decide
  have hbody : ∃ s', denote (table ms k) m.body { c with blk := some y } S0 = (.ok (.ref "Array" pa), s') ∧
      J xs.length s' := by
    rw [hb]
    simp only [denote_unfold]
    simp only [RubyM.bind_run, ivar_run_of (st := S0) iv hcf, bindO_ok, hiv]
    simp only [sendBlock, blockDispatchO, hfb]
    simp
    let I : Nat → St → Prop := fun i s => J i s ∧ List.lookup blockMarker s.env = some (.bool true)
    rcases each_arr_mut (mode := c.mode) (N := xs.length) (b := pa) (bound := c.fuel)
      (blk := fun ws s => (blockM [x] [x] (do yieldM [← var x])).run ws { c with blk := some y } s) (st := S0) I
      (fun _ _ => False)
      (by
        intro i hi s ⟨hJi, hm⟩
        obtain ⟨zs, hz, hzi⟩ := hcur i hi s hJi
        refine ⟨zs, xs[i], hz, by rw [hzi, List.getElem?_eq_getElem hi], .inl ?_⟩
        have hm' : List.lookup blockMarker (bindParams s.env [x] [xs[i]]) = some (.bool true) := by
          simp only [bindParams]; rw [lookup_set_ne _ _ (Ne.symm hx), hm]
        obtain ⟨v', s', hy', he, hJ'⟩ := hy i hi _ (hJ i s (bindParams s.env [x] [xs[i]]) hJi)
        refine ⟨v', { s' with env := restoreVars s.env [x] s'.env }, ?_, hJ _ _ _ hJ', ?_⟩
        · simp only [Block.run, blockM, blockO]
          have hxv : (bindParams s.env [x] [xs[i]]).lookup x = xs[i] := by
            simp only [bindParams]; exact Env.lookup_of_lookup (lookup_set_self _ _ _)
          simp only [List.length_singleton, Nat.le_refl, and_self, true_or, ite_true, RubyM.bind_run, var_run, bindO_ok,
            hxv]
          rw [yieldM_run (st := { s with env := bindParams s.env [x] [xs[i]] }) hcb hm', hy']
          simp [handleO, excO]
        · simp only; rw [restoreVars_lookup_notin _ (by simpa using Ne.symm hx), he]; exact hm')
      (fun s ⟨hJi, _⟩ => hfin s hJi) hfuel ⟨hJ 0 st _ h0, by simp [S0, List.lookup]⟩ with ⟨s', h, hI⟩ | ⟨_, _, _, hf⟩
    · exact ⟨s', h, hI.1⟩
    · exact hf.elim
  obtain ⟨s', hbody, hJ'⟩ := hbody
  exact ⟨_, { s' with env := st.env }, table_block_call hn ht hf (by simp [hp]) hbody, rfl, hJ _ _ _ hJ'⟩

end SpinelSem
