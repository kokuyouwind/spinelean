import SpinelSem.ShiftUniqLemmas
import SpinelSem.RangeHashFindLemmas
import SpinelSem.EnumMoreLemmas

/-!
# 段階91: 状態を変えるブロックを渡す Range・Hash・include Enumerable の `uniq`

ブロックが状態を変えてよい `each` の約束 `EachYieldsW` から、組み込みの Range・Hash と include Enumerable のクラスの
`uniq { ... }` の一般の仕様を示す。段階92 でブロックが受け手を書き換える形（`hash_uniq_blk_end`・`EachYieldsMW`）を足した。
-/

namespace SpinelSem

theorem builtinEnumTarget_rangeUniq :
    builtinEnumTarget? "Range#uniq&" = some (enumMethod "Range" "uniq" [] [] enumUniqE, true) := by
  with_unfolding_all rfl

/-- **組み込みの Range の `uniq`（状態を変えるブロック、段階91）**: Range の値 `xs = rangeVals lo up x` について、ブロックが
`i` 番目の値を受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、不変条件 `J i` を
`J (i + 1)` に進めるなら、`uniq { ... }` はキーがはじめて出た位置の値だけを残した列 `uniqKeysL xs (ks.map keyNorm)` の新しい配列を
返し、`J xs.length` が成り立つ。Array と違い、値が1つ以下でもブロックを呼ぶ（Enumerable#uniq の本体）。ブロックは呼び出し元の
変数（`frames`）・出力・ヒープの `W` の番地を書き換え、ヒープの末尾に足してよい。`J` は、ローカル変数（`env`）、ヒープの末尾に
足すこと、作業用の Hash と結果の配列の番地（`st.heap.length` とその次）の書き換えで変わらないものにする。 -/
theorem range_uniq_blk_inv {ms : Methods} {k : Nat} {lo up : Int} {x : Bool} {xs ks : List Value} {c : Ctx} {st : St}
    {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Range#uniq&") (hc : c.blk = some ub) (hxs : rangeVals lo up x = xs) (hfuel : xs.length < c.fuel)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 1) (blockName (methodKey "Range" "uniq")) [.range lo up x] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs (ks.map keyNorm)) ∧ J xs.length s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeUniq, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_range]
  simp only [uniqBodyE_hasProcRet]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) uniqBodyE)).run ws c s) = BK
  let L := st.heap.length
  let U : Nat → List (Value × Value) := fun i => uniqByL (keyNorm ∘ Prod.snd) ((xs.zip ks).take i)
  let I : Nat → St → Prop := fun i s => UniqInv L (U i) s ∧ HeapUpd W st.heap s.heap ∧ J i s
  have hstep : ∀ i (hi : i < xs.length) s, I i s →
      (∃ v s', BK [xs[i]] s = (.ok v, s') ∧ I (i + 1) s') ∨ (∃ e s', BK [xs[i]] s = (.error e, s') ∧ False) := by
    intro i hi s ⟨hI, hu, hJ⟩
    subst hBK
    left
    obtain ⟨s1, hrun, henv, hu1, hJ1⟩ := hblk i hi { s with env := s.env.set "%x" xs[i] } (hJe _ _ _ hJ) hu
    have hik : i < ks.length := by omega
    obtain ⟨v, s2, h, hI2, hu2, hJ2⟩ := uniq_blk_step (call := table ms k) hc (L := L) (Nat.le_refl _) hW (J (i + 1))
      (hJe _) (hJs _) hI hu (uniq_hin hkey hnan hik (by simp [List.map_snd_zip, hlen])) hrun henv hu1 hJ1
    refine ⟨v, s2, h, ?_, hu2, hJ2⟩
    rwa [show U (i + 1) = _ from uniqByL_take_succ hi hik]
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.range lo up x)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames } :=
    ⟨⟨by simp [U, uniqByL, uniqByAcc, L], by simp [U, uniqByL, uniqByAcc, L], rfl, rfl, rfl, rfl, rfl, rfl⟩,
      HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  rcases each_range_stops' (mode := c.mode) hxs I (fun _ _ => False) hstep (by omega) h0 with
    ⟨s', h, ⟨⟨-, hL1, hr, -⟩, hu, hJ⟩⟩ | ⟨_, _, _, hf⟩
  · simp only [E0, L] at h
    rw [h]
    have hUn : U xs.length = uniqByL (keyNorm ∘ Prod.snd) (xs.zip ks) := by
      simp only [U]; rw [List.take_of_length_le (by simp; omega)]
    refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := s'.frames }, by simp [bindO, hr, L], rfl, hu, ?_,
      hJe _ _ _ hJ⟩
    simp [arrGet, hL1, hUn, uniqKeysL_eq, L]
  · exact hf.elim


theorem UniqInv.append {L : Nat} {U : List (Value × Value)} {s : St} (h : UniqInv L U s) (t : Heap) :
    UniqInv L U { s with heap := s.heap ++ t } := by
  obtain ⟨h0, h1, hr⟩ := h
  have hlt : L + 1 < s.heap.length := by
    rcases Nat.lt_or_ge (L + 1) s.heap.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  exact ⟨by rw [List.getElem?_append_left (by omega)]; exact h0, by rw [List.getElem?_append_left hlt]; exact h1, hr⟩

theorem map_snd_zip_take {α β : Type} : ∀ (l : List α) (ks : List β), (l.zip ks).map Prod.snd = ks.take l.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l, _ :: ks => by simp [map_snd_zip_take l ks]

theorem zip_snoc_left {α β : Type} : ∀ (l : List α) (a : α) (ks : List β) (h : l.length < ks.length),
    (l ++ [a]).zip ks = l.zip ks ++ [(a, ks[l.length])]
  | [], _, _ :: _, _ => by simp
  | _ :: l, a, _ :: ks, h => by simp [zip_snoc_left l a ks (by simpa using h)]

theorem enumToAE_assocEach_hasProcRet : enumToAE.assocEach.hasProcRet = false := rfl

theorem builtinEnumTarget_hashUniq :
    builtinEnumTarget? "Hash#uniq&" =
      some ({ enumMethod "Hash" "uniq" [] [] hashUniqE with body := (enumMethod "Hash" "uniq" [] [] hashUniqE).body.assocEach }, true) := by
  with_unfolding_all rfl

/-- 組の配列の番地の列 `ps` が、ヒープ `h` で組の列 `es` を順に指す（`ps[i]` の配列が `[es[i].1, es[i].2]`）。 -/
def PairsAt (h : Heap) : List Nat → List (Value × Value) → Prop
  | [], [] => True
  | p :: ps, kv :: es => arrGet h p = some [kv.1, kv.2] ∧ PairsAt h ps es
  | _, _ => False

theorem PairsAt.length_eq {h : Heap} : ∀ {ps : List Nat} {es : List (Value × Value)}, PairsAt h ps es → ps.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hr⟩ => by simp [hr.length_eq]

theorem PairsAt.mono {h h' : Heap} (hq : ∀ p ys, arrGet h p = some ys → arrGet h' p = some ys) :
    ∀ {ps : List Nat} {es : List (Value × Value)}, PairsAt h ps es → PairsAt h' ps es
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨hq _ _ h1, hr.mono hq⟩

theorem PairsAt.mono_mem {h h' : Heap} : ∀ {ps : List Nat} {es : List (Value × Value)},
    (∀ p ∈ ps, ∀ ys, arrGet h p = some ys → arrGet h' p = some ys) → PairsAt h ps es → PairsAt h' ps es
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hq, ⟨h1, hr⟩ => ⟨hq _ (by simp) _ h1, PairsAt.mono_mem (fun p hp => hq p (by simp [hp])) hr⟩

theorem PairsAt.snoc {h : Heap} {p : Nat} {kv : Value × Value} (hp : arrGet h p = some [kv.1, kv.2]) :
    ∀ {ps : List Nat} {es : List (Value × Value)}, PairsAt h ps es → PairsAt h (ps ++ [p]) (es ++ [kv])
  | [], [], _ => ⟨hp, trivial⟩
  | _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨h1, hr.snoc hp⟩

/-- **組み込みの Hash の `uniq`（受け手も書き換えうるブロック・例外で止まりうる形、段階92）**: `hash_uniq_blk_mut_inv` の条件で、
ブロックが例外を起こしてもよい形。ある回でブロックが例外を起こし、そのときの状態で `Q` が成り立つなら、`uniq` も同じ例外で止まり、
Hash の `each` の数は元に戻る（そのあとは Hash に新しいキーを足せる）。ブロックが Hash に新しいキーを足すと、`each` の間なので
RuntimeError になる。`Q` は、ローカル変数（`env`）と `frames`、Hash `a` の `each` の数の書き換えで変わらないものにする。 -/
theorem hash_uniq_blk_end {ms : Methods} {k a : Nat} {es0 es : List (Value × Value)} {d : Value} {n : Nat}
    {ks : List Value} {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop} {Q : Error → St → Prop}
    (hms : NoDef ms "Hash#uniq&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es0, d, n))
    (hlen0 : es0.length = es.length) (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s es' m m', J i s → s.heap[a]? = some (.hash es' d m) → J i { s with heap := s.heap.set a (.hash es' d m') })
    (hQe : ∀ e s (E : Env) F, Q e s → Q e { s with env := E, frames := F })
    (hQc : ∀ e s es' m m', Q e s → s.heap[a]? = some (.hash es' d m) → Q e { s with heap := s.heap.set a (.hash es' d m') })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < es.length) s es' m, J i s → s.heap[a]? = some (.hash es' d m) → es'[i]? = some es[i])
    (hblk : ∀ i (hi : i < es.length) s p es', J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      s.heap[a]? = some (.hash es' d (n + 1)) → arrGet s.heap p = some [es[i].1, es[i].2] →
      (∃ s' es'', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ J (i + 1) s') ∨
      (∃ s' es'' cl msg r, ub [.ref "Array" p] s = (.error (.exc cl msg r), s') ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ Q (.exc cl msg r) s')) :
    (∃ s', table ms (k + 1) (blockName (methodKey "Hash" "uniq")) [.ref "Hash" a] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧
      (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ ∃ ps, PairsAt s'.heap ps es ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)) ∧ J es.length s') ∨
    (∃ e s', table ms (k + 1) (blockName (methodKey "Hash" "uniq")) [.ref "Hash" a] c st = (.error e, s') ∧
      HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧ (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ Q e s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashUniq, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [hashUniqE, enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.assocEach,
    Expr.hasProcRet, Expr.hasProcRetList, enumToAE_assocEach_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey,
    blockGivenM_run]
  rw [sendBlock_hash]
  simp only [uniqBodyE_hasProcRet]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) uniqBodyE)).run ws c s) = BK
  let L := st.heap.length
  let W' : Nat → Prop := fun j => W j ∨ j = a
  have hW' : ∀ j, W' j → j < L := fun j h => h.elim (fun h => hW j h) (fun h => h ▸ hlt)
  let UP : List Nat → List (Value × Value) := fun ps => uniqByL (keyNorm ∘ Prod.snd) ((ps.map (.ref "Array")).zip ks)
  let I : Nat → St → Prop := fun i s => ∃ ps es', PairsAt s.heap ps (es.take i) ∧ (∀ p ∈ ps, L + 2 ≤ p) ∧
    UniqInv L (UP ps) s ∧ HeapUpd W' st.heap s.heap ∧ s.heap[a]? = some (.hash es' d (n + 1)) ∧ J i s
  let Q' : Error → St → Prop := fun e s => (∃ cl msg r, e = .exc cl msg r) ∧ ∃ es', HeapUpd W' st.heap s.heap ∧
    s.heap[a]? = some (.hash es' d (n + 1)) ∧ Q e s
  have hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨ps, es', hps, hpL, hI, hu, hsa, hJ⟩
    subst hBK
    have hlen' : ps.length = i := by have := hps.length_eq; simp at this; omega
    have hL1 : L + 1 < s.heap.length := by
      have h1 := hI.2.1
      rcases Nat.lt_or_ge (L + 1) s.heap.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h1; cases h1
    let p := s.heap.length
    let sp : St := { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] }
    have hpp : arrGet sp.heap p = some [es[i].1, es[i].2] := arrGet_append_self _ _
    have hup : HeapUpd W' st.heap sp.heap := hu.trans (HeapUpd.append _ _ _)
    have hsa' : sp.heap[a]? = some (.hash es' d (n + 1)) := by
      simp only [sp]; rw [List.getElem?_append_left (by have := hu.1; omega)]; exact hsa
    rcases hblk i hi { sp with env := sp.env.set "%x" (.ref "Array" p) } p es'
      (hJe _ _ _ (hJa _ _ _ hJ)) hup hsa' hpp with ⟨s1, es'', hrun, henv, hu1, hsa1, hJ1⟩ | ⟨s1, es'', cl, msg, r, hrun, hu1, hsa1, hQ1⟩
    rotate_left
    · right
      obtain ⟨E, F, h⟩ := uniq_blk_step_exc (call := table ms k) hc (hI.append _) hrun
      exact ⟨_, _, h, ⟨cl, msg, r, rfl⟩, es'', hup.trans hu1, hsa1, hQe _ _ _ _ hQ1⟩
    left
    have hik : i < ks.length := by omega
    let P : St → Prop := fun s => J (i + 1) s ∧ PairsAt s.heap (ps ++ [p]) (es.take (i + 1)) ∧
      s.heap[a]? = some (.hash es'' d (n + 1))
    have hpL' : ∀ q ∈ ps ++ [p], L + 2 ≤ q := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hpL q hq
      · simp at hq; omega
    have hnW : ∀ q ∈ ps ++ [p], ¬ W' q := fun q hq hw => by have := hW' q hw; have := hpL' q hq; omega
    have hP1 : P s1 := by
      refine ⟨hJ1, ?_, hsa1⟩
      have hsp : PairsAt sp.heap (ps ++ [p]) (es.take (i + 1)) := by
        rw [take_succ_snoc hi]
        refine PairsAt.snoc hpp (hps.mono (fun q ys h => ?_))
        exact arrGet_append_left h
      exact hsp.mono_mem (fun q hq ys h => hu1.arrGet (hnW q hq) h)
    have hPs : ∀ s j o, P s → (j = L ∨ j = L + 1) → P { s with heap := s.heap.set j o } := by
      intro s j o ⟨hJ, hpa, hsa⟩ hj
      have hjL : L ≤ j := by omega
      refine ⟨hJs _ _ _ _ hJ hj, hpa.mono_mem (fun q hq ys h => ?_), ?_⟩
      · have := hpL' q hq
        simp only [arrGet] at h ⊢; rw [List.getElem?_set_ne (by omega)]; exact h
      · rw [List.getElem?_set_ne (by omega)]; exact hsa
    have hZ : ((ps.map (Value.ref "Array")).zip ks).map Prod.snd = ks.take i := by
      rw [map_snd_zip_take]; simp [hlen']
    obtain ⟨v, s2, h, hI2, hu2, hJ2, hpa2, hsa2⟩ := uniq_blk_step (call := table ms k) hc (H0 := st.heap) (L := L)
      (Nat.le_refl _) hW' P (fun s e ⟨h1, h2, h3⟩ => ⟨hJe _ _ _ h1, h2, h3⟩) hPs (hI.append _) hup (uniq_hin hkey hnan hik hZ) hrun henv
      hu1 hP1
    refine ⟨v, s2, h, ps ++ [p], es'', hpa2, hpL', ?_, hu2, hsa2, hJ2⟩
    have hU : UP (ps ++ [p]) = uniqStep (UP ps) (.ref "Array" p) ks[i] := by
      simp only [UP]
      have hk : ks[(ps.map (Value.ref "Array")).length]'(by simp; omega) = ks[i] := by congr 1; simp [hlen']
      rw [List.map_append, List.map_singleton, zip_snoc_left _ _ _ (by simp; omega), uniqByL_snoc, hk]
      rfl
    rw [hU]; exact hI2
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.ref "Hash" a)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames }
  have hA0 : S0.heap[a]? = some (.hash es0 d n) := by
    simp only [S0]; rw [List.getElem?_append_left hlt]; exact hA
  have hI0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hashIterSet_heap hA0]
    refine ⟨[], es0, by simp [PairsAt], by simp, ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨by simp [S0], fun q hq hw => ?_⟩, ?_,
      hJc _ _ _ _ _ (hJe _ _ _ (hJa _ _ _ hJ0)) hA0⟩
    · rw [List.getElem?_set_ne (by omega)]; simp [S0, UP, uniqByL, uniqByAcc, L]
    · rw [List.getElem?_set_ne (by omega)]; simp [S0, UP, uniqByL, uniqByAcc, L]
    · have : a ≠ q := fun h => hw (.inr h.symm)
      rw [List.getElem?_set_ne this]; simp only [S0]; rw [List.getElem?_append_left hq]
    · exact List.getElem?_set_self (by simp [S0]; omega)
  rcases each_assoc_mut (mode := c.mode) (st := S0) I Q' (hashGet_append_left ha) hlen0
    (fun i hi s hI => by
      obtain ⟨_, es', _, _, _, _, hsa, hJ⟩ := hI
      exact ⟨es', d, n + 1, by simp [hashGet, hsa], hcur i hi s es' (n + 1) hJ hsa⟩)
    hstep hfuel hI0 with
    ⟨s', h, ⟨ps, es', hps, hpL, ⟨-, hL1, hr, -⟩, hu, hsa, hJ⟩⟩ | ⟨e, s', h, ⟨cl, msg, r, rfl⟩, es', hu, hsa, hQ⟩
  · left
    simp only [S0, E0, L] at h
    rw [h, hashIterSet_heap hsa]
    simp only [Nat.add_sub_cancel]
    have hL1' : (s'.heap.set a (.hash es' d n))[L + 1]? = s'.heap[L + 1]? := List.getElem?_set_ne (by omega)
    refine ⟨{ env := st.env, out := s'.out, heap := s'.heap.set a (.hash es' d n), frames := s'.frames }, ?_⟩
    refine ⟨by simp [bindO, hr, L], rfl, ⟨by simpa using hu.1, fun q hq hw => ?_⟩,
      ⟨es', List.getElem?_set_self (by have := hu.1; omega)⟩, ps, ?_, ?_, hJe _ _ _ (hJc _ _ _ _ _ ?_ hsa)⟩
    · have hqa : q ≠ a := fun h => hw (.inr h)
      rw [List.getElem?_set_ne (Ne.symm hqa)]; exact hu.2 q hq hw
    · rw [List.take_of_length_le (Nat.le_refl _)] at hps
      refine hps.mono_mem (fun q hq ys h => ?_)
      have := hpL q hq
      simp only [arrGet] at h ⊢; rw [List.getElem?_set_ne (by omega)]; exact h
    · have hpl : ps.length = es.length := by have := hps.length_eq; simpa using this
      have hUn : UP ps = uniqByL (keyNorm ∘ Prod.snd) ((ps.map (Value.ref "Array")).zip ks) := rfl
      simp [arrGet, hL1', hL1, hUn, uniqKeysL_eq, L]
    · simpa [List.take_of_length_le] using hJ
  · right
    simp only [S0, E0, L] at h
    rw [h, hashIterSet_heap hsa]
    simp only [Nat.add_sub_cancel]
    refine ⟨_, _, by simp [bindO, brkResult], ⟨by simpa using hu.1, fun q hq hw => ?_⟩,
      ⟨es', List.getElem?_set_self (by have := hu.1; omega)⟩, hQc _ _ _ _ _ hQ hsa⟩
    have hqa : q ≠ a := fun h => hw (.inr h)
    rw [List.getElem?_set_ne (Ne.symm hqa)]; exact hu.2 q hq hw

/-- **組み込みの Hash の `uniq`（受け手も書き換えうるブロック、段階92）**: Hash（番地 `a`、はじめの組 `es0`）について、
`%each_assoc` が `i` 回目に読む組を `es[i]`（`es` は `es0` と同じ数）とする。CRuby の Hash の `each` は組の値を毎回読み直すので、
ブロックがまだ読んでいない組の値を書き換えると、書き換えた値を読む。`i` 回目の前（不変条件 `J i`）に Hash の `i` 番目の組が
`es[i]` で、ブロックが `i` 番目の組の新しい配列 `[k, v]`（番地 `p`）を受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。
NaN は列の中に多くても1つ）を返し、Hash の組の値だけを書き換えて（既定値と `each` の数は変えない）`J i` を `J (i + 1)` に
進めるなら、`uniq { ... }` は、組ごとに作った配列の番地の列 `ps`（`es` を順に指す）のうち、キーがはじめて出た位置のものだけを
残した列 `uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)` の新しい配列を返し、`J es.length` が成り立つ。終わったとき
Hash の `each` の数は元に戻る。ブロックは呼び出し元の変数（`frames`）・出力・ヒープの `W` の番地と Hash `a` を書き換え、
ヒープの末尾に足してよい。`J` は、ローカル変数（`env`）、ヒープの末尾に足すこと、作業用の Hash と結果の配列の番地
（`st.heap.length` とその次）の書き換え、Hash `a` の `each` の数の書き換えで変わらないものにする。
Hash を書き換えないなら `hash_uniq_blk_inv` になる。 -/
theorem hash_uniq_blk_mut_inv {ms : Methods} {k a : Nat} {es0 es : List (Value × Value)} {d : Value} {n : Nat}
    {ks : List Value} {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Hash#uniq&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es0, d, n))
    (hlen0 : es0.length = es.length) (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s es' m m', J i s → s.heap[a]? = some (.hash es' d m) → J i { s with heap := s.heap.set a (.hash es' d m') })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < es.length) s es' m, J i s → s.heap[a]? = some (.hash es' d m) → es'[i]? = some es[i])
    (hblk : ∀ i (hi : i < es.length) s p es', J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      s.heap[a]? = some (.hash es' d (n + 1)) → arrGet s.heap p = some [es[i].1, es[i].2] →
      ∃ s' es'', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 1) (blockName (methodKey "Hash" "uniq")) [.ref "Hash" a] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧
      (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ ∃ ps, PairsAt s'.heap ps es ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)) ∧ J es.length s' :=
  (hash_uniq_blk_end (Q := fun _ _ => False) hms hc ha hlen0 hfuel hlen hkey hnan hW hJe hJa hJs hJc (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h _ => h) hJ0 hcur (fun i hi s p es' hJ hu hsa hp => .inl (hblk i hi s p es' hJ hu hsa hp))).elim id
    (fun ⟨_, _, _, _, _, h⟩ => h.elim)

/-- **組み込みの Hash の `uniq`（状態を変えるブロック、段階91）**: Hash（番地 `a`、組 `es`）について、ブロックが `i` 番目の組の
新しい配列 `[k, v]`（番地 `p`）を受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、
不変条件 `J i` を `J (i + 1)` に進めるなら、`uniq { ... }` は、組ごとに作った配列の番地の列 `ps`（`es` を順に指す）のうち、キーが
はじめて出た位置のものだけを残した列 `uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)` の新しい配列を返し、`J es.length` が
成り立つ。Hash の Enumerable の本体は `each` の代わりに `%each_assoc` で組を渡し、その間は Hash の `each` の数を1つ増やしておく
（ブロックには増やした状態が見える。`W` に `a` を足した番地の外は変わっていない）。ブロックは呼び出し元の変数（`frames`）・出力・
ヒープの `W` の番地（Hash `a` と受け取った組の配列は除く）を書き換え、ヒープの末尾に足してよい。`J` は、ローカル変数（`env`）、
ヒープの末尾に足すこと、作業用の Hash と結果の配列の番地（`st.heap.length` とその次）の書き換え、Hash `a` の `each` の数の
書き換えで変わらないものにする。段階92 で `hash_uniq_blk_mut_inv` の系にした（主張は変えていない）。 -/
theorem hash_uniq_blk_inv {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {ks : List Value}
    {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Hash#uniq&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n))
    (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length ∧ j ≠ a)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s m, J i s → J i { s with heap := s.heap.set a (.hash es d m) })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < es.length) s p, J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      arrGet s.heap p = some [es[i].1, es[i].2] →
      ∃ s', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps, table ms (k + 1) (blockName (methodKey "Hash" "uniq")) [.ref "Hash" a] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧ PairsAt s'.heap ps es ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)) ∧ J es.length s' := by
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  have hnW : ¬ W a := fun h => (hW a h).2 rfl
  let J' : Nat → St → Prop := fun i s => J i s ∧ ∃ m, s.heap[a]? = some (.hash es d m)
  have hset : ∀ (s : St) (j : Nat) (o : HeapObj) (m : Nat), s.heap[a]? = some (.hash es d m) → j ≠ a →
      ({ s with heap := s.heap.set j o } : St).heap[a]? = some (.hash es d m) := by
    intro s j o m h hj; simp only; rw [List.getElem?_set_ne hj]; exact h
  obtain ⟨s', hcall, henv, hu, ⟨es', hsa⟩, ps, hps, hr, hJ, m, hm⟩ := hash_uniq_blk_mut_inv (es0 := es) (es := es) (W := W)
    (J := J') hms hc ha rfl hfuel hlen hkey hnan (fun j h => (hW j h).1)
    (fun i s e ⟨h1, m, h2⟩ => ⟨hJe _ _ _ h1, m, h2⟩)
    (fun i s t ⟨h1, m, h2⟩ => ⟨hJa _ _ _ h1, m, by simp only; rw [List.getElem?_append_left (by
      rcases Nat.lt_or_ge a s.heap.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h2; cases h2)]; exact h2⟩)
    (fun i s j o ⟨h1, m, h2⟩ hj => ⟨hJs _ _ _ _ h1 hj, m, hset s j o m h2 (by omega)⟩)
    (fun i s es' m m' ⟨h1, m0, h2⟩ h3 => by
      rw [h2] at h3; obtain rfl : es = es' := by injection h3 with h3; injection h3
      refine ⟨hJc _ _ _ h1, m', List.getElem?_set_self ?_⟩
      exact (List.getElem?_eq_some_iff.1 h2).1)
    ⟨hJ0, n, hA⟩
    (fun i hi s es' m ⟨_, m0, h2⟩ h3 => by
      rw [h2] at h3; obtain rfl : es = es' := by injection h3 with h3; injection h3
      exact List.getElem?_eq_getElem hi)
    (fun i hi s p es' ⟨hJ, m0, h2⟩ hu hsa hp => by
      obtain ⟨s', hrun, henv, hu', hJ'⟩ := hblk i hi s p hJ hu hp
      exact ⟨s', es', hrun, henv, hu'.mono (fun _ h => .inl h), hu'.getElem? hnW hsa, hJ', m0, hu'.getElem? hnW h2⟩)
  have hes : es' = es := by rw [hsa] at hm; injection hm with hm; injection hm
  subst hes
  refine ⟨s', ps, hcall, henv, ⟨hu.1, fun q hq hw => ?_⟩, hps, hr, hJ⟩
  by_cases hqa : q = a
  · subst hqa; rw [hsa, hA]
  · exact hu.2 q hq (fun h => h.elim hw hqa)

/-- `yield` で呼ばれる1引数のブロック（`yieldBlkO`）は、`frames` の先頭 `E` をローカル変数にして組み込みの繰り返しの形のブロック
（`blockO`）を走らせたものと同じ: 成功したら、ブロックの後のローカル変数を `frames` の先頭に戻す。 -/
theorem yieldBlkO_of_blockO {p : String} {ls : List String} {run : St → Outcome Value} {x : Value} {s : St} {E : Env}
    {F : List Env} (h : s.frames = E :: F) {v : Value} {s2 : St}
    (hr : blockO [p] ls run [x] { s with env := E, frames := F } = (.ok v, s2)) :
    yieldBlkO [p] ls run [x] s = (.ok v, { s2 with env := s.env, frames := s2.env :: s2.frames }) := by
  rw [yieldBlkO_cons h, yieldArgs_one]
  simp only [blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ite_true] at hr
  revert hr
  rcases hR : run { s with env := bindParams E [p] [x], frames := F } with ⟨r, s'⟩
  cases r with
  | ok w => intro hr; simp [handleO, excO, retToO] at hr ⊢; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | error e =>
    cases e <;> simp [handleO, excO, retToO]
    intro h1 h2; subst h1; subst h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`each` の高階の仕様（ブロックが状態を変えてよい形、段階91）**: クラス `C` の `each` を値 `v` について呼ぶと、要素 `xs` を
順に1回ずつブロックに渡す。ブロック `y` が、`i` 回目の要素で呼ばれるたびに不変条件 `J i` を `J (i + 1)` に進め、ローカル変数を
変えないなら、`each` は（何かの値を返して）`J xs.length` で終わり、ローカル変数を変えない。`EachYields`（段階44）と違い、ブロックは
ヒープ・出力・`frames` を書き換えてよい（`each` 自身はそれらを読まず書かない）。`EachYields` はこの系（`eachYields_of_eachYieldsW`）。 -/
def EachYieldsW (ms : Methods) (k : Nat) (C : String) (v : Value) (xs : List Value) (c : Ctx) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop),
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (hi : i < xs.length) s, J i s → ∃ v' s', y [xs[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ J (i + 1) s') →
    ∃ r s', table ms (k + 1) (blockName (methodKey C "each")) [v] { c with blk := some y } st = (.ok r, s') ∧
      s'.env = st.env ∧ J xs.length s'

theorem eachYields_of_eachYieldsW {ms : Methods} {k : Nat} {C : String} {v : Value} {xs : List Value} {c : Ctx}
    (h : EachYieldsW ms k C v xs c) : EachYields ms k C v xs c := by
  intro y st J hJ h0 hy
  obtain ⟨r, s', hcall, henv, hJ', hh⟩ := h y st (fun i s => J i s ∧ s.heap = st.heap) (fun i s e ⟨h1, h2⟩ => ⟨hJ i s e h1, h2⟩)
    ⟨h0, rfl⟩ (fun i hi s ⟨h1, h2⟩ => by
      obtain ⟨v', s', hy', he, hh, hJ'⟩ := hy i hi s h1 h2
      exact ⟨v', s', hy', he, hJ', hh.trans h2⟩)
  exact ⟨r, s', hcall, henv, hh, hJ'⟩


/-- **受け手を読み直す `each` の高階の仕様（段階92）**: `EachYieldsW` の `each` が、ブロックが受け手を書き換えたときも
`i` 回目に `xs[i]` を渡す条件を言う形。`Cur i h` は「ヒープ `h` で `i` 回目を始めると `xs[i]` を渡す」、`Fin h` は
「ヒープ `h` で `xs.length` 回目を始めると終わる」ことを表す（例: 受け手の中の配列 `b` を組み込みの `Array#each` で回す
`each` なら、`b` の `i` 番目が `xs[i]`、`b` の長さが `xs.length` 以下）。ブロックの不変条件 `J` が各回の前に `Cur` を、
最後に `Fin` を保証すれば、`each` は `J xs.length` で終わる。受け手を書き換えないブロックだけなら `Cur`・`Fin` を常に
成り立つものにすればよく、`EachYieldsW` はこの形の系（`eachYieldsMW_of_eachYieldsW`）。 -/
def EachYieldsMW (ms : Methods) (k : Nat) (C : String) (v : Value) (xs : List Value) (Cur : Nat → Heap → Prop)
    (Fin : Heap → Prop) (c : Ctx) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop),
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (_ : i < xs.length) s, J i s → Cur i s.heap) → (∀ s, J xs.length s → Fin s.heap) →
    (∀ i (hi : i < xs.length) s, J i s → ∃ v' s', y [xs[i]] s = (.ok v', s') ∧ s'.env = s.env ∧ J (i + 1) s') →
    ∃ r s', table ms (k + 1) (blockName (methodKey C "each")) [v] { c with blk := some y } st = (.ok r, s') ∧
      s'.env = st.env ∧ J xs.length s'

theorem eachYieldsMW_of_eachYieldsW {ms : Methods} {k : Nat} {C : String} {v : Value} {xs : List Value} {c : Ctx}
    (h : EachYieldsW ms k C v xs c) (Cur : Nat → Heap → Prop) (Fin : Heap → Prop) : EachYieldsMW ms k C v xs Cur Fin c :=
  fun y st J hJ h0 _ _ hy => h y st J hJ h0 hy

/-- **`include Enumerable` のクラスの `uniq`（受け手も書き換えうるブロック、段階92）**: クラス `C` の `each` が、受け手を
読み直しながら要素 `xs` を順に渡す（`EachYieldsMW`。`i` 回目の前に `Cur i`、最後に `Fin` が要る）とする。ブロックが `i` 番目の要素を
受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、不変条件 `J i` を `J (i + 1)` に
進め、`J i` のもとで `Cur i`、`J xs.length` のもとで `Fin` が成り立つなら、`uniq { ... }` はキーがはじめて出た位置の要素だけを残した
列 `uniqKeysL xs (ks.map keyNorm)` の新しい配列を返し、`J xs.length` が成り立つ。ブロックは受け手の中身（`W` の番地）を書き換えて
よい。ほかのブロックと `J` の条件は `range_uniq_blk_inv` と同じ。受け手を書き換えないなら `enum_uniq_blk_inv` になる。 -/
theorem enum_uniq_blk_mut_inv {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs ks : List Value} {c : Ctx}
    {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop} {Cur : Nat → Heap → Prop} {Fin : Heap → Prop}
    (hn : ms.find? (blockName (methodKey C "uniq")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "uniq")) = some (methodKey C "uniq"))
    (hf : ms.find? (methodKey C "uniq") = some (enumMethod C "uniq" [] [] enumUniqE))
    (hc : c.blk = some ub) (he : EachYieldsMW ms k C (.obj C fs) xs Cur Fin c)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hcur : ∀ i (_ : i < xs.length) s, J i s → HeapUpd W st.heap s.heap → Cur i s.heap)
    (hfin : ∀ s, J xs.length s → HeapUpd W st.heap s.heap → Fin s.heap)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 2) (blockName (methodKey C "uniq")) [.obj C fs] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs (ks.map keyNorm)) ∧ J xs.length s' := by
  rw [table_succ]
  simp only [invokeO, hn, ht, invokeBlockO, hf]
  simp [enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.hasProcRet, Expr.hasProcRetList,
    uniqBodyE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_obj _ _ _ (by decide)]
  simp only [blockM]
  generalize hY : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) uniqBodyE c) = Y
  let L := st.heap.length
  let U : Nat → List (Value × Value) := fun i => uniqByL (keyNorm ∘ Prod.snd) ((xs.zip ks).take i)
  let I : Nat → St → Prop := fun i s => UniqInv L (U i) s ∧ HeapUpd W st.heap s.heap ∧ J i s
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    I i { env := E, out := s.out, heap := s.heap, frames := F }
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.obj C fs)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := st.frames }
  have h0 : I 0 S0 :=
    ⟨⟨by simp [S0, U, uniqByL, uniqByAcc, L], by simp [S0, U, uniqByL, uniqByAcc, L], rfl, rfl, rfl, rfl, rfl, rfl⟩,
      HeapUpd.append _ _ _, hJe _ _ _ (hJa _ _ _ hJ0)⟩
  obtain ⟨r, s', hcall, -, E', F', hsF', hI', hu', hJ'⟩ := he Y { S0 with frames := S0.env :: S0.frames } J'
    (fun i s e h => h) ⟨E0, st.frames, rfl, h0⟩
    (fun i hi s ⟨E, F, _, _, hu, hJ⟩ => hcur i hi { env := E, out := s.out, heap := s.heap, frames := F } hJ hu)
    (fun s ⟨E, F, _, _, hu, hJ⟩ => hfin { env := E, out := s.out, heap := s.heap, frames := F } hJ hu) (by
      intro i hi s ⟨E, F, hsF, hI, hu, hJ⟩
      subst hY
      obtain ⟨s1, hrun, henv, hu1, hJ1⟩ := hblk i hi { env := E.set "%x" xs[i], out := s.out, heap := s.heap, frames := F }
        (hJe _ _ _ hJ) hu
      have hik : i < ks.length := by omega
      obtain ⟨v, s2, h, hI2, hu2, hJ2⟩ := uniq_blk_step (call := table ms (k + 1)) hc (L := L) (Nat.le_refl _) hW (J (i + 1))
        (hJe _) (hJs _) hI hu (uniq_hin hkey hnan hik (by simp [List.map_snd_zip, hlen])) hrun henv hu1 hJ1
      refine ⟨v, { s2 with env := s.env, frames := s2.env :: s2.frames }, yieldBlkO_of_blockO hsF h, rfl,
        s2.env, s2.frames, rfl, ?_, hu2, hJ2⟩
      rw [show U (i + 1) = _ from uniqByL_take_succ hi hik]; exact hI2)
  have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
  rw [← hcb, callBlockO_ok hcall hsF']
  obtain ⟨-, hL1, hr, -⟩ := hI'
  have hUn : U xs.length = uniqByL (keyNorm ∘ Prod.snd) (xs.zip ks) := by
    simp only [U]; rw [List.take_of_length_le (by simp; omega)]
  refine ⟨{ env := st.env, out := s'.out, heap := s'.heap, frames := F' }, by simp [bindO, hr, L], rfl, hu', ?_,
    hJe _ _ _ hJ'⟩
  simp [arrGet, hL1, hUn, uniqKeysL_eq, L]


/-- **`include Enumerable` のクラスの `uniq`（状態を変えるブロック、段階91）**: クラス `C` の `each` が要素 `xs` を順に渡し、
ブロックが状態を変えてもよい（`EachYieldsW`）なら、ブロックが `i` 番目の要素を受けて Hash のキーにできる種類の値 `ks[i]`
（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、不変条件 `J i` を `J (i + 1)` に進めるとき、`uniq { ... }` はキーがはじめて
出た位置の要素だけを残した列 `uniqKeysL xs (ks.map keyNorm)` の新しい配列を返し、`J xs.length` が成り立つ。ブロックと `J` の
条件は `range_uniq_blk_inv` と同じ。段階92 で `enum_uniq_blk_mut_inv` の系にした（主張は変えていない）。 -/
theorem enum_uniq_blk_inv {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs ks : List Value} {c : Ctx}
    {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hn : ms.find? (blockName (methodKey C "uniq")) = none)
    (ht : blockTarget? ms (blockName (methodKey C "uniq")) = some (methodKey C "uniq"))
    (hf : ms.find? (methodKey C "uniq") = some (enumMethod C "uniq" [] [] enumUniqE))
    (hc : c.blk = some ub) (he : EachYieldsW ms k C (.obj C fs) xs c)
    (hlen : ks.length = xs.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → (j = st.heap.length ∨ j = st.heap.length + 1) → J i { s with heap := s.heap.set j o })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < xs.length) s, J i s → HeapUpd W st.heap s.heap →
      ∃ s', ub [xs[i]] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s', table ms (k + 2) (blockName (methodKey C "uniq")) [.obj C fs] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧
      arrGet s'.heap (st.heap.length + 1) = some (uniqKeysL xs (ks.map keyNorm)) ∧ J xs.length s' :=
  enum_uniq_blk_mut_inv hn ht hf hc (eachYieldsMW_of_eachYieldsW he (fun _ _ => True) (fun _ => True)) hlen hkey hnan hW
    hJe hJa hJs hJ0 (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hblk

end SpinelSem
