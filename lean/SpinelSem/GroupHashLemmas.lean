import SpinelSem.GroupTallyEnumLemmas

/-!
# 組み込みの Hash の `group_by`（状態を変えるブロック）

docs/decisions/2026-12-05-group-by-hash.md。Hash の Enumerable の本体は `each` の代わりに `%each_assoc` で組を渡す。組ごとに
新しい配列 `[k, v]` をヒープの末尾に作ってブロックに渡すので、`group_by` の値の配列の中身は組の配列の番地の列になる。

- `hash_group_by_blk_mut_inv`: 受け手の Hash の組の値も書き換えうるブロックの `group_by`。結果は、組ごとに作った配列の番地の列
  `qs`（`PairsAt`）を要素の列にした `GroupAt`
- `hash_group_by_blk_inv`: Hash を書き換えないブロックの形（上の系）
- `hash_group_by_blk_end`: ブロックが例外を起こしてもよい形。`hash_group_by_blk_mut_inv` はこの系

値の配列の番地 `ps` と組の配列の番地 `qs` はどちらもヒープの末尾に作るので、互いに違うことを繰り返しの不変条件で追う
（`group_by` が値の配列を書き換えても組の配列は変わらない）。
-/

namespace SpinelSem

theorem GroupAt.lt {L : Nat} {ps : List Nat} {xs ks : List Value} {h : Heap} (hg : GroupAt L ps xs ks h) :
    L < h.length ∧ ∀ p ∈ ps, p < h.length := by
  obtain ⟨hL, -, -, -, harr⟩ := hg
  have lt_of : ∀ {i : Nat} {o : HeapObj}, h[i]? = some o → i < h.length := fun {i o} e => by
    rcases Nat.lt_or_ge i h.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at e; cases e
  refine ⟨lt_of hL, fun p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  exact lt_of (harr j hj)

/-- `L` と値の配列の番地のほかを書き換えても `GroupAt` は変わらない。 -/
theorem GroupAt.set_ne {L : Nat} {ps : List Nat} {xs ks : List Value} {h : Heap} (hg : GroupAt L ps xs ks h) {j : Nat}
    (hjL : j ≠ L) (hjp : j ∉ ps) (o : HeapObj) : GroupAt L ps xs ks (h.set j o) := by
  obtain ⟨hL, hlen, hnd, hgt, harr⟩ := hg
  refine ⟨by rw [List.getElem?_set_ne hjL]; exact hL, hlen, hnd, hgt, fun m hm => ?_⟩
  have hne : j ≠ ps[m] := fun e => hjp (e ▸ List.getElem_mem hm)
  rw [List.getElem?_set_ne hne]; exact harr m hm

theorem PairsAt.lt {h : Heap} : ∀ {ps : List Nat} {es : List (Value × Value)}, PairsAt h ps es → ∀ q ∈ ps, q < h.length
  | [], [], _ => by simp
  | _ :: _, _ :: _, ⟨h1, hr⟩ => by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact arrGet_lt h1
    · exact hr.lt q hq

theorem builtinEnumTarget_hashGroupBy :
    builtinEnumTarget? "Hash#group_by&" =
      some ({ enumMethod "Hash" "group_by" [] [] groupByBodyE with
        body := (enumMethod "Hash" "group_by" [] [] groupByBodyE).body.assocEach }, true) := by
  with_unfolding_all rfl

/-- `group_by` の本体のブロックの1回で、利用者のブロックが例外を起こすと、本体も同じ例外で止まる（ローカル変数と `frames` のほかは
ブロックの後の状態のまま）。 -/
theorem group_blk_step_exc {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {L : Nat} {ps : List Nat}
    {l kl : List Value} {x : Value} {s s1 : St} {cl m : String} {r : Value} (hI : GroupInv L ps l kl s)
    (hrun : ub [x] { s with env := s.env.set "%x" x } = (.error (.exc cl m r), s1)) :
    ∃ E F, (blockM [enumX] [enumX, enumY, cmpVar] (denote call groupItemE)).run [x] c s =
      (.error (.exc cl m r), { s1 with env := E, frames := F }) := by
  obtain ⟨-, -, hm, -, -, -⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" x) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [groupItemE, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumW, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc]
  rw [hrun]
  simp [bindO, handleO, excO]

/-- **組み込みの Hash の `group_by`（受け手も書き換えうるブロック・例外で止まりうる形）**: `hash_group_by_blk_mut_inv` の
条件で、ブロックが例外を起こしてもよい形（`hash_uniq_blk_end` と同じ形）。ある回でブロックが例外を起こし、そのときの状態で
`Q` が成り立つなら、`group_by` も同じ例外で止まり、Hash の `each` の数は元に戻る（そのあとは Hash に新しいキーを足せる）。`Q` は、
ローカル変数（`env`）と `frames`、Hash `a` の `each` の数の書き換えで変わらないものにする。 -/
theorem hash_group_by_blk_end {ms : Methods} {k a : Nat} {es0 es : List (Value × Value)} {d : Value} {n : Nat}
    {ks : List Value} {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop} {Q : Error → St → Prop}
    (hms : NoDef ms "Hash#group_by&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es0, d, n))
    (hlen0 : es0.length = es.length) (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s es' m m', J i s → s.heap[a]? = some (.hash es' d m) → J i { s with heap := s.heap.set a (.hash es' d m') })
    (hQe : ∀ e s (E : Env) F, Q e s → Q e { s with env := E, frames := F })
    (hQc : ∀ e s es' m m', Q e s → s.heap[a]? = some (.hash es' d m) → Q e { s with heap := s.heap.set a (.hash es' d m') })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < es.length) s es' m, J i s → s.heap[a]? = some (.hash es' d m) →
      es'.length = es.length ∧ es'[i]? = some es[i])
    (hblk : ∀ i (hi : i < es.length) s p es', J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      s.heap[a]? = some (.hash es' d (n + 1)) → arrGet s.heap p = some [es[i].1, es[i].2] →
      (∃ s' es'', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ J (i + 1) s') ∨
      (∃ s' es'' cl msg r, ub [.ref "Array" p] s = (.error (.exc cl msg r), s') ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ Q (.exc cl msg r) s')) :
    (∃ s' ps qs, table ms (k + 1) (blockName (methodKey "Hash" "group_by")) [.ref "Hash" a] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧
      (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ PairsAt s'.heap qs es ∧
      GroupAt st.heap.length ps (qs.map (.ref "Array")) ks s'.heap ∧ J es.length s') ∨
    (∃ e s', table ms (k + 1) (blockName (methodKey "Hash" "group_by")) [.ref "Hash" a] c st = (.error e, s') ∧
      HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧ (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ Q e s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashGroupBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [groupByBodyE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE, Expr.assocEach,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, groupItemE_hasProcRet]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
    denoteArgs_cons, blockGivenM_run, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
  rw [sendBlock_hash]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms k) groupItemE)).run ws c s) = BK
  let L := st.heap.length
  let W' : Nat → Prop := fun j => W j ∨ j = a
  have hW' : ∀ j, W' j → j < L := fun j h => h.elim (fun h => hW j h) (fun h => h ▸ hlt)
  let I : Nat → St → Prop := fun i s => ∃ ps qs es', GroupInv L ps (qs.map (.ref "Array")) (ks.take i) s ∧
    PairsAt s.heap qs (es.take i) ∧ (∀ q ∈ qs, L < q) ∧ (∀ q ∈ qs, q ∉ ps) ∧ HeapUpd W' st.heap s.heap ∧
    s.heap[a]? = some (.hash es' d (n + 1)) ∧ J i s
  let Q' : Error → St → Prop := fun e s => (∃ cl msg r, e = .exc cl msg r) ∧ ∃ es', HeapUpd W' st.heap s.heap ∧
    s.heap[a]? = some (.hash es' d (n + 1)) ∧ Q e s
  have hstep : ∀ i (hi : i < es.length) s, I i s →
      (∃ v s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ e s', BK [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
        Q' e s') := by
    intro i hi s ⟨ps, qs, es', hG, hqs, hqL, hdis, hu, hsa, hJ⟩
    subst hBK
    have hlenq : qs.length = i := by have := hqs.length_eq; simp at this; omega
    have hik : i < ks.length := by omega
    obtain ⟨hLs, hps⟩ := hG.1.lt
    let p := s.heap.length
    let sp : St := { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] }
    have hpp : arrGet sp.heap p = some [es[i].1, es[i].2] := arrGet_append_self _ _
    have hup : HeapUpd W' st.heap sp.heap := hu.trans (HeapUpd.append _ _ _)
    have hsa' : sp.heap[a]? = some (.hash es' d (n + 1)) := by
      simp only [sp]; rw [List.getElem?_append_left (by have := hu.1; omega)]; exact hsa
    have hGI : GroupInv L ps (qs.map (.ref "Array")) (ks.take i) sp := ⟨hG.1.append _, hG.2⟩
    rcases hblk i hi { sp with env := sp.env.set "%x" (.ref "Array" p) } p es'
      (hJe _ _ _ (hJa _ _ _ hJ)) hup hsa' hpp with
      ⟨s1, es'', hrun, henv, hu1, hsa1, hJ1⟩ | ⟨s1, es'', cl, msg, r, hrun, hu1, hsa1, hQ1⟩
    rotate_left
    · right
      obtain ⟨E, F, h⟩ := group_blk_step_exc (call := table ms k) hc hGI hrun
      exact ⟨_, _, h, ⟨cl, msg, r, rfl⟩, es'', hup.trans hu1, hsa1, hQe _ _ _ _ hQ1⟩
    left
    have hpps : p ∉ ps := fun h => Nat.lt_irrefl _ (hps p h)
    have hqL' : ∀ q ∈ qs ++ [p], L < q := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hqL q hq
      · simp at hq; simp only [hq, p]; exact hLs
    have hdis' : ∀ q ∈ qs ++ [p], q ∉ ps := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hdis q hq
      · simp at hq; rw [hq]; exact hpps
    have hnW : ∀ q ∈ qs ++ [p], ¬ W' q := fun q hq hw => by have := hW' q hw; have := hqL' q hq; omega
    let P : St → Prop := fun s => J (i + 1) s ∧ PairsAt s.heap (qs ++ [p]) (es.take (i + 1)) ∧
      s.heap[a]? = some (.hash es'' d (n + 1))
    have hP1 : P s1 := by
      refine ⟨hJ1, ?_, hsa1⟩
      have hsp : PairsAt sp.heap (qs ++ [p]) (es.take (i + 1)) := by
        rw [take_succ_snoc hi]
        exact PairsAt.snoc hpp (hqs.mono (fun q ys h => arrGet_append_left h))
      exact hsp.mono_mem (fun q hq ys h => hu1.arrGet (hnW q hq) h)
    have hPa : ∀ s (t : Heap), P s → P { s with heap := s.heap ++ t } := by
      intro s t ⟨hJ, hpa, hsa⟩
      refine ⟨hJa _ _ _ hJ, hpa.mono (fun q ys h => arrGet_append_left h), ?_⟩
      simp only
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hsa).1]; exact hsa
    have hPs : ∀ s j o, P s → (j = L ∨ j ∈ ps) → P { s with heap := s.heap.set j o } := by
      intro s j o ⟨hJ, hpa, hsa⟩ hj
      have hjL : L ≤ j := hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => Nat.le_of_lt (hG.1.2.2.2.1 j h))
      refine ⟨hJs _ _ _ _ hJ hjL, hpa.mono_mem (fun q hq ys h => ?_), ?_⟩
      · have hqj : j ≠ q := by
          rcases hj with rfl | hj
          · have := hqL' q hq; omega
          · exact fun e => hdis' q hq (e ▸ hj)
        simp only [arrGet] at h ⊢; rw [List.getElem?_set_ne hqj]; exact h
      · rw [List.getElem?_set_ne (by omega)]; exact hsa
    obtain ⟨v, s2, ps', h, hI2, hu2, ⟨hJ2, hpa2, hsa2⟩, hps'⟩ := group_blk_step_at (call := table ms k) hc (H0 := st.heap)
      (L := L) (Nat.le_refl _) hW' P (fun s e ⟨h1, h2, h3⟩ => ⟨hJe _ _ _ h1, h2, h3⟩) hPa hPs
      (by simp [hlenq]; omega) hGI hup (group_hin hkey hnan hik ps) hrun henv hu1 hP1
    refine ⟨v, s2, h, ps', qs ++ [p], es'', ?_, hpa2, hqL', ?_, hu2, hsa2, hJ2⟩
    · rw [List.map_append, List.map_singleton, take_succ_snoc hik]; exact hI2
    · have hlt1 := hP1.2.1.lt
      intro q hq
      rcases hps' with rfl | rfl
      · exact hdis' q hq
      · intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hdis' q hq hm
        · simp at hm; have := hlt1 q hq; omega
  let E0 : Env := [("%r", Value.ref "Hash" L), ("%block", Value.bool true), ("self", Value.ref "Hash" a)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames }
  have hA0 : S0.heap[a]? = some (.hash es0 d n) := by
    simp only [S0]; rw [List.getElem?_append_left hlt]; exact hA
  have hI0 : I 0 (hashIterSet (· + 1) a S0) := by
    rw [hashIterSet_heap hA0]
    refine ⟨[], [], es0, ⟨groupAt_nil ?_, rfl, rfl, rfl, rfl, rfl⟩, by simp [PairsAt], by simp, by simp,
      ⟨by simp [S0], fun q hq hw => ?_⟩, ?_, hJc _ _ _ _ _ (hJe _ _ _ (hJa _ _ _ hJ0)) hA0⟩
    · rw [List.getElem?_set_ne (by omega)]; simp [S0, L]
    · have : a ≠ q := fun h => hw (.inr h.symm)
      rw [List.getElem?_set_ne this]; simp only [S0]; rw [List.getElem?_append_left hq]
    · exact List.getElem?_set_self (by simp [S0]; omega)
  rcases each_assoc_mut (mode := c.mode) (st := S0) I Q' (hashGet_append_left ha) hlen0
    (fun i hi s hI => by
      obtain ⟨_, _, es', _, _, _, _, _, hsa, hJ⟩ := hI
      exact ⟨es', d, n + 1, by simp [hashGet, hsa], hcur i hi s es' (n + 1) hJ hsa⟩)
    hstep hfuel hI0 with
    ⟨s', h, ⟨ps, qs, es', hG, hqs, hqL, hdis, hu, hsa, hJ⟩⟩ | ⟨e, s', h, ⟨cl, msg, r, rfl⟩, es', hu, hsa, hQ⟩
  · left
    simp only [S0, E0, L] at h
    rw [h, hashIterSet_heap hsa]
    simp only [Nat.add_sub_cancel]
    have hr := hG.2.1
    have haL : a < L := hlt
    refine ⟨{ env := st.env, out := s'.out, heap := s'.heap.set a (.hash es' d n), frames := s'.frames },
      by simp [bindO, hr, L], rfl, ⟨by simpa using hu.1, fun q hq hw => ?_⟩,
      ⟨es', List.getElem?_set_self (by have := hu.1; omega)⟩, ps, qs, ?_, ?_, hJe _ _ _ (hJc _ _ _ _ _ ?_ hsa)⟩
    · have hqa : q ≠ a := fun h => hw (.inr h)
      rw [List.getElem?_set_ne (Ne.symm hqa)]; exact hu.2 q hq hw
    · rw [List.take_of_length_le (Nat.le_refl _)] at hqs
      refine hqs.mono_mem (fun q hq ys h => ?_)
      have := hqL q hq
      simp only [arrGet] at h ⊢; rw [List.getElem?_set_ne (by omega)]; exact h
    · have hG' := hG.1.set_ne (j := a) (by omega) (fun hm => by have := hG.1.2.2.2.1 a hm; omega) (.hash es' d n)
      simpa [List.take_of_length_le (show ks.length ≤ es.length by omega)] using hG'
    · simpa [List.take_of_length_le] using hJ
  · right
    simp only [S0, E0, L] at h
    rw [h, hashIterSet_heap hsa]
    simp only [Nat.add_sub_cancel]
    refine ⟨_, _, by simp [bindO, brkResult], ⟨by simpa using hu.1, fun q hq hw => ?_⟩,
      ⟨es', List.getElem?_set_self (by have := hu.1; omega)⟩, hQc _ _ _ _ _ hQ hsa⟩
    have hqa : q ≠ a := fun h => hw (.inr h)
    rw [List.getElem?_set_ne (Ne.symm hqa)]; exact hu.2 q hq hw

/-- **組み込みの Hash の `group_by`（受け手も書き換えうるブロック）**: Hash（番地 `a`、はじめの組 `es0`）について、
`%each_assoc` が `i` 回目に読む組を `es[i]`（`es` は `es0` と同じ数）とする。`i` 回目の前（不変条件 `J i`）に Hash の `i` 番目の
組が `es[i]` で、ブロックが `i` 番目の組の新しい配列 `[k, v]`（番地 `p`）を受けて Hash のキーにできる種類の値 `ks[i]`
（`hashKeyLike`。NaN は列の中に多くても1つ）を返し、Hash の組の値だけを書き換えて（既定値と `each` の数は変えない）`J i` を
`J (i + 1)` に進めるなら、`group_by` は新しい Hash（番地 `st.heap.length`）を返す。組ごとに作った配列の番地の列 `qs` は `es` を
順に指し（`PairsAt`）、結果の Hash の組と値の配列は、要素の列を `qs.map (.ref "Array")` にした `GroupAt`（キーは
`uniqByL keyNorm ks`、`j` 番目のキーの値は `eql?` でそのキーと同じキーの組の配列を元の順に並べた配列）。`J es.length` が成り立ち、
Hash の `each` の数は元に戻る。ブロックは呼び出し元の変数（`frames`）・出力・ヒープの `W` の番地と Hash `a` を書き換え、ヒープの
末尾に足してよい。`J` は、ローカル変数（`env`）、ヒープの末尾に足すこと、`st.heap.length` 以降の番地の書き換え（`group_by` が
作る Hash と値の配列）、Hash `a` の `each` の数の書き換えで変わらないものにする。Hash を書き換えないなら `hash_group_by_blk_inv`。 -/
theorem hash_group_by_blk_mut_inv {ms : Methods} {k a : Nat} {es0 es : List (Value × Value)} {d : Value} {n : Nat}
    {ks : List Value} {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Hash#group_by&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es0, d, n))
    (hlen0 : es0.length = es.length) (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s es' m m', J i s → s.heap[a]? = some (.hash es' d m) → J i { s with heap := s.heap.set a (.hash es' d m') })
    (hJ0 : J 0 st)
    (hcur : ∀ i (hi : i < es.length) s es' m, J i s → s.heap[a]? = some (.hash es' d m) →
      es'.length = es.length ∧ es'[i]? = some es[i])
    (hblk : ∀ i (hi : i < es.length) s p es', J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      s.heap[a]? = some (.hash es' d (n + 1)) → arrGet s.heap p = some [es[i].1, es[i].2] →
      ∃ s' es'', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧
        HeapUpd (fun j => W j ∨ j = a) s.heap s'.heap ∧ s'.heap[a]? = some (.hash es'' d (n + 1)) ∧ J (i + 1) s') :
    ∃ s' ps qs, table ms (k + 1) (blockName (methodKey "Hash" "group_by")) [.ref "Hash" a] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd (fun j => W j ∨ j = a) st.heap s'.heap ∧
      (∃ es', s'.heap[a]? = some (.hash es' d n)) ∧ PairsAt s'.heap qs es ∧
      GroupAt st.heap.length ps (qs.map (.ref "Array")) ks s'.heap ∧ J es.length s' :=
  (hash_group_by_blk_end (Q := fun _ _ => False) hms hc ha hlen0 hfuel hlen hkey hnan hW hJe hJa hJs hJc (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h _ => h) hJ0 hcur (fun i hi s p es' hJ hu hsa hp => .inl (hblk i hi s p es' hJ hu hsa hp))).elim id
    (fun ⟨_, _, _, _, _, h⟩ => h.elim)

/-- **組み込みの Hash の `group_by`（状態を変えるブロック）**: Hash（番地 `a`、組 `es`）について、ブロックが `i` 番目の
組の新しい配列 `[k, v]`（番地 `p`）を受けて Hash のキーにできる種類の値 `ks[i]`（`hashKeyLike`。NaN は列の中に多くても1つ）を
返し、不変条件 `J i` を `J (i + 1)` に進めるなら、`group_by` は新しい Hash（番地 `st.heap.length`）を返し、組ごとに作った配列の
番地の列 `qs` は `es` を順に指し（`PairsAt`）、結果の Hash の組と値の配列は要素の列を `qs.map (.ref "Array")` にした `GroupAt`。
`J es.length` が成り立つ。ブロックは呼び出し元の変数（`frames`）・出力・ヒープの `W` の番地（Hash `a` は除く）を書き換え、ヒープの
末尾に足してよい。`J` の条件は `hash_group_by_blk_mut_inv` と同じ。 -/
theorem hash_group_by_blk_inv {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {ks : List Value}
    {c : Ctx} {st : St} {ub : Blk} {W : Nat → Prop} {J : Nat → St → Prop}
    (hms : NoDef ms "Hash#group_by&") (hc : c.blk = some ub) (ha : hashGet st.heap a = some (es, d, n))
    (hfuel : es.length < c.fuel)
    (hlen : ks.length = es.length) (hkey : ∀ v ∈ ks, hashKeyLike v = true) (hnan : ks.countP isNaNKey ≤ 1)
    (hW : ∀ j, W j → j < st.heap.length ∧ j ≠ a)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJa : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJs : ∀ i s j o, J i s → st.heap.length ≤ j → J i { s with heap := s.heap.set j o })
    (hJc : ∀ i s m m', J i s → s.heap[a]? = some (.hash es d m) → J i { s with heap := s.heap.set a (.hash es d m') })
    (hJ0 : J 0 st)
    (hblk : ∀ i (hi : i < es.length) s p, J i s → HeapUpd (fun j => W j ∨ j = a) st.heap s.heap →
      arrGet s.heap p = some [es[i].1, es[i].2] →
      ∃ s', ub [.ref "Array" p] s = (.ok (ks[i]'(by omega)), s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') :
    ∃ s' ps qs, table ms (k + 1) (blockName (methodKey "Hash" "group_by")) [.ref "Hash" a] c st =
      (.ok (.ref "Hash" st.heap.length), s') ∧ s'.env = st.env ∧ HeapUpd W st.heap s'.heap ∧ PairsAt s'.heap qs es ∧
      GroupAt st.heap.length ps (qs.map (.ref "Array")) ks s'.heap ∧ J es.length s' := by
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  have hnW : ¬ W a := fun h => (hW a h).2 rfl
  let J' : Nat → St → Prop := fun i s => J i s ∧ ∃ m, s.heap[a]? = some (.hash es d m)
  have hset : ∀ (s : St) (j : Nat) (o : HeapObj) (m : Nat), s.heap[a]? = some (.hash es d m) → j ≠ a →
      ({ s with heap := s.heap.set j o } : St).heap[a]? = some (.hash es d m) := by
    intro s j o m h hj; simp only; rw [List.getElem?_set_ne hj]; exact h
  obtain ⟨s', ps, qs, hcall, henv, hu, ⟨es', hsa⟩, hqs, hG, hJ, m, hm⟩ :=
    hash_group_by_blk_mut_inv (es0 := es) (es := es) (W := W) (J := J') hms hc ha rfl hfuel hlen hkey hnan
    (fun j h => (hW j h).1)
    (fun i s e ⟨h1, m, h2⟩ => ⟨hJe _ _ _ h1, m, h2⟩)
    (fun i s t ⟨h1, m, h2⟩ => ⟨hJa _ _ _ h1, m, by simp only; rw [List.getElem?_append_left (by
      rcases Nat.lt_or_ge a s.heap.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h2; cases h2)]; exact h2⟩)
    (fun i s j o ⟨h1, m, h2⟩ hj => ⟨hJs _ _ _ _ h1 hj, m, hset s j o m h2 (by omega)⟩)
    (fun i s es' m m' ⟨h1, m0, h2⟩ h3 => by
      rw [h2] at h3; obtain rfl : es = es' := by injection h3 with h3; injection h3
      refine ⟨hJc _ _ _ _ h1 h2, m', List.getElem?_set_self ?_⟩
      exact (List.getElem?_eq_some_iff.1 h2).1)
    ⟨hJ0, n, hA⟩
    (fun i hi s es' m ⟨_, m0, h2⟩ h3 => by
      rw [h2] at h3; obtain rfl : es = es' := by injection h3 with h3; injection h3
      exact ⟨rfl, List.getElem?_eq_getElem hi⟩)
    (fun i hi s p es' ⟨hJ, m0, h2⟩ hu hsa hp => by
      obtain ⟨s', hrun, henv, hu', hJ'⟩ := hblk i hi s p hJ hu hp
      exact ⟨s', es', hrun, henv, hu'.mono (fun _ h => .inl h), hu'.getElem? hnW hsa, hJ', m0, hu'.getElem? hnW h2⟩)
  have hes : es' = es := by rw [hsa] at hm; injection hm with hm; injection hm
  subst hes
  refine ⟨s', ps, qs, hcall, henv, ⟨hu.1, fun q hq hw => ?_⟩, hqs, hG, hJ⟩
  by_cases hqa : q = a
  · subst hqa; rw [hsa, hA]
  · exact hu.2 q hq (fun h => h.elim hw hqa)

end SpinelSem
