import SpinelSem.ChunkKeyLemmas
import SpinelSem.ChunkTakeWhileLemmas

/-!
# 段階72: キーが Symbol・nil・`:_separator`・`:_alone` の `chunk` の Enumerator の `partition`・`drop_while`・`take_while`

docs/decisions/2026-12-03-chunk-key-while.md。段階70（`ChunkKeyLemmas.lean`）は、`chunk` のブロックが Symbol・nil・特別な Symbol
（`ChunkKey`）を返す場合の `each`・`to_a`・`select`・`reject`・`map` の一般の仕様を、区切りのモデル `chunkRunsK` で述べた。
`partition`（段階66）・`drop_while`（段階68）・`take_while`（段階69）の `chunk` の場合は、キーを Integer・true / false・String
（`PlainKey`）に限ったままだったので、ここで `ChunkKey` に広げる。

- `enumr_chunk_packPK`・`enumr_chunk_partitionK`: `partition`（段階70 の `enumr_chunk_pack_yieldsK` から）
- `enumr_chunk_drop_whileK`: `drop_while`（段階70 の `enumr_chunk_packK` から）
- `arr_chunk_p_stopsK`: 中心の繰り返し（`%chunk_p`）の、外のブロックが `break` で抜けてよい形。段階70 の `arr_chunk_p_yieldsK` の
  証明を、段階69 の `arr_chunk_p_stopsF` と同じように、ブロックを呼ぶ所（ふつうの区切り・`:_alone` の前後の区切り）ごとに
  `break` の場合を足して書き直したもの
- `arr_chunk_y_stopsK`・`enumr_chunk_pack_stopsK`・`enumr_chunk_packSK`・`enumr_chunk_take_whileK`: `take_while`
- `chunkRunsK_mem`: 区切りの中の要素は、その区切りのキーを返した要素（区切りのキーで中身の性質を言うための補題）

段階66・68・69 の `PlainKey` の定理は消さずに残す（主張は変えていない）。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## 区切りの中の要素とキー -/

/-- 途中の状態のどの区切りも、中の要素とキーの組が `S` に入っている。 -/
def ChunkMemK (S : List (Value × Value)) (st : ChunkSt) : Prop :=
  ∀ r ∈ st.2 ++ st.1.toList, ∀ x ∈ r.2, (r.1, x) ∈ S

theorem chunkStepK_mem {S : List (Value × Value)} {st : ChunkSt} (h : ChunkMemK S st) {kx : Value × Value} (hk : kx ∈ S) :
    ChunkMemK S (chunkStepK st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · simp only [chunkStepK, hd, ite_true]
    intro r hr
    exact h r (by simpa using hr)
  by_cases ha : k = .sym "_alone"
  · subst ha
    simp only [chunkStepK, hd, ite_false, ite_true]
    intro r hr y hy
    simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h r (by simpa using hr) y hy
    · simp at hy; subst hy; exact hk
  · simp only [chunkStepK, hd, ha, ite_false]
    cases cur with
    | none =>
      intro r hr y hy
      simp [chunkStep] at hr
      rcases hr with hr | rfl
      · exact h r (by simp [hr]) y hy
      · simp at hy; subst hy; exact hk
    | some ws =>
      obtain ⟨w, s⟩ := ws
      by_cases hw : w = k
      · subst hw
        simp only [chunkStep, ite_true]
        intro r hr y hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h r (by simp [hr]) y hy
        · simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact h (w, s) (by simp) y hy
          · exact hk
      · simp only [chunkStep, hw, ite_false]
        intro r hr y hy
        simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hr
        rcases hr with (hr | rfl) | rfl
        · exact h r (by simp [hr]) y hy
        · exact h (w, s) (by simp) y hy
        · simp at hy; subst hy; exact hk

/-- **区切りの中の要素は、その区切りのキーを返した要素**: `chunkRunsK kxs` のどの区切り `r` の中のどの要素 `x` も、組 `(r.1, x)` が
`kxs` に入っている。 -/
theorem chunkRunsK_mem (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, ∀ x ∈ r.2, (r.1, x) ∈ kxs := by
  have : ∀ (l : List (Value × Value)) st, (∀ kx ∈ l, kx ∈ kxs) → ChunkMemK kxs st → ChunkMemK kxs (l.foldl chunkStepK st) := by
    intro l
    induction l with
    | nil => intro st _ h; exact h
    | cons kx l ih =>
      intro st hl h
      exact ih _ (fun y hy => hl y (by simp [hy])) (chunkStepK_mem h (hl kx (by simp)))
  exact this kxs (none, []) (fun _ h => h) (by intro r hr; simp at hr)

/-! ## `partition` -/

/-- `enumr_chunk_packP` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_packPK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []])
      (chunkRunsK (ks.zip ys)).length (runRF (h.length + 2) (chunkRunsK (ks.zip ys))) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hmono : ∀ {H}, HeapUpd (PartW h) (h ++ [.arr [], .arr []]) H → HeapUpd (fun j => h.length ≤ j) h H :=
    fun hu => HeapUpd.mono (fun j (hj : PartW h j) => by rcases hj with hj | hj <;> omega) ((HeapUpd.append _ _ _).trans hu)
  have := enumr_chunk_pack_yieldsK (W := PartW h) (k := k) (c := c) hms0 hms1 hms2
    (by simp [PartW]; omega) (by simp [PartW]; omega) (by simp [PartW]; omega)
    (fieldsGet_append_list hf [HeapObj.arr [], HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (hmono hu)) hck
  simpa [Nat.add_assoc] using this

/-- **`chunk` の Enumerator の `partition`（キーに `ChunkKey` を許す形）**: 区切り `[キー, 要素の配列]`（`chunkRunsK`）を順に
ブロックに渡し、ブロックの値が truthy な区切りとそうでない区切りに分けた2つの配列の組を返す。 -/
theorem enumr_chunk_partitionK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i ts fs s (e : Env), J i ts fs s → J i ts fs { s with env := e })
    (hJh : ∀ i ts fs s (t : Heap), J i ts fs s → J i ts fs { s with heap := s.heap ++ t })
    (hJq : ∀ i ts fs s j (o : HeapObj), PartW h j → J i ts fs s → J i ts fs { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] [] st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) ts fs s v, J i ts fs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length + 1 < s.heap.length →
      runRF (h.length + 2) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        J (i + 1) (if v'.truthy then ts ++ [v] else ts) (if v'.truthy then fs else fs ++ [v]) s') :
    ∃ p ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" p), s') ∧
      s'.env = st.env ∧ h.length + 2 ≤ p ∧
      arrGet s'.heap p = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      ts.length + fs.length = (chunkRunsK (ks.zip ys)).length ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRunsK (ks.zip ys)).length ts fs s' :=
  enumr_partition_yieldsW hms (enumr_chunk_packPK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk` の Enumerator の `partition`（キーに `ChunkKey` を許し、区切りで読む形）**: ブロックの値が truthy かどうかが区切りごとに
`sel` で決まるなら、結果の組の1つ目は区切り（`chunkRunsK`）のうち `sel` が true のもの、2つ目は false のものを順に並べた配列。 -/
theorem enumr_chunk_partition_selK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#partition&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s j (o : HeapObj), PartW h j → I s → I { s with heap := s.heap.set j o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length + 1 < s.heap.length → runRF (h.length + 2) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ q ts fs s', table ms (k + 5) (blockName "Enumerator#partition") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" q), s') ∧
      s'.env = st.env ∧ I s' ∧ h.length + 2 ≤ q ∧
      arrGet s'.heap q = some [.ref "Array" (h.length + 1), .ref "Array" h.length] ∧
      arrGet s'.heap (h.length + 1) = some ts ∧ arrGet s'.heap h.length = some fs ∧
      RunsAtF (h.length + 2) s'.heap ts ((chunkRunsK (ks.zip ys)).filter sel) ∧
      RunsAtF (h.length + 2) s'.heap fs ((chunkRunsK (ks.zip ys)).filter (fun r => !sel r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  obtain ⟨q, ts, fs', s', hrun, he, hq, hpa, hta, hfa, -, hu, hI, hT, hF⟩ := enumr_chunk_partitionK (k := k) hms hms0
    hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck Y st
    (fun i ts fs s => I s ∧ RunsAtF (h.length + 2) s.heap ts (((chunkRunsK (ks.zip ys)).take i).filter sel) ∧
      RunsAtF (h.length + 2) s.heap fs (((chunkRunsK (ks.zip ys)).take i).filter (fun r => !sel r))) hst
    (fun _ _ _ _ e ⟨hi, h1, h2⟩ => ⟨hIe _ e hi, h1, h2⟩)
    (fun _ _ _ _ t ⟨hi, h1, h2⟩ => ⟨hIh _ t hi, h1.append t, h2.append t⟩)
    (fun _ _ _ _ j o hj ⟨hi, h1, h2⟩ => ⟨hIq _ j o hj hi, h1.set_lt (by rcases hj with hj | hj <;> omega) o,
      h2.set_lt (by rcases hj with hj | hj <;> omega) o⟩)
    ⟨hI0, by simp [RunsAtF], by simp [RunsAtF]⟩ (by
      intro i hi ts fs s v ⟨hIs, h1, h2⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [hg]
      refine ⟨hI', ?_, ?_⟩ <;> rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      · by_cases hgi : sel (chunkRunsK (ks.zip ys))[i] = true
        · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
          exact (h1.snoc hv).append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h1.append t
      · by_cases hgi : sel (chunkRunsK (ks.zip ys))[i] = true
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using h2.append t
        · simp only [hgi, List.filter_cons, List.filter_nil]
          simpa using (h2.snoc hv).append t)
  refine ⟨q, ts, fs', s', hrun, he, hI, hq, hpa, hta, hfa, ?_, ?_, hu⟩
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hT
  · rwa [List.take_of_length_le (Nat.le_refl _)] at hF

/-! ## `drop_while` -/

/-- **`chunk` の Enumerator の `drop_while`（キーに `ChunkKey` を許す形）**: 区切り `[キー, 要素の配列]`（`chunkRunsK`）のうち、
ブロックの値の真偽 `sel`（区切りごとに決まる）が truthy なあいだの先頭を捨て、残りの区切りを順に並べた新しい配列を返す。 -/
theorem enumr_chunk_drop_whileK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#drop_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ I s' ∧
        v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#drop_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).dropWhile sel) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_drop_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY

/-! ## `take_while`（途中で止まりうる形） -/

/-- 段階70 の `arr_chunk_p_yieldsK`（キーに `ChunkKey` を許す `%chunk_p`）の、外のブロックが `break` で抜けてよい形。 -/
theorem arr_chunk_p_stopsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumChunkPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, symIsE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .ok .nil ∧ HeapUpd W h S.heap ∧ J (chunkRunsK (ks.zip ys)).length S) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let kxs := ks.zip ys
    let I : Nat → St → Prop := fun i s => arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAccK (kxs.take i)).2.length { s with heap := H0 } ∧
        ChunkCurK (chunkAccK (kxs.take i)).1 H0.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ (∃ d w, e = .brkOut d w) ∧ Q e s') := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set enumX ys[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hil : i < ks.length := by omega
      have hκ : ChunkKey ks[i] := hck _ (List.getElem_mem hil)
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
          (.ok ks[i], { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
        simp only [cmpA] at ha'
        rw [Env.lookup_of_lookup ha', dispatch_proc]
        exact hkey i hi k _ _ rfl hext
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hdisp]
      rcases (show NormKey ks[i] ∨ DropKey ks[i] ∨ ks[i] = .sym "_alone" from
        hκ.imp_right (fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr))) with hN | hD | hal
      · rcases id hN with hp | ⟨sn, hsk, hos⟩
        case' inl => simp [plainKey_sym hp, plainKey_nil hp]
        case' inr =>
          have hS : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hsk]; exact isAVH_sym_symbol H sn
          have hts : ∀ call c st, dispatch call ks[i] "to_s" [] c st = (.ok (.str sn), st) := fun call c st => by
            rw [hsk]; exact dispatch_sym_to_s call sn c st
          simp [hS, hts, normKey_binop_sym hN, normKey_ne_alone hN, normKey_ne_sep hN, normKey_nilc hN, dispatch_str_index,
            ordSym_index hos, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        all_goals
          simp only [enumX, enumY, cmpVar] at hx hyv hcv
          have hki : kxs[i]'(by simp [kxs, hlen]; omega) = (ks[i], ys[i]) := by simp [kxs]
          have hsucc := chunkAccK_take_succ kxs i (by simp [kxs, hlen]; omega)
          rw [hki] at hsucc
          generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
          obtain ⟨cur, acc⟩ := cs
          cases cur with
          | none =>
            left
            have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
            simp [hs0, arrLit, allocO, isAVH_nil_nil]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
            have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
            · exact arrGet_append_list hb _
            all_goals try simp only [lookup_restore_xyc hx hyv hcv]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; exact hJe _ _ _ hJs
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
              refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
              simp [arrGet]
          | some wr =>
            obtain ⟨wk, run⟩ := wr
            obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
            have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
            have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
            have hbl : b < h.length := arrGet_lt ha
            have hH0l : h.length ≤ H0.length := hH0.1
            have hbq : b ≠ q := by omega
            have hql : q < s.heap.length := arrGet_lt hqa
            simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil, normKey_eq hN hwk]
            rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
            by_cases hk : wk = ks[i]
            · left
              subst hk
              simp only [ite_true] at hsucc
              have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
                  (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
                intro E; simp [arraySendO, hqa, St.setHeap]
              simp [Env.lookup_set_of_ne, Env.lookup_set_self, hs0, dispatch_array, hpush]
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
              · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
              all_goals try simp only [lookup_restore_xyc hx hyv hcv]
              · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
              · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp [enumX]
              · simp [enumY]
              · simp [cmpVar]
              · rw [hsucc]; exact hJe _ _ _ hJs
              · rw [hsucc]
                simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
                refine ⟨hwk, by simpa [lookup_set_ne, enumW] using hw, q, by simpa [lookup_set_ne, enumS] using hsq, hq, ?_⟩
                exact arrGet_set_self hql _
            · simp only [hk, ite_false] at hsucc
              have hdk : decide (wk = ks[i]) = false := by simp [hk]
              simp [hk, hdk, Env.lookup_set_of_ne, Env.lookup_set_self, hs0, hw0, isAVH_arr_nil, arrLit, allocO]
              have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
                simpa [lookup_set_ne, blockMarker] using hm
              obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
              rw [hsucc] at hrest
              have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
              have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
                simp only [hrest, List.append_assoc, List.singleton_append]; simp
              have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
                  (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
                have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
                have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
                simpa [hH] using this
              have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s.heap.length) :=
                ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
              rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
              rotate_left
              · right
                simp only [yieldM, yieldO, hm2, hy3]
                simp [bindO]
                exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
              left
              simp only [yieldM, yieldO, hm2, hy3]
              simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
                (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
              · simp only; exact arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _
              all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
              · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
              · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
              · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
              · simp [enumX]
              · simp [enumY]
              · simp [cmpVar]
              · rw [hsucc]; simpa using hJe _ _ _ hJ3
              · rw [hsucc]
                simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
                refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
                  by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
                simp [arrGet]
      · rcases id hD with hnil | hsep
        case' inl =>
          have hn1 : ∀ H, isAVH H ks[i] "NilClass" = true := fun H => by rw [hnil]; exact isAVH_nil_nil H
          have hn2 : ∀ H, isAVH H ks[i] "Symbol" = false := fun H => by rw [hnil]; exact isAVH_nil_symbol H
          simp [hn1, hn2, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        case' inr =>
          have hn1 : ∀ H, isAVH H ks[i] "NilClass" = false := fun H => by rw [hsep]; exact isAVH_sym_nilc H _
          have hn2 : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hsep]; exact isAVH_sym_symbol H _
          have hb1 : ∀ c st, binop .eq ks[i] (.sym "_alone") c st = (.ok (.bool false), st) := fun c st => by
            rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
          have hb2 : ∀ c st, binop .eq ks[i] (.sym "_separator") c st = (.ok (.bool true), st) := fun c st => by
            rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
          simp [hn1, hn2, hb1, hb2, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        all_goals
          simp only [enumX, enumY, cmpVar] at hx hyv hcv
          have hki : kxs[i]'(by simp [kxs, hlen]; omega) = (ks[i], ys[i]) := by simp [kxs]
          have hsucc := chunkAccK_take_succ kxs i (by simp [kxs, hlen]; omega)
          rw [hki] at hsucc
          generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
          obtain ⟨cur, acc⟩ := cs
          simp only [chunkStepK, hD, ite_true] at hsucc
          cases cur with
          | none =>
            left
            have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
            simp [hs0, isAVH_nil_nil]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, H0, t, hH, hH0, ?_, ?_⟩
            all_goals try simp only [lookup_restore_xyc hx hyv hcv]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; simpa using hJe _ _ _ hJs
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
              simp [lookup_set_self, enumS]
          | some wr =>
            obtain ⟨wk, run⟩ := wr
            obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
            have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
            have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
            have hbl : b < h.length := arrGet_lt ha
            have hH0l : h.length ≤ H0.length := hH0.1
            have hql : q < s.heap.length := arrGet_lt hqa
            simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
            have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
              simpa [lookup_set_ne, blockMarker] using hm
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
            have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
              simp only [hrest, List.append_assoc, Option.toList_some, List.singleton_append]; simp
            have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
                (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
              have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
              have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
              simpa [hH] using this
            have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]])
                (.ref "Array" s.heap.length) :=
              ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
            rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
            rotate_left
            · right
              simp only [yieldM, yieldO, hm2, hy3]
              simp [bindO]
              exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
            left
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [], by simp,
              (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
            · simp only; exact hu3.arrGet hbW (arrGet_append_list hb _)
            all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; simpa using hJe _ _ _ hJ3
            · rw [hsucc]
              simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
              simp [lookup_set_self, enumS]
      · have hn1 : ∀ H, isAVH H ks[i] "NilClass" = false := fun H => by rw [hal]; exact isAVH_sym_nilc H _
        have hn2 : ∀ H, isAVH H ks[i] "Symbol" = true := fun H => by rw [hal]; exact isAVH_sym_symbol H _
        have hb1 : ∀ c st, binop .eq ks[i] (.sym "_alone") c st = (.ok (.bool true), st) := fun c st => by
          rw [hal]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
        have hnD : ¬ DropKey ks[i] := by rw [hal]; simp [DropKey]
        simp [hn1, hn2, hb1, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
        simp only [enumX, enumY, cmpVar] at hx hyv hcv
        have hki : kxs[i]'(by simp [kxs, hlen]; omega) = (ks[i], ys[i]) := by simp [kxs]
        have hsucc := chunkAccK_take_succ kxs i (by simp [kxs, hlen]; omega)
        rw [hki] at hsucc
        generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
        obtain ⟨cur, acc⟩ := cs
        simp only [chunkStepK] at hsucc
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnD), ite_eq_left_of_eq_true _ _ (eq_true hal)] at hsucc
        cases cur with
        | none =>
          have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
          simp [hs0, isAVH_nil_nil, arrLit, allocO]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          have hruns : ∃ rest, chunkRunsK kxs = acc ++ [(.sym "_alone", [ys[i]])] ++ rest := by
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            exact ⟨rest, by simpa using hrest⟩
          obtain ⟨rest, hrest⟩ := hruns
          have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hget : (chunkRunsK kxs)[acc.length] = (.sym "_alone", [ys[i]]) := by
            simp only [hrest, List.append_assoc, List.singleton_append]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRunsK kxs) acc.length
              (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) (.ref "Array" (s.heap.length + 1)) :=
            ⟨hlt, s.heap.length + 1, s.heap.length, rfl, by have := hext.1; omega, hext.1,
              by simp [hget, arrGet, List.getElem?_append_right], by simp [hget, arrGet]⟩
          rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · right
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
          left
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [], by simp,
            (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
          · simp only; exact hu3.arrGet hbW (arrGet_append_list hb _)
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he3]
            simp [lookup_set_self, enumS]
        | some wr =>
          obtain ⟨wk, run⟩ := wr
          obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
          have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
          have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
          have hbl : b < h.length := arrGet_lt ha
          have hH0l : h.length ≤ H0.length := hH0.1
          have hql : q < s.heap.length := arrGet_lt hqa
          simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          have hruns : ∃ rest, chunkRunsK kxs = acc ++ [(wk, run), (.sym "_alone", [ys[i]])] ++ rest := by
            obtain ⟨rest, hrest⟩ := chunkAccK_take_prefix kxs (i + 1)
            rw [hsucc] at hrest
            exact ⟨rest, by simpa using hrest⟩
          obtain ⟨rest, hrest⟩ := hruns
          have hlt : acc.length < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hlt2 : acc.length + 1 < (chunkRunsK kxs).length := by rw [hrest]; simp
          have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by
            simp only [hrest, List.append_assoc]; simp
          have hget2 : (chunkRunsK kxs)[acc.length + 1] = (.sym "_alone", [ys[i]]) := by
            simp only [hrest, List.append_assoc]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRunsK kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]])
              (.ref "Array" s.heap.length) :=
            ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
          rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
          rotate_left
          · right
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3⟩
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self, arrLit, allocO]
          have hext3 : HeapUpd W h s3.heap := (hext.trans (HeapUpd.append _ _ _)).trans hu3
          have hJ4 : J (acc.length + 1) (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s3.out
              (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]]) s3.frames) := by
            have := hJh _ _ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]] hJ3
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa using this
          have hR2 : runRF h.length (chunkRunsK kxs) (acc.length + 1)
              (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]])
              (.ref "Array" (s3.heap.length + 1)) :=
            ⟨hlt2, s3.heap.length + 1, s3.heap.length, rfl, by have := hext3.1; omega, hext3.1,
              by simp [hget2, arrGet, List.getElem?_append_right], by simp [hget2, arrGet]⟩
          rcases hy (acc.length + 1) hlt2 _ _ hJ4 (hext3.trans (HeapUpd.append _ _ _)) hR2 with ⟨v5, s5, hy5, he5, hu5, hJ5⟩ | ⟨d5, w5, s5, hy5, -, hQ5⟩
          rotate_left
          · right
            simp [hm2, hy5]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d5, w5, rfl⟩, hQ5⟩
          left
          simp [hm2, hy5, he5]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, s5.heap, [], by simp,
            (hext3.trans (HeapUpd.append _ _ _)).trans hu5, ?_, ?_⟩
          · exact hu5.arrGet hbW (arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _)
          all_goals try simp only [lookup_restore_xyc hx hyv hcv, he5]
          · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
          · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
          · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
          · simp [enumX]
          · simp [enumY]
          · simp [cmpVar]
          · rw [hsucc]; simpa using hJe _ _ _ hJ5
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv, he5]
            simp [lookup_set_self, enumS]
    have h0 : I 0 { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAccK] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) (fun i s hI => hI.1) hstep hfuel h0
      with ⟨s', hloop, hI⟩ | ⟨e, s', hloop, ⟨d, w, rfl⟩, hQ⟩
    rotate_left
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      simp [bindO, brkResult]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    have htk : kxs.take ys.length = kxs := List.take_of_length_le (by simp [kxs, hlen])
    rw [htk] at hJs hcur
    generalize hcs : chunkAccK kxs = cs at hJs hcur
    have hruns : chunkRunsK kxs = cs.2 ++ cs.1.toList := by simp [chunkRunsK, hcs]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hext, ?_⟩⟩
      have := hJh _ _ t hJs
      show J (chunkRunsK kxs).length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, hw, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO]
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      have hw0 : s'.env.lookup "%w" = wk := Env.lookup_of_lookup hw
      rw [hs0, hw0]
      have hruns' : chunkRunsK kxs = acc ++ [(wk, run)] := by simpa using hruns
      have hlt : acc.length < (chunkRunsK kxs).length := by rw [hruns']; simp
      have hget : (chunkRunsK kxs)[acc.length] = (wk, run) := by simp only [hruns']; simp
      have hJ2 : J acc.length (St.mk s'.env s'.out (s'.heap ++ [.arr [wk, .ref "Array" q]]) s'.frames) := by
        have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
        simpa [hH] using this
      have hR : runRF h.length (chunkRunsK kxs) acc.length (s'.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s'.heap.length) :=
        ⟨hlt, s'.heap.length, q, rfl, hext.1, by have := hH0.1; omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
      rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with
        ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
      rotate_left
      · simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
        exact ⟨_, _, rfl, .inr ⟨d3, w3, rfl, hQ3⟩⟩
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, _, rfl, .inl ⟨rfl, (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_⟩⟩
      show J (chunkRunsK kxs).length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- 組の配列 `[xs, pr]` の `%chunk_y`（途中で止まりうる形）。 -/
theorem arr_chunk_y_stopsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkYName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := hst.arrGet hwW hw
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_p_stopsK (k := k) hms2 hbW ha hlen hfuel hkey hck
  have hfw := chunkStopsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **`chunk` の Enumerator の `%each_pack`**（Enumerable の本体が呼ぶ `each`。書き換えてよい番地つき）: 番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、`xs` の区切りを順にブロックに渡す。 -/
theorem enumr_chunk_pack_stopsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet haW hf
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
    cases c.mode <;> rfl
  simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 19 (by decide)]
  simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_y_stopsK (k := k) (c := c) hms1 hms2 hwW hbW hw ha hlen hfuel hkey hck
  have hfw := chunkStopsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, hcase⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id
      (fun ⟨d, w, s', h1, h2, h3⟩ => ⟨d, w, s', h1, h2, ⟨d, w, rfl⟩, h3⟩))
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  rcases hcase with ⟨v', rfl, he', hh', hJn⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩


/-- `chunk` の Enumerator の `%each_pack`（途中で止まりうる形）は、`take_while` の結果の配列（番地 `h.length`）を書き換えてよい形で、
新しい番地（`h.length + 1` 以降）に作った `[キー, 区切りの配列]` を順に渡す。 -/
theorem enumr_chunk_packSK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (chunkRunsK (ks.zip ys)).length
      (runRF (h.length + 1) (chunkRunsK (ks.zip ys))) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_stopsK (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hck
  simpa using this

/-- **`chunk` の Enumerator の `take_while`**: 区切り `[キー, 要素の配列]` を順にブロックに渡し、ブロックの値の真偽 `sel`
（区切りごとに決まる）が truthy なあいだの区切りを集め、truthy でない区切りが来たらそこで止めた新しい配列を返す
（`(chunkRunsK (ks.zip ys)).takeWhile sel`）。中身の配列は呼び出しの中で新しく作ったもの。 -/
theorem enumr_chunk_take_whileK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {sel : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#take_while&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (I : St → Prop) (hst : st.heap = h)
    (hIe : ∀ s (e : Env), I s → I { s with env := e })
    (hIh : ∀ s (t : Heap), I s → I { s with heap := s.heap ++ t })
    (hIq : ∀ s (o : HeapObj), I s → I { s with heap := s.heap.set h.length o })
    (hI0 : I st)
    (hY : ∀ i (hi : i < (chunkRunsK (ks.zip ys)).length) s v, I s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runRF (h.length + 1) (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
        I s' ∧ v'.truthy = sel (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#take_while") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).takeWhile sel) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap :=
  enumr_take_while_sel _ sel (RunsAtF (h.length + 1)) hms
    (enumr_chunk_packSK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)
    (fun _ _ _ t hr => hr.append t) (fun _ _ _ o hr => hr.set_lt (by omega) o) (fun _ => by simp [RunsAtF])
    (fun _ _ _ _ _ _ hr hv => hr.snoc hv) Y st I hst hIe hIh hIq hI0 hY


/-! ## `chunk_while`・`slice_when` の `%chunk_while_p` など（途中で止まりうる形） -/
end SpinelSem
