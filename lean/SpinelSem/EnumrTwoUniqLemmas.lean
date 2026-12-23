import SpinelSem.EnumrTwoCountLemmas
import SpinelSem.UniqEnumLemmas
import SpinelSem.EwiEnumLemmas
import SpinelSem.TmpWriteProtocol

/-!
# 値を2つ渡す Enumerator の `uniq`

docs/decisions/2026-12-08-enumerator-two-uniq.md。`each_with_index`・`with_index`・`each_with_object` を覚えた Enumerator
（`ValsTwo`）の `uniq { ... }` は、`%each_pack` がまとめた2要素の配列 `[x, y]` を分けて `yield(x, y)` でブロックに渡し、
ブロックの値をキーにして、キーがはじめて出た位置のまとめた配列を残す（CRuby と同じ）。

- `uniq_two_step`: `uniq` の本体のブロックの1回（`uniq_blk_step` の、値を分けて渡す形）
- `enumr_uniq_twoT`: 値を2つ渡す Enumerator の `uniq { ... }` の一般の仕様。ブロックが例外で抜ければ同じ例外で止まる。`%each_pack` は
  回しているあいだだけ番地 `T` を書き換えてよい（`ChunkStopsET`。docs/decisions/2026-12-09-hash-ewo-two.md）
- `enumr_uniq_twoTB`: 利用者のブロックが `break` で抜けてもよく、`%each_pack` が `ChunkStopsETB` の形
  （docs/decisions/2026-12-09-map-select-break.md）。`enumr_uniq_twoT` はその系
- `enumr_uniq_two`: その `T` が空の形（`ChunkStopsE`）
- `HeapUpd.trans_ge`: 2つ目の書き換えが `h` より後ろの番地を書き換えてもよい `HeapUpd.trans`
- `ewiR_get`・`rangeInts`: 仕様の例で使う、each_with_index の組の中身と Range の整数の列
-/

namespace SpinelSem

theorem builtinEnumTarget_enumrUniq :
    builtinEnumTarget? "Enumerator#uniq&" =
      some (enumMethod "Enumerator" "uniq" [] [] (enumrValsE (enumUniqE.eachTo "%each_pack")), true) := by
  kernel_rfl

/-- **`uniq` の本体のブロックの1回（値を分けて渡す形）**: `uniq_blk_step` の、本体の `yield(%x)` を `yield(%x[0], %x[1])` にした
（`Expr.splitYield`）もの。受けた値は2要素の配列 `[x0, x1]`（番地 `p`）で、利用者のブロックはその要素2つを受けてキー `key` を返す。 -/
theorem uniq_two_step {call : Callee} {c : Ctx} {ub : Blk} (hc : c.blk = some ub) {W : Nat → Prop} {H0 : Heap} {L : Nat}
    (hL : H0.length ≤ L) (hW : ∀ j, W j → j < H0.length) (P : St → Prop)
    (hPe : ∀ s (e : Env), P s → P { s with env := e })
    (hPs : ∀ s j o, P s → (j = L ∨ j = L + 1) → P { s with heap := s.heap.set j o })
    {U : List (Value × Value)} {p : Nat} {x0 x1 key : Value} {s s1 : St} (hI : UniqInv L U s) (hu0 : HeapUpd W H0 s.heap)
    (hp : arrGet s.heap p = some [x0, x1])
    (hin : hashKeyIn ((U.map Prod.snd).map (fun y => (y, .bool true))) key = true)
    (hrun : ub [x0, x1] { s with env := s.env.set "%x" (.ref "Array" p) } = (.ok key, s1))
    (henv : s1.env = s.env.set "%x" (.ref "Array" p))
    (hu : HeapUpd W s.heap s1.heap) (hP : P s1) :
    ∃ v s2, (blockM [enumX] [enumX, enumY, cmpVar] (denote call uniqBodyE.splitYield)).run [.ref "Array" p] c s = (.ok v, s2) ∧
      UniqInv L (uniqStep U (.ref "Array" p) key) s2 ∧ HeapUpd W H0 s2.heap ∧
      HeapUpd (fun j => W j ∨ j = L ∨ j = L + 1) s.heap s2.heap ∧ P s2 := by
  obtain ⟨hL0, hL1, hr, hS, hm, hx, hy, hc'⟩ := hI
  have hm1 : List.lookup blockMarker (s.env.set "%x" (.ref "Array" p)) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  simp [uniqBodyE, Expr.splitYield, enumPushE, Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, enumS, enumR, cmpVar,
    denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO, hc,
    dispatch_array]
  have hp' : arrGet ({ s with env := s.env.set "%x" (.ref "Array" p) } : St).heap p = some [x0, x1] := hp
  simp [arraySendO_get0 hp', bindO, lookup_set_self, dispatch_array, arraySendO_get1 hp', hm1]
  obtain ⟨e', o', h', f'⟩ := s1
  simp only at henv hu hrun
  subst henv
  rw [hrun]
  have hLW : ¬ W L := fun h => by have := hW L h; omega
  have hL1W : ¬ W (L + 1) := fun h => by have := hW _ h; omega
  have hL0' := hu.getElem? hLW hL0
  have hL1' := hu.getElem? hL1W hL1
  have hS2 : List.lookup "%s" ((s.env.set "%x" (.ref "Array" p)).set "%y" key) = some (.ref "Hash" L) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hS
  have hr2 : List.lookup "%r" ((s.env.set "%x" (.ref "Array" p)).set "%y" key) = some (.ref "Array" (L + 1)) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
  have hhg : hashGet h' L = some (((U.map Prod.snd).map (fun y => (y, .bool true))), .nil, 0) := by
    simp [hashGet, hL0']
  have hin' : hashKeyIn (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key = true := by
    rw [← List.map_map]; exact hin
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin', hS2]
  have hx2 : List.lookup "%x" ((s.env.set "%x" (.ref "Array" p)).set "%y" key) = some (.ref "Array" p) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  have hy2 : List.lookup "%y" ((s.env.set "%x" (.ref "Array" p)).set "%y" key) = some key := lookup_set_self _ _ _
  have hm' : List.lookup "%block" s.env = some (.bool true) := hm
  have hlk : hashLookup (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key =
      if keyNorm key ∈ U.map (keyNorm ∘ Prod.snd) then some (.bool true) else none := by
    rw [← List.map_map, hashLookup_map_pair, List.map_map]
  have huu := hu0.trans hu
  simp only [hlk, hy2, hin', Option.getD_some, ite_true, ownKeyArg_keyIn hin, Bool.false_eq_true, ite_false]
  by_cases hmem : keyNorm key ∈ U.map (keyNorm ∘ Prod.snd)
  · simp only [hmem, ite_true]
    simp [handleO, excO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, huu, hu.mono (fun j hj => .inl hj), hPe _ _ hP⟩
    · simpa [uniqStep, hmem] using hL0'
    · simpa [uniqStep, hmem] using hL1'
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]
  · simp only [hmem, ite_false]
    have hins : hashInsert (List.map ((fun y => (y, Value.bool true)) ∘ Prod.snd) U) key (.bool true) =
        (((U.map Prod.snd) ++ [key]).map (fun y => (y, Value.bool true))) := by
      simp [hashInsert, hlk, hmem]
    have harr : ∀ o, arrGet (h'.set L o) (L + 1) = some (U.map Prod.fst) := by
      intro o; simp [arrGet, hL1']
    simp [hx2, hins, St.setHeap, hr2, arraySendO, harr, handleO, excO, -ownKeyArg, ownKeyArg_keyIn hin]
    have hlt : L + 1 < h'.length := by
      rcases Nat.lt_or_ge (L + 1) h'.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hL1'; cases hL1'
    have hset : ∀ (H : Heap) j o, L ≤ j → HeapUpd W H0 H → HeapUpd W H0 (H.set j o) :=
      fun H j o hj hH => ⟨by simpa using hH.1, fun q hq hw => by
        rw [List.getElem?_set_ne (by omega)]; exact hH.2 q hq hw⟩
    refine ⟨_, _, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hset _ _ _ (by omega) (hset _ _ _ (Nat.le_refl _) huu),
      ((hu.mono (fun j hj => .inl hj)).trans (HeapUpd.set (.inr (.inl rfl)) _)).trans (HeapUpd.set (.inr (.inr rfl)) _),
      hPe _ _ (hPs _ _ _ (hPs _ _ _ hP (.inl rfl)) (.inr rfl))⟩
    · have hlt0 : L < h'.length := by omega
      simp [uniqStep, hmem, hlt0]
    · simp [uniqStep, hmem, hlt]
    all_goals simp only [restoreVars, hx, hy, hc']
    all_goals simp only [lookup_filter_ite, lookup_set_ite]
    all_goals simp [hr, hS, hm', blockMarker]

/-- Range `lo..up` の整数の列（仕様の結果を書くのに使う）。 -/
def rangeInts (lo up : Int) : List Int := (List.range (rangeLen lo up false)).map (fun j : Nat => lo + (j : Int))

/-- `ewiR` の値は、`i` 番目の要素と添字の組 `[ys[i], i]`。 -/
theorem ewiR_get {ys : List Value} {lo i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : ewiR ys lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ hi : i < ys.length, x0 = ys[i] ∧ x1 = .int i := by
  obtain ⟨q, hq, -, hi, hg⟩ := hR
  cases hq
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  exact ⟨hi, hg.1, hg.2⟩

/-- 残した組の列のキーに NaN がなければ、作業用の Hash でキー `key`（Hash のキーにできる種類の値）を引ける。 -/
theorem uniq_hin_two {Z : List (Value × Value)} {key : Value} (hk : hashKeyLike key = true)
    (hnan : isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) :
    hashKeyIn (((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.snd).map (fun y => (y, .bool true))) key = true := by
  simp only [hashKeyIn, hk, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp]
  intro hn
  simp only [hasNaNKey, List.any_eq_false, List.mem_map]
  rintro _ ⟨y, ⟨q, hq, rfl⟩, rfl⟩
  simpa using hnan hn _ ((uniqByL_sublist _ _).subset hq)

/-- **`h` より後ろの番地の書き換えを足した `HeapUpd.trans`**: `h` から `W` だけを書き換えたヒープを、さらに `W'` だけ書き換えても、
`W'` の番地が `W` に入るか `h` より後ろなら、`h` から `W` だけを書き換えたもの。 -/
theorem HeapUpd.trans_ge {W W' : Nat → Prop} {h H1 H2 : Heap} (a : HeapUpd W h H1) (b : HeapUpd W' H1 H2)
    (hW : ∀ j, W' j → W j ∨ h.length ≤ j) : HeapUpd W h H2 :=
  ⟨Nat.le_trans a.1 b.1, fun i hi hw => by
    rw [b.2 i (Nat.lt_of_lt_of_le hi a.1) (fun h' => (hW i h').elim hw (by omega)), a.2 i hi hw]⟩

/-- **値を2つ渡す Enumerator の `uniq { ... }` の一般の仕様**: 番地 `a` の Enumerator が値を2つ渡すメソッドを覚えていて（`ValsTwo`）、
`%each_pack` が、ブロックが番地 `W0` と `uniq` が作る作業用の Hash・結果の配列（番地 `h.length`・`h.length + 1`）を書き換えてよく、
`break` か例外で抜けてよい形で `n` 個の値を順に渡し、回しているあいだだけ `h` の中の番地 `T` を書き換えるとする（`ChunkStopsET`）。
不変条件 `J` は `T` の番地の書き換え（とヒープの末尾への追加）で、`Q` は長さを変えない `T` の書き換えで崩れないこと。渡す値はどれも2要素の配列で（`hR2`）、`uniq` はそれを
分けて `yield(x0, x1)` でブロック `Y` に渡す。`i` 回目のブロックは、Hash のキーにできる種類の値 `key` を返して（NaN なら、それまでの
キーに NaN がない）不変条件 `J i Z`（`Z` はそれまでの「まとめた配列とキー」の組の列）を `J (i + 1) (Z ++ [(配列, key)])` に進めるか、
例外で抜けて `Q` を満たすとする。このとき `uniq { ... }` は、ブロックがどれも値を返せば、キーがはじめて出た位置のまとめた配列だけを
残した列 `(uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst` の新しい配列（番地 `h.length + 1`）を返して `J n Z`、例外で抜ければ
同じ例外で止まって `Q` を満たす。ブロックは `break` で抜けてもよく（`d` は呼び出し元より外の深さ）、そのとき `uniq` も同じ `break` で
止まって `Q` を満たす。`%each_pack` が `break` で抜けたあとも `T` を戻すなら（`ChunkStopsETB` の `B`）、止まったときのヒープは `h` から
`W0` だけを書き換えたもの（docs/decisions/2026-12-09-map-select-break.md）。
例外についても同じ（`ChunkStopsETX` の `X`。docs/decisions/2026-12-09-tmp-write-exc-restore.md）。 -/
theorem enumr_uniq_twoTX {B X : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsETX B X (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJT : ∀ i Z s (H : Heap), J i Z s → HeapUpd T s.heap H → J i Z { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s p x0 x1, J i Z s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ key s', Y [x0, x1] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(.ref "Array" p, key)]) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s' ∧ (X → HeapUpd W0 h s'.heap)) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hJh : ∀ i Z s (t : Heap), J i Z s → J i Z { s with heap := s.heap ++ t } :=
    fun i Z s t hJ => hJT i Z s _ hJ (HeapUpd.append _ _ _)
  have hv := hvt.denote_eq
  subst hst
  have hv' : ∀ call body c' E out fr, curRef E = some a → denote call (enumrValsE body) c' ⟨E, out, st.heap, fr⟩ =
      denote call body.splitYield c' ⟨E, out, st.heap, fr⟩ :=
    fun call body c' E out fr hE => hv _ _ _ _ hE rfl
  have hpr : (enumrValsE (enumUniqE.eachTo "%each_pack")).hasProcRet = false := by decide
  rw [enumUniqE_eq] at hpr
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrUniq]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumUniqE_eq, Methods.find?, withHomeO, catchRetO, hpr]
  simp [enumFoldE, enumEachE, Expr.eachTo, Expr.splitYield, denote, rubym, Env.set, selfKey, blockMarker, List.lookup, hv',
    curRef, ctorKey, selfVal, evalSelf, liftE, denoteArgs_nil, denoteArgs_cons, Env.lookup, bindO, hashLit, hashLitO,
    hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO [enumX] [enumX, enumY, cmpVar] _ = YB
  let L := st.heap.length
  let U : List (Value × Value) → List (Value × Value) := fun Z => uniqByL (keyNorm ∘ Prod.snd) Z
  let J' : Nat → St → Prop := fun i s => ∃ E F Z, s.frames = E :: F ∧ Z.length = i ∧
    UniqInv L (U Z) { env := E, out := s.out, heap := s.heap, frames := F } ∧ HeapUpd (fun j => W0 j ∨ T j) st.heap s.heap ∧
    J i Z { env := E, out := s.out, heap := s.heap, frames := F }
  let E0 : Env := [("%r", Value.ref "Array" (L + 1)), ("%s", Value.ref "Hash" L), ("%block", Value.bool true),
    ("self", Value.ref "Enumerator" a)]
  let S0 : St := { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0, .arr []], frames := E0 :: st.frames }
  have hJ'0 : J' 0 S0 := by
    refine ⟨E0, st.frames, [], rfl, rfl, ⟨by simp [S0, U, uniqByL, uniqByAcc, L], by simp [S0, U, uniqByL, uniqByAcc, L],
      rfl, rfl, rfl, rfl, rfl, rfl⟩, HeapUpd.append _ _ _, ?_⟩
    have := hJe _ _ _ E0 (hJh _ _ _ [.hash [] .nil 0, .arr []] hJ0)
    simpa [S0] using this
  have hJ'e : ∀ i s (e : Env), J' i s → J' i { s with env := e } := fun i s e h => h
  have hTL : ∀ j, T j → j < L := fun j hj => hT j hj
  have hJ'T : ∀ i s (H : Heap), J' i s → HeapUpd T s.heap H → J' i { s with heap := H } := by
    intro i s H ⟨E, F, Z, hF, hZ, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, hu, hJ⟩ hH
    refine ⟨E, F, Z, hF, hZ, ⟨?_, ?_, h2, h3, h4, h5, h6, h7⟩, hu.trans (hH.mono fun _ h => .inr h), hJT _ _ _ H hJ hH⟩
    · exact hH.getElem? (fun h => by have := hTL _ h; omega) h0
    · exact hH.getElem? (fun h => by have := hTL _ h; omega) h1
  let Q' : Error → St → Prop := fun e s => (∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∧
    ((∃ cl msg rv, e = .exc cl msg rv) ∨ ∃ d w, e = .brkOut d w ∧ d < st.frames.length)
  have hQ'T : ∀ e s (H : Heap), Q' e s → HeapUpd T s.heap H → H.length = s.heap.length → Q' e { s with heap := H } :=
    fun e s H ⟨hQ, he⟩ hu hl => ⟨fun E => hQT _ _ H (hQ E) hu hl, he⟩
  let WQ : Nat → Prop := fun j => W0 j ∨ j = st.heap.length ∨ j = st.heap.length + 1
  have hstep : ∀ i (_ : i < n) s v, J' i s → HeapUpd (fun j => WQ j ∨ T j) (st.heap ++ [.hash [] .nil 0, .arr []]) s.heap →
      R i s.heap v →
      (∃ v' s', YB [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd WQ s.heap s'.heap ∧ J' (i + 1) s') ∨
      (∃ d w s', YB [v] s = (.error (.brkOut d w), s') ∧ d < S0.frames.length ∧ (B → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', YB [v] s = (.error (.exc cl msg rv), s') ∧ (X → HeapUpd WQ s.heap s'.heap) ∧
        ∀ E : Env, Q' (.exc cl msg rv) { s' with env := E }) := by
    intro i hi s v ⟨E, F, Z, hF, hZ, hI, hu, hJs'⟩ _ hR
    obtain ⟨p, x0, x1, rfl, hp⟩ := hR2 _ _ _ hR
    have hJ1 : J i Z { env := E.set "%x" (.ref "Array" p), out := s.out, heap := s.heap, frames := F } := hJe _ _ _ _ hJs'
    rcases hY i hi Z _ p x0 x1 hJ1 hu hR hp with ⟨key, s1, hY1, he1, hu1, hk, hnan, hJ2⟩ | ⟨d, w, s1, hY1, hd, hB2, hQ⟩ |
      ⟨cl, msg, rv, s1, hY1, hX2, hQ⟩
    · left
      have hsl : L ≤ s.heap.length := hu.1
      have hu0 : HeapUpd W0 (s.heap.take L) s.heap :=
        ⟨by simp; omega, fun j hj _ => by
          have hjL : j < L := by simp at hj; omega
          simp [hjL]⟩
      have hl0 : (s.heap.take L).length = L := by simp; omega
      obtain ⟨v, s2, hrun, hI2, -, huQ, hJ3⟩ := uniq_two_step (call := table ms (k + 4))
        (c := { mode := c.mode, fuel := c.fuel, blk := some Y }) rfl (W := W0) (H0 := s.heap.take L) (L := L)
        (by omega) (fun j hj => by rw [hl0]; exact hW0 j hj)
        (J (i + 1) (Z ++ [(.ref "Array" p, key)])) (hJe _ _) (hJs _ _) hI hu0 hp (uniq_hin_two hk hnan) hY1 he1 hu1 hJ2
      refine ⟨v, { s2 with env := s.env, frames := s2.env :: s2.frames }, ?_, rfl, ?_, s2.env, s2.frames,
        Z ++ [(.ref "Array" p, key)], rfl, by simp [hZ], ?_,
        hu.trans_ge huQ (fun j hj => hj.elim (fun hj => .inl (.inl hj))
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega)))), hJ3⟩
      · subst hYB; exact yieldBlkO_of_blockO hF hrun
      · exact huQ
      · simpa [U, uniqByL_snoc, uniqStep] using hI2
    · right; left
      obtain ⟨-, -, -, -, hm, -, -, -⟩ := hI
      have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      refine ⟨d, w, { s1 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s1.env :: s1.frames }, ?_,
        by simp [S0]; omega, fun hb => (hB2 hb).mono fun _ h => .inl h,
        fun E' => ⟨fun E'' => by simpa using hQ E'', .inr ⟨d, w, rfl, hd⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      have hp' : arrGet ({ s with env := E.set "%x" (.ref "Array" p), frames := F } : St).heap p = some [x0, x1] := hp
      simp [uniqBodyE, Expr.splitYield, enumPushE, bindParams, yieldArgs_one, rubym, enumX, enumY, enumS, enumR, cmpVar,
        denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO,
        dispatch_array]
      simp [arraySendO_get0 hp', bindO, lookup_set_self, dispatch_array, arraySendO_get1 hp', hm1, hY1, handleO, excO]
    · right; right
      obtain ⟨-, -, -, -, hm, -, -, -⟩ := hI
      have hm1 : List.lookup blockMarker (E.set "%x" (.ref "Array" p)) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      refine ⟨cl, msg, rv, { s1 with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s1.env :: s1.frames }, ?_,
        fun hx => (hX2 hx).mono fun _ h => .inl h, fun E' => ⟨fun E'' => by simpa using hQ E'', .inl ⟨cl, msg, rv, rfl⟩⟩⟩
      subst hYB
      rw [yieldBlkO_cons hF]
      have hp' : arrGet ({ s with env := E.set "%x" (.ref "Array" p), frames := F } : St).heap p = some [x0, x1] := hp
      simp [uniqBodyE, Expr.splitYield, enumPushE, bindParams, yieldArgs_one, rubym, enumX, enumY, enumS, enumR, cmpVar,
        denoteArgs_cons, denoteArgs_nil, denote, var, blockGivenM_run, hm1, env_lookup_eq, lookup_set_self, yieldM, yieldO,
        dispatch_array]
      simp [arraySendO_get0 hp', bindO, lookup_set_self, dispatch_array, arraySendO_get1 hp', hm1, hY1, handleO, excO]
  obtain ⟨r, s', hrun, hcase⟩ := hpack YB S0 J' Q' (hP _ rfl) (HeapUpd.refl _ _) hJ'e hJ'T hQ'T hJ'0 hstep
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  rcases hcase with ⟨v', rfl, he', hu, E, F, Z, hF, hZ, hI, hu', hJn⟩ | ⟨e, rfl, ⟨hQ, he⟩, hB, hX⟩
  · have hcb := callBlockO_ok (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun hF
    erw [hcb]
    obtain ⟨-, hL1, hr, -⟩ := hI
    simp only [hr]
    refine ⟨_, _, rfl, .inl ⟨rfl, rfl, Z, hZ, ?_, (HeapUpd.append W0 st.heap _).trans_ge hu (fun j hj => hj.elim .inl
      (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega)))), ?_⟩⟩
    · simp [arrGet, hL1, U, L]
    · have := hJe _ _ _ st.env hJn
      simpa using this
  · rcases he with ⟨cl, msg, rv, rfl⟩ | ⟨d, w, rfl, hd⟩
    · have hcb := callBlockO_exc (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun
      erw [hcb]
      simp only [excFix_exc]
      refine ⟨_, _, rfl, .inr (.inl ⟨cl, msg, rv, rfl, ?_, fun hx => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E0)
      · exact (HeapUpd.append W0 st.heap _).trans_ge (hX hx cl msg rv rfl) (fun j hj => hj.elim .inl
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega))))
    · have hcb := callBlockO_brkOut_ne (st := St.mk E0 st.out (st.heap ++ [.hash [] .nil 0, .arr []]) st.frames) hrun
        (Nat.ne_of_lt hd)
      erw [hcb]
      refine ⟨_, _, rfl, .inr (.inr ⟨d, w, rfl, hd, ?_, fun hb => ?_⟩)⟩
      · simpa [popFrameSt] using hQ (s'.frames.headD E0)
      · exact (HeapUpd.append W0 st.heap _).trans_ge (hB hb d w rfl) (fun j hj => hj.elim .inl
          (fun hj => .inr (hj.elim (fun h => Nat.le_of_eq h.symm) (fun h => by omega))))



/-- **`enumr_uniq_twoTX` の `X` が偽の場合**（`break` のあとだけ `T` が戻る形。`chunkStopsETX_of_B`）。 -/
theorem enumr_uniq_twoTB {B : Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsETB B (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJT : ∀ i Z s (H : Heap), J i Z s → HeapUpd T s.heap H → J i Z { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s p x0 x1, J i Z s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ key s', Y [x0, x1] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(.ref "Array" p, key)]) s') ∨
      (∃ d w s', Y [x0, x1] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ (B → HeapUpd W0 s.heap s'.heap) ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s') ∨
        (∃ d w, r = .error (.brkOut d w) ∧ d < st.frames.length ∧ Q (.brkOut d w) s' ∧ (B → HeapUpd W0 h s'.heap))) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_uniq_twoTX (X := False) hms hvt hW0 hT hP (chunkStopsETX_of_B hpack) hR2 Y st J Q hst hJe hJT hQT hJs hJ0
    (fun i hi Z s p x0 x1 hJ hu hR hp => (hY i hi Z s p x0 x1 hJ hu hR hp).imp id (Or.imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => ⟨cl, msg, rv, s', h1, False.elim, hQ⟩)))
  exact ⟨r, s', hrun, hc.imp id (Or.imp (fun ⟨cl, msg, rv, h1, hQ, _⟩ => ⟨cl, msg, rv, h1, hQ⟩) id)⟩

/-- **値を2つ渡す Enumerator の `uniq { ... }` の一般の仕様**: `enumr_uniq_twoTB` の `B` が偽で、ブロックが `break` で抜けない形。
`%each_pack` は回しているあいだだけ `h` の中の番地 `T` を書き換えてよい（`ChunkStopsET`）。 -/
theorem enumr_uniq_twoT {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 T : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length) (hT : ∀ j, T j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsET (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1) T
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJT : ∀ i Z s (H : Heap), J i Z s → HeapUpd T s.heap H → J i Z { s with heap := H })
    (hQT : ∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s p x0 x1, J i Z s → HeapUpd (fun j => W0 j ∨ T j) h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ key s', Y [x0, x1] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(.ref "Array" p, key)]) s') ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) := by
  obtain ⟨r, s', hrun, hc⟩ := enumr_uniq_twoTB (B := False)
    (Q := fun e s => (∃ cl m rv, e = .exc cl m rv) ∧ Q e s) hms hvt hW0 hT hP (chunkStopsETB_of_ET hpack) hR2 Y st J
    hst hJe hJT (fun e s H hQ hu hl => ⟨hQ.1, hQT e s H hQ.2 hu hl⟩) hJs hJ0
    (fun i hi Z s p x0 x1 hJ hu hR hp => (hY i hi Z s p x0 x1 hJ hu hR hp).imp id
      (fun ⟨cl, msg, rv, s', h1, hQ⟩ => .inr ⟨cl, msg, rv, s', h1, fun E => ⟨⟨cl, msg, rv, rfl⟩, hQ E⟩⟩))
  refine ⟨r, s', hrun, ?_⟩
  rcases hc with hc | ⟨cl, msg, rv, h1, _, hQ⟩ | ⟨d, w, _, _, ⟨⟨_, _, _, he⟩, _⟩, _⟩
  · exact .inl hc
  · exact .inr ⟨cl, msg, rv, h1, hQ⟩
  · cases he

/-- **値を2つ渡す Enumerator の `uniq { ... }` の一般の仕様（回しているあいだに書き換える番地がない形）**: `enumr_uniq_twoT` の
`T` が空の場合（`chunkStopsET_of_E`）。 -/
theorem enumr_uniq_two {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    {W0 : Nat → Prop} {P : St → Prop}
    (hms : NoDef ms "Enumerator#uniq&") (hvt : ValsTwo h a) (hW0 : ∀ j, W0 j → j < h.length)
    (hP : ∀ s : St, s.heap = h ++ [.hash [] .nil 0, .arr []] → P s)
    (hpack : ChunkStopsE (fun j => W0 j ∨ j = h.length ∨ j = h.length + 1)
      (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      P (h ++ [.hash [] .nil 0, .arr []]) n R)
    (hR2 : ∀ i H v, R i H v → ∃ p x0 x1, v = .ref "Array" p ∧ arrGet H p = some [x0, x1])
    (Y : Blk) (st : St) (J : Nat → List (Value × Value) → St → Prop) (Q : Error → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i Z s (e : Env), J i Z s → J i Z { s with env := e })
    (hJh : ∀ i Z s (t : Heap), J i Z s → J i Z { s with heap := s.heap ++ t })
    (hJs : ∀ i Z s j o, J i Z s → (j = h.length ∨ j = h.length + 1) → J i Z { s with heap := s.heap.set j o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) Z s p x0 x1, J i Z s → HeapUpd W0 h s.heap → R i s.heap (.ref "Array" p) →
      arrGet s.heap p = some [x0, x1] →
      (∃ key s', Y [x0, x1] s = (.ok key, s') ∧ s'.env = s.env ∧ HeapUpd W0 s.heap s'.heap ∧ hashKeyLike key = true ∧
        (isNaNKey key = true → ∀ z ∈ Z, isNaNKey z.2 = false) ∧ J (i + 1) (Z ++ [(.ref "Array" p, key)]) s') ∨
      (∃ cl msg rv s', Y [x0, x1] s = (.error (.exc cl msg rv), s') ∧ ∀ E : Env, Q (.exc cl msg rv) { s' with env := E })) :
    ∃ r s', table ms (k + 5) (blockName "Enumerator#uniq") [.ref "Enumerator" a] { c with blk := some Y } st = (r, s') ∧
      ((∃ Z : List (Value × Value), r = .ok (.ref "Array" (h.length + 1)) ∧ s'.env = st.env ∧ Z.length = n ∧
          arrGet s'.heap (h.length + 1) = some ((uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst) ∧
          HeapUpd W0 h s'.heap ∧ J n Z s') ∨
        (∃ cl msg rv, r = .error (.exc cl msg rv) ∧ Q (.exc cl msg rv) s')) :=
  enumr_uniq_twoT (T := fun _ => False) hms hvt hW0 (fun _ h => h.elim) hP (chunkStopsET_of_E hpack) hR2 Y st J Q hst hJe
    (fun i Z s H hJ hu => by obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu; exact hJh i Z s t hJ)
    (fun e s H hQ hu hl => by
      obtain ⟨t, rfl⟩ := heapUpd_false_iff.1 hu
      obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simpa using hQ) hJs hJ0
    (fun i hi Z s p x0 x1 hJ hu => hY i hi Z s p x0 x1 hJ (hu.mono fun _ h => h.elim id False.elim))

end SpinelSem
