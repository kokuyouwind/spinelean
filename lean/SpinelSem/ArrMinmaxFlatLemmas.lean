import SpinelSem.BlockSplatLemmas
import SpinelSem.FoldLemmas
import SpinelSem.RangeHashWhileLemmas
import SpinelSem.ReverseEachLemmas

/-!
# 組み込みの Array の `minmax`（整数・文字列の配列）と `flat_map` の一般の仕様

docs/decisions/2026-12-16-enumerable-defs-minmax.md。Spinel の builtins/enumerable.rb の定義と比べるために、組み込みの
Enumerable の本体（`builtinEnumTable` の `Array#minmax`・`Array#flat_map`）が動かすメソッドの結果を具体的に書く。

- `lookup_filter_keep`: 名前 `y` を残す `filter` は `y` の引き方を変えない
- `arr_concat_run`: 配列の `concat(ys)`（引数1つ）は、受け手の配列の後ろに `ys` の要素を足して受け手を返す
- `concat_loop_run`: 組み込みの `flat_map` の本体が配列を足すのに使う while（`enumConcatE`）は、`ys` の要素を順に `<<` で足す
- `FlatPiece`: `flat_map` のブロックの値の足し方（配列ならその要素、`Array` でない値ならその値1つ）
- `FlatPieceAt`: ヒープを伸ばすブロックの値の足し方（もとのヒープについて `FlatPiece` か、ブロックが足した配列の要素）
- `arr_flat_map_grow_call`: ブロックが環境と出力を変えずにヒープの後ろに `ext x` を足して値を返し、その値が `FlatPieceAt` で
  決まる列なら、その列をつないだ新しい配列（ブロックが足したものはその後ろに並ぶ）
- `arr_flat_map_call`: ブロックが状態を変えずに値 `q x` を返し、その値がいまのヒープの配列か `Array` でない値なら、
  `FlatPiece` で決まる列をつないだ新しい配列（`arr_flat_map_grow_call` の系）
- `arr_minmax_call`: 整数の配列の `minmax`（ブロックなし）は `[min, max]` の新しい配列
- `arr_minmax_strs_call`: 空でない文字列の配列の `minmax`（ブロックなし）は `[strsMin, strsMax]` の新しい配列
-/

namespace SpinelSem

instance instEnumBuiltinArrayConcat : EnumBuiltin "Array" "concat" false := ⟨by decide, by decide⟩

theorem arr_concat_run {mode : IntMode} {st : St} {a b : Nat} {xs ys : List Value} (ha : arrGet st.heap a = some xs)
    (hb : arrGet st.heap b = some ys) :
    arraySendO mode a "concat" [.ref "Array" b] st = (.ok (.ref "Array" a), st.setHeap a (.arr (xs ++ ys))) := by
  have e : arraySendO mode a "concat" [.ref "Array" b] st = arraySendRest mode a xs "concat" [.ref "Array" b] st := by
    simp only [arraySendO, ha]; rfl
  rw [e]
  have e2 : arraySendRest mode a xs "concat" [.ref "Array" b] st =
      (match arrArgs st.heap [.ref "Array" b] with
       | some yss => (.ok (.ref "Array" a), st.setHeap a (.arr (xs ++ yss.flatten)))
       | none => (.error (.outOfModel "Array#concat with an argument other than an Array"), st)) := rfl
  rw [e2]
  simp [arrArgs, hb]

/-- `flat_map` のブロックの値 `v` の取り込み方: 配列 `ys`（番地 `a`）なら要素を、`Array` でない値ならその値1つを足す。 -/
def FlatPiece (h : Heap) (v : Value) (ys : List Value) : Prop :=
  (∃ a, v = .ref "Array" a ∧ arrGet h a = some ys) ∨ (isAV v "Array" = false ∧ ys = [v])

theorem concat_loop_run {T : Callee} {c : Ctx} {s : St} {a R : Nat} {ys acc : List Value}
    (hy : List.lookup enumY s.env = some (.ref "Array" a)) (hr : List.lookup enumR s.env = some (.ref "Array" R))
    (ha : arrGet s.heap a = some ys) (hR : arrGet s.heap R = some acc) (haR : a ≠ R)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    denote T (enumConcatE enumR enumY) c s =
      (.ok .nil, { s with env := s.env.set enumJ (.int ys.length), heap := s.heap.set R (.arr (acc ++ ys)) }) := by
  simp [enumConcatE, denote, rubym, enumPushE]
  have hRl := arrGet_lt hR
  have hfits := fits_of_n hmode
  let P : Nat → St → Prop := fun j t => t.env = s.env.set enumJ (.int j) ∧
    t.heap = s.heap.set R (.arr (acc ++ ys.take j)) ∧ t.out = s.out ∧ t.frames = s.frames
  simp only [whileM]
  generalize hW : whileLoop _ _ _ _ _ = Wr
  obtain ⟨r, s', hr', hcase⟩ : ∃ r s', Wr = (r, s') ∧ ((r = .ok .nil ∧ P ys.length s') ∨ (∃ e, r = .error e ∧ False)) := by
    rw [← hW]
    refine whileLoop_count_err P (P ys.length) (fun _ _ => False) ?_ c.fuel 0 _ (Nat.zero_le _) (by omega)
      ⟨rfl, ?_, rfl, rfl⟩
    · intro j t hj ⟨he, hh, ho, hf⟩
      have hya : arrGet t.heap a = some ys := by rw [hh, arrGet_set_ne (Ne.symm haR)]; exact ha
      have hRa : arrGet t.heap R = some (acc ++ ys.take j) := by rw [hh, arrGet_set_self hRl]
      have hyj : List.lookup enumY t.env = some (.ref "Array" a) := by rw [he, lookup_set_ne _ _ (by decide)]; exact hy
      have hrj : List.lookup enumR t.env = some (.ref "Array" R) := by rw [he, lookup_set_ne _ _ (by decide)]; exact hr
      have hjj : List.lookup enumJ t.env = some (.int j) := by rw [he, lookup_set_self]
      obtain ⟨te, to, th, tf⟩ := t
      dsimp only at he hh ho hf hya hRa hyj hrj hjj
      refine ⟨.bool (decide ((j : Int) < ys.length)), ⟨te, to, th, tf⟩, ?_, ?_, ?_⟩
      · simp [rubym, var, Env.lookup, hjj, hyj, denoteArgs_nil, dispatch_array, arraySendO, hya, binop, binopO, evalBinOp_lt]
      · intro hjl
        refine ⟨by simp; omega, Or.inl ⟨.int ((j : Int) + 1), ⟨te.set enumJ (.int ((j : Int) + 1)), to, th.set R (.arr (acc ++ ys.take j ++ [ys[j]])), tf⟩, ?_, ?_⟩⟩
        · have hf1 : Fits c.mode ((j : Int) + 1) := by have := hfits (j + 1) (by omega); simpa using this
          have hneg : ¬ ((j : Int) < 0) := by omega
          have hjl' : (j : Int) < ys.length := by omega
          simp [rubym, var, Env.lookup, hjj, hyj, hrj, denoteArgs_nil, denoteArgs_cons, denote, dispatch_array, arraySendO, hya,
            binop, binopO, evalBinOp_add hf1, lit_run, arrIndex, normIndex, hRa, St.setHeap, hjl, hjl', bindO, hneg]
        · refine ⟨by simp [he, Env.set_set], ?_, ho, hf⟩
          dsimp only
          rw [hh, List.set_set]
          rw [List.take_add_one, List.getElem?_eq_getElem hjl]
          simp
      · intro hjn
        subst hjn
        exact ⟨by simp, he, hh, ho, hf⟩
    · rw [List.take_zero, List.append_nil]
      have hg : s.heap[R]? = some (.arr acc) := by
        unfold arrGet at hR; split at hR <;> simp_all
      have hg' : s.heap[R] = .arr acc := by simpa [List.getElem?_eq_getElem hRl] using hg
      exact (by rw [← hg', List.set_getElem_self])
  rw [hr']
  rcases hcase with ⟨rfl, he, hh, ho, hf⟩ | ⟨e, -, hF⟩
  · cases s'; simp_all [List.take_length]
  · exact hF.elim

theorem heap_set_mid (h E : Heap) (o o' : HeapObj) : (h ++ [o] ++ E).set h.length o' = h ++ [o'] ++ E := by
  simp

theorem cons_eq_mid (h E : Heap) (o : HeapObj) : h ++ o :: E = h ++ [o] ++ E := by simp

theorem arrGet_ext (h E : Heap) (j : Nat) : arrGet (h ++ E) (h.length + j) = arrGet E j := by
  simp [arrGet, List.getElem?_append_right]

/-- ヒープを `ext` だけ伸ばすブロックの値 `v`（伸ばす前のヒープの長さを `L` とする）の `flat_map` での取り込み方:
もとのヒープ `h0` について `FlatPiece` か、ブロックが足した `ext` の `j` 番目の配列 `ys`。 -/
def FlatPieceAt (h0 : Heap) (ext : Heap) (L : Nat) (v : Value) (ys : List Value) : Prop :=
  FlatPiece h0 v ys ∨ (∃ j, v = .ref "Array" (L + j) ∧ arrGet ext j = some ys)

/-- 名前 `y` を残す `filter` は `y` の引き方を変えない。 -/
theorem lookup_filter_keep (l : Env) (y : String) (p : String × Value → Bool) (hp : ∀ v, p (y, v) = true) :
    List.lookup y (l.filter p) = List.lookup y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    by_cases hk : y = k
    · subst hk; simp [List.filter, hp, List.lookup]
    · have hb : (y == k) = false := by simpa using hk
      cases hpk : p (k, v) <;> simp [List.filter, hpk, List.lookup, ih, hb]

theorem builtinEnumTarget_arrFlatMap :
    builtinEnumTarget? "Array#flat_map&" = some (enumrWrapM "Array" (enumMethod "Array" "flat_map" [] [] (enumNeedBlockE "flat_map"
      (enumFoldE (.arr []) (.seq (.assign enumY (.yield [.var enumX]))
        (.ite (.isA (.var enumY) "Array") (enumConcatE enumR enumY) (enumPushE enumR (.var enumY))))))), true) := by
  kernel_rfl

theorem arr_flat_map_grow_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Nat → Value}
    {pc : Value → List Value} {ext : Value → Heap}
    (hms : NoDef ms "Array#flat_map&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x s.heap.length), { s with heap := s.heap ++ ext x }))
    (hp : ∀ x ∈ xs, ∀ L, FlatPieceAt st.heap (ext x) L (q x L) (pc x)) (hpl : ∀ x ∈ xs, (pc x).length < c.fuel)
    (hmode : c.mode = .cruby ∨ ∀ x ∈ xs, (pc x).length < 9223372036854775807) :
    table ms (k + 2) (blockName (methodKey "Array" "flat_map")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.map pc).flatten] ++ (xs.map ext).flatten }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrFlatMap, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let H := st.heap.length
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.map pc).flatten] ++ (xs.map ext).flatten ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" H), ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.map pc).take i).flatten] ++ ((xs.take i).map ext).flatten ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hm hx hy hcv
      subst hsh hso hsf
      generalize hF : ((xs.map pc).take i).flatten = F
      generalize hE : ((xs.take i).map ext).flatten = Ei
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      generalize hL : (st.heap ++ [HeapObj.arr F] ++ Ei).length = L
      have hHL : H < L := by rw [← hL]; simp [H]
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" ((se.set "%x" xs[i]).set "%y" (q xs[i] L)) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ HeapObj.arr F :: Ei, st.frames⟩ =
          (.ok (q xs[i] L), ⟨e, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩) := by
        intro e; rw [hq _ hxi ⟨e, _, _, _⟩ rfl]; simp [← hL]
      have hA : ((xs.map pc).take (i + 1)).flatten = F ++ pc xs[i] := by
        rw [← hF, take_succ_snoc (by simpa using hi), List.flatten_append]; simp
      have hB' : ((xs.take (i + 1)).map ext).flatten = Ei ++ ext xs[i] := by
        rw [← hE, take_succ_snoc hi]; simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
      have hP : (∃ a, q xs[i] L = .ref "Array" a ∧ a ≠ H ∧
            arrGet (st.heap ++ [.arr F] ++ (Ei ++ ext xs[i])) a = some (pc xs[i])) ∨
          (isAV (q xs[i] L) "Array" = false ∧ pc xs[i] = [q xs[i] L]) := by
        rcases hp _ hxi L with (⟨a, hqa, hya⟩ | hna) | ⟨j, hqa, hj⟩
        · have hal := arrGet_lt hya
          refine .inl ⟨a, hqa, by simp [H]; omega, ?_⟩
          rw [List.append_assoc]; exact arrGet_append_list hya _
        · exact .inr hna
        · refine .inl ⟨L + j, hqa, by omega, ?_⟩
          rw [← List.append_assoc, ← hL, arrGet_ext]; exact hj
      rcases hP with ⟨a, hqa, haH, hya'⟩ | ⟨hna, hpc⟩
      · have hmd : c.mode = .cruby ∨ (pc xs[i]).length < 9223372036854775807 := by
          rcases hmode with h | h
          · exact .inl h
          · exact .inr (h _ hxi)
        have hcl : ∀ E, List.lookup enumY E = some (.ref "Array" a) → List.lookup enumR E = some (.ref "Array" H) →
            denote (table ms (k + 1)) (enumConcatE "%r" "%y") c ⟨E, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩ =
            (.ok .nil, ⟨Env.set E enumJ (Value.int ((pc xs[i]).length : Int)), st.out, st.heap ++ HeapObj.arr (F ++ pc xs[i]) :: (Ei ++ ext xs[i]), st.frames⟩) := by
          intro E hyE hrE
          rw [cons_eq_mid st.heap _ (.arr F), cons_eq_mid st.heap _ (.arr (F ++ pc xs[i]))]
          show denote _ (enumConcatE enumR enumY) _ _ = _
          rw [concat_loop_run hyE hrE hya' (arrGet_mid _ _ _) haH (hpl _ hxi) hmd]
          simp only [heap_set_mid, H]
        rw [hqa] at hq' hr1
        have hisa : ∀ h : Heap, isAVH h (.ref "Array" a) "Array" = true := fun h => by
          rw [isAVH_reserved h _ (by decide)]; rfl
        have hyE : List.lookup enumY ((se.set "%x" xs[i]).set "%y" (.ref "Array" a)) = some (.ref "Array" a) := by
          simp [enumY, lookup_set_self]
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          handleO, excO, enumX, enumY, cmpVar, denote, denoteArgs_cons, denoteArgs_nil, isAM_run, hisa, hcl _ hyE hr1]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hA, hB']; simp
        all_goals (simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr, enumJ]; try (simp [blockMarker] at hm ⊢; exact hm))
      · have hisa : ∀ h : Heap, isAVH h (q xs[i] L) "Array" = false := fun h => by
          rw [isAVH_reserved h _ (by decide)]; exact hna
        have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" H) "<<" [q xs[i] L] c
            ⟨E, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩ =
            (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ HeapObj.arr (F ++ [q xs[i] L]) :: (Ei ++ ext xs[i]), st.frames⟩) := by
          intro E; rw [cons_eq_mid st.heap _ (.arr F), cons_eq_mid st.heap _ (.arr (F ++ [q xs[i] L]))]; rw [dispatch_array, arr_shovel_run rfl (arrGet_mid _ _ _)]; simp only [St.setHeap, H, heap_set_mid]
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          handleO, excO, enumX, enumY, cmpVar, denote, denoteArgs_cons, denoteArgs_nil, isAM_run, hisa, hr1, hpR]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hA, hB', hpc]; simp
        all_goals (simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; try (simp [blockMarker] at hm ⊢; exact hm))
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by
        show arrGet _ b = _; rw [hI.1, List.append_assoc]; exact arrGet_append_list ha _) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H, rubym]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, List.lookup, blockMarker, selfKey] at h1 ⊢
  have hpr : (enumConcatE enumR enumY).hasProcRet = false := by decide
  have hpr2 : (enumrNewE "flat_map" Expr.nil).hasProcRet = false := by decide
  simp only [hpr, hpr2]
  rw [h1]; cases st; simp_all [H]

/-- 状態を変えないブロックは、何も足さずにヒープを伸ばすブロック。 -/
theorem flat_pure_grow {xs : List Value} {st : St} {ub : Blk} {q : Value → Value} {pc : Value → List Value}
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hp : ∀ x ∈ xs, FlatPiece st.heap (q x) (pc x)) :
    (∀ x ∈ xs, ∀ s, s.frames = st.frames →
      ub [x] s = (.ok ((fun x _ => q x) x s.heap.length), { s with heap := s.heap ++ (fun _ => ([] : Heap)) x })) ∧
    (∀ x ∈ xs, ∀ L, FlatPieceAt st.heap ((fun _ => ([] : Heap)) x) L ((fun x _ => q x) x L) (pc x)) :=
  ⟨fun x hx s hs => by rw [hq x hx s hs]; simp, fun x hx _ => .inl (hp x hx)⟩

theorem arr_flat_map_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    {pc : Value → List Value}
    (hms : NoDef ms "Array#flat_map&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hp : ∀ x ∈ xs, FlatPiece st.heap (q x) (pc x)) (hpl : ∀ x ∈ xs, (pc x).length < c.fuel)
    (hmode : c.mode = .cruby ∨ ∀ x ∈ xs, (pc x).length < 9223372036854775807) :
    table ms (k + 2) (blockName (methodKey "Array" "flat_map")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.map pc).flatten] }) := by
  obtain ⟨hq', hp'⟩ := flat_pure_grow hq hp
  rw [arr_flat_map_grow_call hms hc ha hfuel hq' hp' hpl hmode]; simp

theorem builtinEnumTarget_arrMinmax :
    builtinEnumTarget? "Array#minmax" = some (enumrWrapM "Array" (enumMinmaxM "Array" true), false) := by
  kernel_rfl

theorem hasProcRet_arrMinmaxE : (enumMinmaxE true "Array").hasProcRet = false := by decide

theorem evalSend_nil_spinel (m : IntMode) : evalSend m .nil "%spinel" [] = .ok (.bool (decide (m = .spinel))) := by
  cases m <;> rfl

/-- `min`・`max` が値だけから決まる配列は、Spinel モードの `minmax` でも要素の `<=>` を呼ばない。 -/
theorem dispatch_minmax_own {call : Callee} {b : Nat} {c : Ctx} {st : St} {lo hi : Value} {xs : List Value}
    (ha : arrGet st.heap b = some xs) (hr : objCmpRoute [] (arrGet st.heap b) = false)
    (hlo : arraySendO c.mode b "min" [] st = (.ok lo, st)) (hhi : arraySendO c.mode b "max" [] st = (.ok hi, st)) :
    dispatch call (.ref "Array" b) "%obj_cmp" [.sym "minmax_own", .nil, .nil] c st = (.ok (.bool false), st) := by
  rw [ha] at hr
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objOrderO, ha, hr, hlo, hhi]

theorem arr_minmax_call {ms : Methods} {k b : Nat} {ns : List Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#minmax") (ha : arrGet st.heap b = some (ints ns)) :
    table ms (k + 2) (methodKey "Array" "minmax") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [intsMin ns, intsMax ns]] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMinmax, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, methodKey, List.find?, enumMinmaxM, enumMethod, withHomeO, catchRetO,
    Expr.hasProcRet, Expr.hasProcRetList, hasProcRet_arrMinmaxE]
  have hr : objCmpRoute [] (arrGet st.heap b) = false := objCmpRoute_ints [] (by simpa [ints] using ha)
  have hmin : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "min" [] c ⟨E, o, st.heap, fr⟩ =
      (.ok (intsMin ns), ⟨E, o, st.heap, fr⟩) := by
    intro E o fr; rw [dispatch_array_cmp (st := ⟨E, o, st.heap, fr⟩) _ _ (Or.inl rfl) [] hr, arr_min_run (st := ⟨E, o, st.heap, fr⟩) ha, aryOrderO_ok]
  have hmax : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "max" [] c ⟨E, o, st.heap, fr⟩ =
      (.ok (intsMax ns), ⟨E, o, st.heap, fr⟩) := by
    intro E o fr; rw [dispatch_array_cmp (st := ⟨E, o, st.heap, fr⟩) _ _ (Or.inr (Or.inl rfl)) [] hr, arr_max_run (st := ⟨E, o, st.heap, fr⟩) ha, aryOrderO_ok]
  have hown : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "%obj_cmp" [.sym "minmax_own", .nil, .nil] c ⟨E, o, st.heap, fr⟩ =
      (.ok (.bool false), ⟨E, o, st.heap, fr⟩) := fun E o fr =>
    dispatch_minmax_own (st := ⟨E, o, st.heap, fr⟩) ha hr (arr_min_run (st := ⟨E, o, st.heap, fr⟩) ha) (arr_max_run (st := ⟨E, o, st.heap, fr⟩) ha)
  by_cases hs : c.mode = .spinel <;>
  simp [denote, rubym, blockGivenM_run, List.lookup, blockMarker, selfKey, selfVal, evalSelf, liftE,
    denoteArgs_nil, denoteArgs_cons, hmin, hmax, hown, arrLit, allocO, bindO, enumR, Env.set, evalSend_nil_spinel, hs, Value.truthy]

theorem arr_minmax_strs_call {ms : Methods} {k b : Nat} {s0 : String} {ss : List String} {c : Ctx} {st : St}
    (hms : NoDef ms "Array#minmax") (ha : arrGet st.heap b = some (strVals (s0 :: ss))) :
    table ms (k + 2) (methodKey "Array" "minmax") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [strsMin (s0 :: ss), strsMax (s0 :: ss)]] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMinmax, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, methodKey, List.find?, enumMinmaxM, enumMethod, withHomeO, catchRetO,
    Expr.hasProcRet, Expr.hasProcRetList, hasProcRet_arrMinmaxE]
  have hr : objCmpRoute [] (arrGet st.heap b) = false := by simp [ha, objCmpRoute, strVals, Value.isUserObj]
  have hmin : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "min" [] c ⟨E, o, st.heap, fr⟩ =
      (.ok (strsMin (s0 :: ss)), ⟨E, o, st.heap, fr⟩) := by
    intro E o fr; rw [dispatch_array_cmp (st := ⟨E, o, st.heap, fr⟩) _ _ (Or.inl rfl) [] hr, arr_min_strs_run (st := ⟨E, o, st.heap, fr⟩) ha, aryOrderO_ok]
  have hmax : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "max" [] c ⟨E, o, st.heap, fr⟩ =
      (.ok (strsMax (s0 :: ss)), ⟨E, o, st.heap, fr⟩) := by
    intro E o fr; rw [dispatch_array_cmp (st := ⟨E, o, st.heap, fr⟩) _ _ (Or.inr (Or.inl rfl)) [] hr, arr_max_strs_run (st := ⟨E, o, st.heap, fr⟩) ha, aryOrderO_ok]
  have hown : ∀ E o fr, dispatch (table ms (k + 1)) (.ref "Array" b) "%obj_cmp" [.sym "minmax_own", .nil, .nil] c ⟨E, o, st.heap, fr⟩ =
      (.ok (.bool false), ⟨E, o, st.heap, fr⟩) := fun E o fr =>
    dispatch_minmax_own (st := ⟨E, o, st.heap, fr⟩) ha hr (arr_min_strs_run (st := ⟨E, o, st.heap, fr⟩) ha) (arr_max_strs_run (st := ⟨E, o, st.heap, fr⟩) ha)
  by_cases hs : c.mode = .spinel <;>
  simp [denote, rubym, blockGivenM_run, List.lookup, blockMarker, selfKey, selfVal, evalSelf, liftE,
    denoteArgs_nil, denoteArgs_cons, hmin, hmax, hown, arrLit, allocO, bindO, enumR, Env.set, evalSend_nil_spinel, hs, Value.truthy]

end SpinelSem
