import SpinelSem.ObjectLemmas
import SpinelSem.PredIndexLemmas

/-!
# Array#==（別の番地の配列どうしを要素で比べる）と、Hash の `find_index([k, v])` の一般の仕様

docs/decisions/2026-12-03-array-eq.md。意味論の `eqH` が、別の番地の配列どうしを要素ごとに比べるようになった
（CRuby の `rb_ary_equal`）。ここでは:

- `PlainV`: `==` が値の等しさで決まる値（Integer・true/false・nil・String・Symbol・Integer の Range）
- `eqH_plain`・`eqH_arr_plain`: 要素がどれも `PlainV` の配列どうしの `==` は、中身のリストの等しさ
- `binopM_arr_eq`: Ruby の `a == b`（配列どうし）の値
- `hash_find_index_val_call`: 組み込みの Hash の `find_index(obj)`（値を渡す形）の一般の仕様
- `hash_find_index_pair_call`: `obj` が組の配列 `[k, v]` で、キーと値がどれも `PlainV` なら、`(k, v)` に等しい最初の組の添字
-/

namespace SpinelSem


/-- `==` が値の等しさで決まる値。Float は NaN の同一性、オブジェクトは番地や要素を見るので入れない。 -/
def PlainV : Value → Prop
  | .int _ | .bool _ | .nil | .str _ | .sym _ | .range _ _ _ => True
  | _ => False

theorem eqUnknownH_plain {h : Heap} {x y : Value} (hx : PlainV x) (hy : PlainV y) : eqUnknownH h x y = false := by
  cases x <;> cases y <;> simp_all [PlainV, eqUnknownH]

theorem evalBinOp_eq_plain (mode : IntMode) {x y : Value} (hx : PlainV x) (hy : PlainV y) :
    (evalBinOp mode .eq x y).map Value.truthy = .ok (decide (x = y)) := by
  cases x <;> cases y <;> simp_all [PlainV, evalBinOp, intBinOp, Value.isObj, Except.map, Value.truthy] <;>
    first | rfl | (split <;> simp_all) | skip

/-- 要素どうし（`PlainV`）の `==` は値の等しさ。 -/
theorem eqH_plain (mode : IntMode) (h : Heap) (n : Nat) {x y : Value} (hx : PlainV x) (hy : PlainV y) :
    eqH mode h (n + 1) x y = .ok (decide (x = y)) := by
  simp only [eqH, eqUnknownH_plain hx hy, Bool.false_eq_true, ite_false]
  have key := evalBinOp_eq_plain mode hx hy
  cases x <;> simp only [PlainV] at hx <;> cases y <;> simp only [PlainV] at hy <;> simp_all

theorem allM_congr' {α : Type} {f g : α → Except Error Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.allM f = xs.allM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.allM, h x (by simp), allM_congr' (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem allM_zip_decide {xs ys : List Value} (hl : xs.length = ys.length) :
    (xs.zip ys).allM (fun p => (Except.ok (decide (p.1 = p.2)) : Except Error Bool)) = .ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, List.allM]
      by_cases hxy : x = y
      · subst hxy; simp [ih hl]; rfl
      · simp [hxy]; rfl

/-- 意味論が配列を配列として扱えるヒープ: クラス名 `Array` の Struct の印がなく、`Array` に Comparable を include していない。 -/
def ArrOk (h : Heap) : Prop := structMembersH h "Array" = none ∧ cmpClassH h "Array" = false

/-- **別の番地の配列どうしの `==`（要素がどれも `PlainV`）**: 中身のリストが等しいかどうか。 -/
theorem eqH_arr_plain (mode : IntMode) {h : Heap} (n : Nat) {a b : Nat} {xs ys : List Value} (hok : ArrOk h)
    (ha : arrGet h a = some xs) (hb : arrGet h b = some ys) (hab : a ≠ b)
    (hxs : ∀ x ∈ xs, PlainV x) (hys : ∀ y ∈ ys, PlainV y) :
    eqH mode h (n + 2) (.ref "Array" a) (.ref "Array" b) = .ok (decide (xs = ys)) := by
  obtain ⟨hs, hc⟩ := hok
  have hu : eqUnknownH h (.ref "Array" a) (.ref "Array" b) = false := by simp [eqUnknownH, hc]
  rw [eqH.eq_def]
  simp only [hu, Bool.false_eq_true, ite_false, hs, true_and, hab, arrGetF, ha, hb]
  by_cases hl : xs.length = ys.length
  · simp only [hl, ite_true]
    have hf : ∀ p ∈ xs.zip ys, eqH mode h (n + 1) p.1 p.2 = .ok (decide (p.1 = p.2)) := by
      intro p hp
      exact eqH_plain mode h n (hxs _ (List.of_mem_zip hp).1) (hys _ (List.of_mem_zip hp).2)
    rw [allM_congr' hf]; exact allM_zip_decide hl
  · have : xs ≠ ys := fun e => hl (by rw [e])
    simp [hl, this]

/-- **Ruby の `a == b`（別の番地の配列どうし、要素がどれも `PlainV`）**: 中身のリストが等しいかどうかを返し、状態を変えない。 -/
theorem binopM_arr_eq (call : Callee) {c : Ctx} {st : St} {a b : Nat} {xs ys : List Value} (hok : ArrOk st.heap)
    (ha : arrGet st.heap a = some xs) (hb : arrGet st.heap b = some ys) (hab : a ≠ b)
    (hxs : ∀ x ∈ xs, PlainV x) (hys : ∀ y ∈ ys, PlainV y) :
    binopM call .eq (.ref "Array" a) (.ref "Array" b) c st = (.ok (.bool (decide (xs = ys))), st) := by
  have hlt := arrGet_lt ha
  obtain ⟨m, hm⟩ : ∃ m, st.heap.length + 1 = m + 2 := ⟨st.heap.length - 1, by omega⟩
  simp [binopM, binopD, BinOp.cmpName?, hok.2, binopO, liftE, hm, eqH_arr_plain c.mode m hok ha hb hab hxs hys, Except.map]

/-- `binop .eq`（`a == b` を Comparable の呼び出しなしに書いたもの）でも同じ。 -/
theorem binop_arr_eq {c : Ctx} {st : St} {a b : Nat} {xs ys : List Value} (hok : ArrOk st.heap)
    (ha : arrGet st.heap a = some xs) (hb : arrGet st.heap b = some ys) (hab : a ≠ b)
    (hxs : ∀ x ∈ xs, PlainV x) (hys : ∀ y ∈ ys, PlainV y) :
    binop .eq (.ref "Array" a) (.ref "Array" b) c st = (.ok (.bool (decide (xs = ys))), st) := by
  have hlt := arrGet_lt ha
  obtain ⟨m, hm⟩ : ∃ m, st.heap.length + 1 = m + 2 := ⟨st.heap.length - 1, by omega⟩
  simp [binop, binopO, liftE, hm, eqH_arr_plain c.mode m hok ha hb hab hxs hys, Except.map]

theorem builtinEnumTarget_hashFindIndexNB :
    builtinEnumTarget? "Hash#find_index" = some ({ enumFindIndexM "Hash" with body := (enumFindIndexM "Hash").body.assocEach }, false) := by
  with_unfolding_all rfl

/-- **組み込みの Hash の `find_index(obj)`（値を渡す形、ブロックなし）**: 組ごとに作る新しい配列 `[k, v]`（番地は
`st.heap.length + ys.length`、`ys` はそれまでに作った配列）について、`[k, v] == obj` の比べ方（`binopM`）が状態を変えずに
`q k v` を返すなら、`find_index(obj)` は `q k v` が真になる最初の組の添字（なければ nil）を返す。状態はヒープの末尾が伸びる
（組の配列）だけ。Spinel のモードでは組の数が `2^63 - 1` より小さいことを前提にする。 -/
theorem hash_find_index_val_call {ms : Methods} {k a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {v : Value}
    {c : Ctx} {st : St} {q : Value → Value → Value}
    (hms : NoDef ms "Hash#find_index") (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hq : ∀ kv ∈ es, ∀ (call : Callee) (c' : Ctx) s ys, c'.mode = c.mode →
      s.heap = st.heap.set a (.hash es d (n + 1)) ++ ys ++ [.arr [kv.1, kv.2]] → (∀ o ∈ ys, ∃ zs, o = .arr zs) →
      binopM call .eq (.ref "Array" (st.heap.length + ys.length)) v c' s = (.ok (q kv.1 kv.2), s)) :
    ∃ ys, table ms (k + 2) (methodKey "Hash" "find_index") [.ref "Hash" a, v] c st =
      (.ok (idxVal (es.findIdx? (fun kv => (q kv.1 kv.2).truthy))), { st with heap := st.heap ++ ys }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_hashFindIndexNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumFindIndexM, enumFindIndexE, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, Expr.assocEach]
  generalize hB : Expr.seq _ _ = B
  let p : Value × Value → Bool := fun kv => (q kv.1 kv.2).truthy
  let H1 : Heap := st.heap.set a (.hash es d (n + 1))
  have hH1 : hashGet H1 a = some (es, d, n + 1) := by simp [H1, hashGet, hlt]
  have hH1l : H1.length = st.heap.length := by simp [H1]
  have key : ∃ ys S, denote (table ms (k+1)) B c { env := [(selfKey, Value.ref "Hash" a), (cmpA, v)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (idxVal (es.findIdx? p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ ys ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumI, denoteArgs_nil,
      blockGivenM_run, blockMarker, lit_run hf0]
    rw [denote_nanSearch rfl rfl, nanSearchHit_hash]
    simp [List.lookup]
    rw [sendBlock_hash]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => (∃ ys, s.heap = H1 ++ ys ∧ ∀ o ∈ ys, ∃ zs, o = .arr zs) ∧ s.out = st.out ∧
      s.frames = st.frames ∧
      List.lookup "%r" s.env = some .nil ∧ List.lookup "%i" s.env = some (.int i) ∧ List.lookup "%a" s.env = some v ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ (es.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ (∃ ys, s.heap = H1 ++ ys) ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (idxVal (es.findIdx? p))
    have hstep : ∀ i (hi : i < es.length) s, I i s →
        (∃ w s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.ok w, s') ∧
          I (i + 1) s') ∨
        (∃ e s', BK.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]] } = (.error e, s') ∧
          Q e s') := by
      intro i hi s ⟨⟨ys, hsh, hys⟩, hso, hsf, hr, hI, hA', hx, hy, hc', hnf⟩
      subst hBK
      have hI1 : List.lookup "%i" (s.env.set "%x" (.ref "Array" s.heap.length)) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hA1 : List.lookup "%a" (s.env.set "%x" (.ref "Array" s.heap.length)) = some v := by
        rw [lookup_set_ne _ _ (by decide)]; exact hA'
      have hxi : es[i] ∈ es := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hsl : s.heap.length = st.heap.length + ys.length := by rw [hsh, List.length_append, hH1l]
      have hq' : ∀ e, binopM (table ms (k + 1)) .eq (.ref "Array" s.heap.length) v c
          { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e } =
          (.ok (q es[i].1 es[i].2), { s with heap := s.heap ++ [.arr [es[i].1, es[i].2]], env := e }) := by
        intro e; rw [hsl]; exact hq _ hxi _ c _ ys rfl (by simp [hsh, H1]) hys
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar,     
        var, env_lookup_eq, lookup_set_self, hI1, hA1, hq', binop, binopO, lit_run hf1, evalBinOp_add hfi]
      have hys' : ∀ o ∈ ys ++ [HeapObj.arr [es[i].1, es[i].2]], ∃ zs, o = .arr zs := by
        intro o ho; rcases List.mem_append.1 ho with ho | ho
        · exact hys o ho
        · exact ⟨_, by simpa using ho⟩
      by_cases hp : (q es[i].1 es[i].2).truthy = true
      · right
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh]⟩, hso, hsf, ?_⟩
        simp only [findIdx?_of_take_none (p := p) hi hnf hp, idxVal, restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q es[i].1 es[i].2).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, ⟨ys ++ [.arr [es[i].1, es[i].2]], by simp [hsh], hys'⟩, hso, hsf, ?_, ?_, ?_, ?_, ?_, ?_,
          find?_take_succ_none (p := p) hi hnf hp'⟩ <;>
          simp only [restoreVars, hx, hy, hc'] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, hA']
    let E0 : Env := [("%r", Value.nil), ("%i", Value.int 0), ("self", Value.ref "Hash" a), ("%a", v)]
    have hS0 : hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        { env := E0, out := st.out, heap := H1, frames := st.frames } := by
      rw [hashIterSet_heap (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA]
    have h0 : I 0 (hashIterSet (· + 1) a { env := E0, out := st.out, heap := st.heap, frames := st.frames }) := by
      rw [hS0]; exact ⟨⟨[], by simp, by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    have hback : ∀ s' ys, s'.heap = H1 ++ ys → hashIterSet (· - 1) a s' = { s' with heap := st.heap ++ ys } := fun s' ys h =>
      hashIterSet_back_append (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hA
        (by rw [hS0]; exact h)
    rcases each_assoc_stops (mode := c.mode) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I Q ha
      (fun i s hI => by obtain ⟨ys, hys, -⟩ := hI.1; rw [hys]; exact hashGet_append_left hH1) hstep hfuel h0 with
      ⟨s', h, ⟨ys, hsh, -⟩, hso, hsf, hr, -, -, -, -, -, hnf⟩ | ⟨e, s', h, rfl, ⟨ys, hsh⟩, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      have hnone : es.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : es.findIdx? p = none := findIdx?_none_of_find_none hnone
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, hr, hidx, idxVal]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h, hback s' ys hsh]
      refine ⟨ys, { s' with heap := st.heap ++ ys }, ?_, hso, rfl, hsf⟩
      simp [bindO, brkResult, hr]
  obtain ⟨ys, S, h1, h2, h3, h4⟩ := key
  refine ⟨ys, ?_⟩
  rw [h1]; cases st; cases S; simp_all [p]

/-! ## 組の配列を値に渡す形 -/

/-- クラスの印（Struct・Data・include）を持たないヒープのオブジェクト（配列・Hash など）。 -/
def HeapObj.noMark : HeapObj → Prop
  | .strct _ _ | .dataC _ _ | .incl _ _ | .defines _ _ => False
  | _ => True

theorem structMembersH_append_noMark {h ys : Heap} (hys : ∀ o ∈ ys, o.noMark) (x : String) :
    structMembersH (h ++ ys) x = structMembersH h x := by
  induction h with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons o ys ih =>
      have ho := hys o (by simp)
      have ih' := ih (fun o' h' => hys o' (by simp [h']))
      cases o <;> simp_all [HeapObj.noMark, structMembersH]
  | cons o h ih => cases o <;> simp [structMembersH, ih]

theorem includedH_append_noMark {h ys : Heap} (hys : ∀ o ∈ ys, o.noMark) (x : String) :
    includedH (h ++ ys) x = includedH h x := by
  induction h with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons o ys ih =>
      have ho := hys o (by simp)
      have ih' := ih (fun o' h' => hys o' (by simp [h']))
      cases o <;> simp_all [HeapObj.noMark, includedH]
  | cons o h ih => cases o <;> simp [includedH, ih]

theorem structMembersH_set_noMark {o o' : HeapObj} (ho : o.noMark) (ho' : o'.noMark) :
    ∀ {h : Heap} {a : Nat}, h[a]? = some o → ∀ x, structMembersH (h.set a o') x = structMembersH h x
  | [], _, ha, _ => by simp at ha
  | p :: h, 0, ha, x => by
    simp at ha; subst ha
    cases p <;> cases o' <;> simp_all [HeapObj.noMark, structMembersH]
  | p :: h, a + 1, ha, x => by
    simp at ha
    have := structMembersH_set_noMark ho ho' ha x
    cases p <;> simp [structMembersH, this]

theorem includedH_set_noMark {o o' : HeapObj} (ho : o.noMark) (ho' : o'.noMark) :
    ∀ {h : Heap} {a : Nat}, h[a]? = some o → ∀ x, includedH (h.set a o') x = includedH h x
  | [], _, ha, _ => by simp at ha
  | p :: h, 0, ha, x => by
    simp at ha; subst ha
    cases p <;> cases o' <;> simp_all [HeapObj.noMark, includedH]
  | p :: h, a + 1, ha, x => by
    simp at ha
    have := includedH_set_noMark ho ho' ha x
    cases p <;> simp [includedH, this]

theorem definesH_append_noMark {h ys : Heap} (hys : ∀ o ∈ ys, o.noMark) (x f : String) : definesH (h ++ ys) x f = definesH h x f := by
  have : definesH ys x f = false := by
    simp only [definesH, List.any_eq_false]
    intro o ho
    have := hys o ho
    cases o <;> simp_all [HeapObj.noMark]
  simp only [definesH] at this ⊢
  rw [List.any_append, this, Bool.or_false]

theorem definesH_set_noMark {o o' : HeapObj} (ho : o.noMark) (ho' : o'.noMark) :
    ∀ {h : Heap} {a : Nat}, h[a]? = some o → ∀ x f, definesH (h.set a o') x f = definesH h x f
  | [], _, ha, _, _ => by simp at ha
  | p :: h, 0, ha, x, f => by
    simp at ha; subst ha
    cases p <;> cases o' <;> simp_all [HeapObj.noMark, definesH]
  | p :: h, a + 1, ha, x, f => by
    simp at ha
    have := definesH_set_noMark ho ho' ha x f
    simp only [definesH] at this
    simp only [definesH, List.set_cons_succ, List.any_cons, this]

/-- クラスの印を持たないオブジェクトを末尾に足しても `ArrOk` のまま。 -/
theorem ArrOk.append {h ys : Heap} (hok : ArrOk h) (hys : ∀ o ∈ ys, o.noMark) : ArrOk (h ++ ys) := by
  obtain ⟨h1, h2⟩ := hok
  refine ⟨by rw [structMembersH_append_noMark hys]; exact h1, ?_⟩
  simp only [cmpClassH] at h2 ⊢
  rw [includedH_append_noMark hys, definesH_append_noMark hys]; exact h2

/-- **組み込みの Hash の `find_index([k0, v0])`**: `obj` が組の配列 `[k0, v0]`（番地 `o`）で、キーと値と Hash の組がどれも
`PlainV` なら、`find_index(obj)` は `(k0, v0)` に等しい最初の組の添字（なければ nil）を返す。状態はヒープの末尾が伸びるだけ。 -/
theorem hash_find_index_pair_call {ms : Methods} {k a o : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} {k0 v0 : Value}
    {c : Ctx} {st : St}
    (hms : NoDef ms "Hash#find_index") (ha : hashGet st.heap a = some (es, d, n)) (hfuel : es.length < c.fuel)
    (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) (hok : ArrOk st.heap)
    (ho : arrGet st.heap o = some [k0, v0]) (hk0 : PlainV k0) (hv0 : PlainV v0)
    (hes : ∀ kv ∈ es, PlainV kv.1 ∧ PlainV kv.2) :
    ∃ ys, table ms (k + 2) (methodKey "Hash" "find_index") [.ref "Hash" a, .ref "Array" o] c st =
      (.ok (idxVal (es.findIdx? (fun kv => decide (kv = (k0, v0))))), { st with heap := st.heap ++ ys }) := by
  have hA := heap_of_hashGet ha
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
  have hol := arrGet_lt ho
  obtain ⟨ys, h⟩ := hash_find_index_val_call (k := k) (ms := ms) (v := .ref "Array" o)
    (q := fun x y => .bool (decide ([x, y] = [k0, v0]))) hms ha hfuel hmode (by
    intro kv hkv call c' s ys hc hs hys
    have hm : ∀ o ∈ ys ++ [HeapObj.arr [kv.1, kv.2]], o.noMark := by
      intro o' ho'; rcases List.mem_append.1 ho' with ho' | ho'
      · obtain ⟨zs, rfl⟩ := hys o' ho'; trivial
      · simp at ho'; subst ho'; trivial
    have hok' : ArrOk s.heap := by
      obtain ⟨h1, h2⟩ := hok
      refine ⟨?_, ?_⟩
      · rw [hs, List.append_assoc, structMembersH_append_noMark hm, structMembersH_set_noMark (o := .hash es d n) (o' := .hash es d (n + 1)) trivial trivial hA]; exact h1
      · simp only [cmpClassH] at h2 ⊢
        rw [hs, List.append_assoc, includedH_append_noMark hm, includedH_set_noMark (o := .hash es d n) (o' := .hash es d (n + 1)) trivial trivial hA,
          definesH_append_noMark hm, definesH_set_noMark (o := .hash es d n) (o' := .hash es d (n + 1)) trivial trivial hA]; exact h2
    have hb : arrGet s.heap (st.heap.length + ys.length) = some [kv.1, kv.2] := by
      rw [hs]
      have : st.heap.length + ys.length = (st.heap.set a (.hash es d (n + 1)) ++ ys).length := by simp
      rw [this]; exact arrGet_append_self _ _
    have ho' : arrGet s.heap o = some [k0, v0] := by
      rw [hs, List.append_assoc]
      refine arrGet_append_left ?_
      rw [arrGet_set_ne]; exact ho
      rintro rfl; simp [arrGet, hA] at ho
    have hne : st.heap.length + ys.length ≠ o := by omega
    obtain ⟨h1, h2⟩ := hes kv hkv
    rw [binopM_arr_eq call hok' hb ho' hne (by simp [h1, h2]) (by simp [hk0, hv0])])
  refine ⟨ys, ?_⟩
  rw [h]
  congr 4
  funext kv
  simp only [List.cons.injEq, and_true, Prod.ext_iff]
  by_cases h1 : kv.1 = k0 <;> by_cases h2 : kv.2 = v0 <;> simp [h1, h2, Value.truthy]

end SpinelSem
