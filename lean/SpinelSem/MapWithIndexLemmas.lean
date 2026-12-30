import SpinelSem.EnumrCallLemmas
import SpinelSem.EndlessWithIndexLemmas

/-!
# ブロックの値を使う `with_index`・`each_with_index`（`map.with_index(1).each { ... }`）

docs/decisions/2026-12-06-enumerator-block-value.md。`[3, 4].map.with_index(1).each { |x, i| x * i }` は、Enumerator の `each` が
`with_index(1)` の本体を通って `map` にブロックを渡すので、ブロックの値を集めた新しい配列 `[3, 8]` を返す（CRuby。Spinel は元の配列を
返す。`reports/2026-12-05-with-index-enumerator-each-value.md`）。以前は、覚えたメソッドがブロックの値を使うもの（`map` など）
なら意味論の対象外だった。

- `PackMaps`: **値を順に渡し、ブロックの値を集めた新しい配列を返す呼び出し**（`map` の Enumerator の `%each_pack`）の約束ごと
- `blockLoop_arr_vals`: 組み込みの繰り返しで、各回のブロックの値が決まっているときの値の列
- `arr_map_packMaps`: 配列の `map` の Enumerator の `%each_pack` が `PackMaps` を満たす
- `wi_core_maps`: `with_index`・`each_with_index` の本体の繰り返し（`PackMaps` の形。`wi_core_untilW` の値を集める形）
- `enumr_with_index_maps`・`enumr_each_with_index_maps`・`enumr_wi_each_maps`: ブロックつきの `with_index(o)`・`each_with_index` と、
  ブロックなしの `with_index(o)` の Enumerator の `each` の一般の仕様
- `arr_map_enumr`: ブロックなしの `xs.map` は配列の `map` を覚えた Enumerator を作る
-/

namespace SpinelSem

/-! ## 値を集める呼び出しの約束ごと -/

/-- **値を順にブロックに渡し、ブロックの値を集めた新しい配列を返す呼び出し**: ブロック `y` が `i` 番目（`i < n`）の値 `v`
（`R i` を満たす）を受けて値 `G i` を返し、不変条件 `J i` を `J (i + 1)` に進めてヒープを末尾に伸ばすだけなら、`run y st` は
ヒープの末尾に配列 `[G 0, ..., G (n - 1)]` を置いてその番地を返す。 -/
def PackMaps (run : Blk → St → Outcome Value) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value), (∃ t, st.heap = h ++ t) →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', y [v] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') →
    ∃ s', run y st = (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
      s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s'

/-- **値を順にブロックに渡し、ブロックの値を集めた新しい配列を返す呼び出し（ブロックの値が状態で決まる形）**: `PackMaps` の
一般化。不変条件 `J vs` は、それまでにブロックが返した値の列 `vs` を引数にとる。ブロック `y` が `vs.length` 番目
（`< n`）の値 `v`（`R vs.length` を満たす）を受けて値 `w` を返し、番地 `W` だけを書き換えて（とヒープの末尾に足して）`J vs` を
`J (vs ++ [w])` に進めるなら、`run y st` は長さ `n` の値の列 `vs` の新しい配列をヒープの末尾に置いてその番地を返し、`J vs` が成り立つ。
ブロックの値は添字だけでなく、外の変数（`t += x`）や新しく作った配列の番地（`[i, x]`）によって決まってよい。 -/
def PackMapsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) :
    Prop :=
  ∀ (y : Blk) (st : St) (J : List Value → St → Prop), HeapUpd W h st.heap →
    (∀ vs s (e : Env), J vs s → J vs { s with env := e }) →
    (∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t }) → J [] st →
    (∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', y [v] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') →
    ∃ vs s', run y st = (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
      vs.length = n ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s'

/-- `PackMapsW` の、書き換える番地がなく値が添字で決まる場合が `PackMaps`。 -/
theorem packMaps_of_W {run : Blk → St → Outcome Value} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hp : PackMapsW (fun _ => False) run h n R) : PackMaps run h n R := by
  intro y st J G hh hJe hJh hJ0 hy
  obtain ⟨vs, s', hrun, hlen, he, hu, hvs, hJ⟩ := hp y st (fun vs s => vs = (List.range vs.length).map G ∧ J vs.length s)
    (heapUpd_false_iff.2 hh) (fun _ _ e ⟨h1, h2⟩ => ⟨h1, hJe _ _ e h2⟩) (fun _ _ t ⟨h1, h2⟩ => ⟨h1, hJh _ _ t h2⟩)
    ⟨rfl, hJ0⟩ (by
      intro vs s v hl ⟨hvs, hJs⟩ hu hR
      obtain ⟨s', h1, h2, ⟨t, ht⟩, h3⟩ := hy vs.length hl s v hJs (heapUpd_false_iff.1 hu) hR
      refine ⟨G vs.length, s', h1, h2, heapUpd_false_iff.2 ⟨t, ht⟩, ?_, by simpa using h3⟩
      simp [List.range_succ, ← hvs])
  subst hlen
  rw [← hvs]
  exact ⟨s', hrun, he, heapUpd_false_iff.1 hu, hJ⟩

/-- **値を順にブロックに渡し、ブロックの値を集めた新しい配列を返す呼び出し（次の値を読み直す形）**: `PackMapsW` は
値の数 `n` を前もって決めていたが、`map` は毎回いまの配列の長さを読み直すので、ブロックが受け手の配列を書き換えると値の数が
変わる。そこで、`i` 番目の値をそのときのヒープから読む関数 `nx i hp`（`none` なら終わり）で述べる。不変条件 `J vs` のもとで、
いまのヒープで終わる（`nx vs.length = none`）か、`vs.length < N` で、読んだ値 `v` を受けたブロック `y` が値 `w` を返して番地 `W`
だけを書き換え（とヒープの末尾に足して）`J vs` を `J (vs ++ [w])` に進めるなら、`run y st` は値の列 `vs`（長さ `N` 以下）の新しい
配列をヒープの末尾に置いてその番地を返し、そのときのヒープで `nx vs.length = none` と `J vs` が成り立つ。 -/
def PackMapsD (W : Nat → Prop) (run : Blk → St → Outcome Value) (h : Heap) (N : Nat) (nx : Nat → Heap → Option Value) :
    Prop :=
  ∀ (y : Blk) (st : St) (J : List Value → St → Prop), HeapUpd W h st.heap →
    (∀ vs s (e : Env), J vs s → J vs { s with env := e }) →
    (∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t }) → J [] st →
    (∀ vs s, J vs s → HeapUpd W h s.heap → nx vs.length s.heap = none ∨
      (vs.length < N ∧ ∀ v, nx vs.length s.heap = some v →
        ∃ w s', y [v] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s')) →
    ∃ vs s', run y st = (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
      vs.length ≤ N ∧ nx vs.length s'.heap = none ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s'

/-- 番地 `b` の配列のいまの `i` 番目（`arrNext` をヒープだけで書いたもの。配列でなければ `none`）。 -/
def arrAt (b i : Nat) (hp : Heap) : Option Value := (arrGetF hp b).bind (·[i]?)

theorem arrNext_eq_arrAt (b i : Nat) (st : St) : arrNext b i st = arrAt b i st.heap := by
  unfold arrNext arrAt; cases arrGetF st.heap b <;> rfl

theorem arrAt_of_arrGet {hp : Heap} {b i : Nat} {ys : List Value} (h : arrGet hp b = some ys) : arrAt b i hp = ys[i]? := by
  simp [arrAt, h]

/-- **次の値を毎回読み直す繰り返しの値の列**: 不変条件 `I vs`（`vs` はそれまでのブロックの値の列）のもとで、次の値が
なければ終わり、あれば `vs.length < N` で、ブロックがその値を受けて値 `w` を返し `I (vs ++ [w])` に進める。繰り返しは長さ `N` 以下の
値の列を返し、次の値がないところで終わる。ブロックは次に読む値（`arrNext` なら元の配列）を書き換えてよい。 -/
theorem blockLoop_valsD {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {N : Nat}
    (I : List Value → St → Prop)
    (hstep : ∀ vs s, I vs s → next vs.length s = none ∨
      (vs.length < N ∧ ∀ v, next vs.length s = some v → ∃ w s', blk [v] s = (.ok w, s') ∧ I (vs ++ [w]) s')) :
    ∀ n vs s, N - vs.length < n → vs.length ≤ N → I vs s →
      ∃ ws s', blockLoop blk next vs.length n s = (.ok ws, s') ∧ (vs ++ ws).length ≤ N ∧
        next (vs ++ ws).length s' = none ∧ I (vs ++ ws) s' := by
  intro n
  induction n with
  | zero => intro vs s h; omega
  | succ n ih =>
    intro vs s hn hl hI
    cases hx : next vs.length s with
    | none => exact ⟨[], s, by simp [blockLoop, hx], by simpa using hl, by simpa using hx, by simpa using hI⟩
    | some v =>
      rcases hstep vs s hI with hd | ⟨hlt, hy⟩
      · rw [hx] at hd; cases hd
      · obtain ⟨w, s1, h1, hI1⟩ := hy v hx
        obtain ⟨ws, s2, h2, hl2, hd2, hI2⟩ := ih (vs ++ [w]) s1 (by simp; omega) (by simp; omega) hI1
        refine ⟨w :: ws, s2, ?_, by simpa using hl2, by simpa using hd2, by simpa using hI2⟩
        have h2' : blockLoop blk next (vs.length + 1) n s1 = (.ok ws, s2) := by simpa using h2
        simp [blockLoop, hx, h1, h2']

/-- 配列 `ys`（番地 `b`）の繰り返しで、各回のブロックの値を、それまでの値の列 `vs` を引数にとる不変条件 `I` で追う形。
`blockLoop_valsD` の系（配列が書き換わらない場合。主張は前のまま）。 -/
theorem blockLoop_arr_valsL {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    (I : List Value → St → Prop) (hh : ∀ vs s, I vs s → arrGet s.heap b = some ys)
    (hstep : ∀ vs s (hi : vs.length < ys.length), I vs s → ∃ w s', blk [ys[vs.length]] s = (.ok w, s') ∧ I (vs ++ [w]) s') :
    ∀ n vs s, ys.length - vs.length < n → vs.length ≤ ys.length → I vs s →
      ∃ ws s', blockLoop blk (arrNext b) vs.length n s = (.ok ws, s') ∧ (vs ++ ws).length = ys.length ∧ I (vs ++ ws) s' := by
  intro n vs s hn hl hI
  obtain ⟨ws, s', h1, hl', hd, hI'⟩ := blockLoop_valsD (next := arrNext b) (N := ys.length) I (by
    intro vs s hI
    rw [arrNext_eq_arrAt, arrAt_of_arrGet (hh vs s hI)]
    by_cases hlt : vs.length < ys.length
    · refine .inr ⟨hlt, fun v hv => ?_⟩
      rw [List.getElem?_eq_getElem hlt] at hv
      obtain rfl := Option.some.inj hv
      exact hstep vs s hlt hI
    · exact .inl (List.getElem?_eq_none (by omega))) n vs s hn hl hI
  refine ⟨ws, s', h1, ?_, hI'⟩
  rw [arrNext_eq_arrAt, arrAt_of_arrGet (hh _ _ hI')] at hd
  have := List.getElem?_eq_none_iff.1 hd
  omega

/-- 配列 `ys`（番地 `b`）の繰り返しで、`i` 回目のブロックの値が `G i` に決まっているなら、集めた値の列は `G i, G (i + 1), ...`。 -/
theorem blockLoop_arr_vals {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {G : Nat → Value}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ s', blk [ys[i]] s = (.ok (G i), s') ∧ I (i + 1) s') :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      ∃ s', blockLoop blk (arrNext b) i n s = (.ok ((List.range' i (ys.length - i)).map G), s') ∧ I ys.length s' := by
  intro n i s hn hi hI
  have := blockLoop_arr_valsL (blk := blk) (b := b) (ys := ys)
    (fun vs s => vs = (List.range vs.length).map G ∧ I vs.length s) (fun vs s hs => hh _ _ hs.2) (by
      intro vs s hl ⟨hvs, hIs⟩
      obtain ⟨s', h1, h2⟩ := hstep vs.length hl s hIs
      refine ⟨G vs.length, s', h1, ?_, by simpa using h2⟩
      simp [List.range_succ, ← hvs]) n ((List.range i).map G) s (by simpa using hn) (by simpa using hi)
      ⟨by simp, by simpa using hI⟩
  obtain ⟨ws, s', hl, hlen, hvs, hI'⟩ := this
  simp only [List.length_map, List.length_range] at hl
  refine ⟨s', ?_, by simpa [hlen] using hI'⟩
  rw [hl]
  have hlen' : ws.length = ys.length - i := by simp at hlen; omega
  have : ws = (List.drop i ((List.range ys.length).map G)) := by
    rw [← hlen, ← hvs]; simp [List.drop_left']
  rw [this, ← List.map_drop, List.range_eq_range']
  congr 2
  rw [show ys.length = i + (ys.length - i) by omega, ← List.range'_append]
  simp [List.drop_left']

/-- **配列の `map` の Enumerator の `%each_pack`（元の配列が書き換わりうる形）**: Enumerator の番地 `a` をブロックが
書き換えなければ、`%each_pack` は `PackMapsD W` を満たす。次の値は、いまの配列 `b` の `i` 番目（`arrAt b`）。ブロックは配列 `b` を
書き換えてよい（`W b` でもよい）。値の数の上限 `N` が繰り返しの上限より小さいこと。 -/
theorem arr_map_packMapsD {ms : Methods} {k a b N : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {W : Nat → Prop} (hms : EnumrFree ms) (hWa : ¬ W a)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "map") (hfuel : N < c.fuel) :
    PackMapsD W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h N (arrAt b) := by
  intro y st J hh hJ hJh h0 hy
  have hf' : fieldsGet st.heap a = some fs := hh.fieldsGet hWa hf
  obtain ⟨h1, h2, h3⟩ := hms "Enumerator#%each_pack&" (by decide)
  simp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName]
  rw [builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  have hcs : caseSelect c.mode (Value.sym "map") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 1 := by
    cases c.mode <;> rfl
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 1 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[1]'_ = _ from enumrCallE_map]
  simp [isAVH, isAV, Value.className, classAncestors, objectTail, reservedClassNames, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv, denoteArgs_nil, List.lookup]
  rw [sendBlock_array]
  let P0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let c' : Ctx := { mode := c.mode, fuel := c.fuel, blk := some y }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [enumX] [enumX, enumY] (do let l ← denoteArgs (table ms (k + 1)) [Expr.var enumX]; yieldM l)).run ws c' s
  let I : List Value → St → Prop := fun vs s => J vs s ∧ HeapUpd W h s.heap ∧ s.env = P0
  have hstep : ∀ vs s, I vs s → arrNext b vs.length s = none ∨
      (vs.length < N ∧ ∀ v, arrNext b vs.length s = some v → ∃ w s', blk [v] s = (.ok w, s') ∧ I (vs ++ [w]) s') := by
    intro vs s ⟨hJs, hhs, hes⟩
    rw [arrNext_eq_arrAt]
    cases hx : arrAt b vs.length s.heap with
    | none => exact .inl rfl
    | some v =>
      have hJ1 := hJ vs s (P0.set enumX v) hJs
      rcases hy vs _ hJ1 hhs with hd | ⟨hlt, hy'⟩
      · simp only at hd; rw [hx] at hd; cases hd
      · refine .inr ⟨hlt, fun v' hv' => ?_⟩
        obtain rfl := Option.some.inj hv'
        have hmk : List.lookup blockMarker (P0.set enumX v) = some (.bool true) := by
          simp [P0, Env.set, List.lookup, blockMarker, enumX]
        obtain ⟨w, s', h1, he1, hu1, hJ2⟩ := hy' v hx
        refine ⟨w, { s' with env := P0 }, ?_, hJ _ _ _ hJ2, hhs.trans hu1, rfl⟩
        simp [blk, Block.run, blockM, blockO, bindParams, hes, denoteArgs_cons, denoteArgs_nil, denote, rubym, var,
          yieldM, yieldO, hmk, c', h1, Env.lookup_set_self]
        rw [he1]; simp [P0, restoreVars, Env.set, List.lookup, enumX, enumY]
  obtain ⟨ws, s', hl, hlen, hd, hJ', hh', -⟩ := blockLoop_valsD (blk := blk) (next := arrNext b) (N := N) I hstep c.fuel []
    { env := P0, out := st.out, heap := st.heap, frames := st.frames } (by simpa using hfuel) (by simp)
    (show I [] _ from ⟨hJ [] st P0 h0, hh, rfl⟩)
  simp only [List.nil_append] at hlen hd hJ' hh'
  rw [arrNext_eq_arrAt] at hd
  refine ⟨ws, { s' with env := st.env }, ?_, hlen, hd, rfl, hh', by simpa using hJ _ _ _ hJ'⟩
  show (match catchRetO (blockSendO c'.mode blk c'.fuel _ _ _ _) with
    | (Except.ok v, st2) => _ | (Except.error e, st2) => _) = _
  simp only [blockSendO, catchBrkO, allocO]
  erw [hl]
  rfl

/-- **配列の `map` の Enumerator の `%each_pack`（ブロックの値が状態で決まる形）**: `arr_map_packMaps` の一般化。Enumerator の番地
`a` と配列の番地 `b` をブロックが書き換えなければ、`%each_pack` は `PackMapsW W` を満たす。`arr_map_packMapsD` の系
（配列が書き換わらないので、値の数が `ys.length` に決まる。主張は前のまま）。 -/
theorem arr_map_packMapsW {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    {W : Nat → Prop} (hms : EnumrFree ms) (hWa : ¬ W a) (hWb : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "map") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackMapsW W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys) := by
  intro y st J hh hJ hJh h0 hy
  obtain ⟨vs, s', hrun, hlen, hd, he, hu, hJn⟩ := arr_map_packMapsD (k := k) (N := ys.length) hms hWa hf hrecv hmeth hfuel
    y st J hh hJ hJh h0 (by
      intro vs s hJs hus
      rw [arrAt_of_arrGet (hus.arrGet hWb ha)]
      by_cases hlt : vs.length < ys.length
      · refine .inr ⟨hlt, fun v hv => ?_⟩
        rw [List.getElem?_eq_getElem hlt] at hv
        obtain rfl := Option.some.inj hv
        exact hy vs s _ hlt hJs hus ⟨hlt, rfl⟩
      · exact .inl (List.getElem?_eq_none (by omega)))
  rw [arrAt_of_arrGet (hu.arrGet hWb ha)] at hd
  have := List.getElem?_eq_none_iff.1 hd
  exact ⟨vs, s', hrun, by omega, he, hu, hJn⟩

/-- **配列の `map` の Enumerator の `%each_pack`**: 番地 `a` の Enumerator が配列 `ys`（番地 `b`）の `map` を覚えていれば、
`%each_pack` は配列の要素を順にブロックに渡し、ブロックの値を集めた新しい配列を返す（`[1, 2].map.each { ... }` の `map`）。 -/
theorem arr_map_packMaps {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {ys : List Value} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "map") (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) :
    PackMaps (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys) :=
  packMaps_of_W (arr_map_packMapsW (W := fun _ => False) hms id id hf hrecv hmeth ha hfuel)

/-! ## `with_index`・`each_with_index` の本体（値を集める形） -/

/-- `with_index` の本体のブロックが使う、呼び出し元のローカル変数の形（添字 `%i` が `o + i`）。 -/
def WiFrame (o : Int) (i : Nat) (E : Env) : Prop :=
  List.lookup "%i" E = some (.int (o + i)) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none

/-- `wiBodyE` のブロックの1回ぶん。 -/
theorem wiBody_ok {ms : Methods} {k : Nat} {c : Ctx} {Y : Blk} {o : Int} {i : Nat} {E : Env} {F : List Env}
    {s s2 : St} {v w : Value} (hfi : Fits c.mode (o + i + 1)) (hF : s.frames = E :: F) (hE : WiFrame o i E)
    (hY2 : Y [v, .int (o + i)] { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } = (.ok w, s2))
    (he2 : s2.env = E.set "%x" v) :
    ∃ E', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) [v] s =
      (.ok w, St.mk s.env s2.out s2.heap (E' :: s2.frames)) ∧ WiFrame o (i + 1) E' := by
  obtain ⟨hI, hm, hx, hy, hc⟩ := hE
  have hm1 : List.lookup blockMarker (E.set "%x" v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hI1 : (E.set "%x" v).lookup "%i" = .int (o + i) := by
    rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hI)]
  refine ⟨restoreVars E [enumX, enumY, cmpVar] (((E.set "%x" v).set "%y" w).set "%i" (.int (o + i + 1))), ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [wiBodyE, bindParams, yieldArgs_one, enumX, enumY, enumI, denote, rubym, denoteArgs_cons, denoteArgs_nil, var,
      hI1, yieldM, yieldO, hm1, hY2, he2, Env.lookup_set_self, assign_run, binop, binopO, evalBinOp_add hfi, liftE]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
    · simp [lookup_set_self, Int.add_assoc]
    · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
    · simp
    · simp
    · simp

/-- **`with_index`・`each_with_index` の本体の繰り返し（値を集める形）**: 添字 `%i` が `o` の環境 `E1` で、`%each_pack` が値を
集める形（`PackMaps`）なら、`wiBodyE` のブロックは `i` 番目の値と添字 `o + i` を利用者のブロック `Y` に渡し、その値 `G i` を
`%each_pack` に返す。結果は `G` を並べた新しい配列。`wi_core_untilW` の、正常に終わって値を集める形。 -/
theorem wi_core_maps {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (E1 : Env) (hI : List.lookup "%i" E1 = some (.int o))
    (hm : List.lookup blockMarker E1 = some (.bool true)) (hx : List.lookup "%x" E1 = none)
    (hy : List.lookup "%y" E1 = none) (hc : List.lookup "%c" E1 = none)
    (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  generalize hYB : yieldBlkO _ _ _ = YB
  let J' : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧ WiFrame o i E ∧ J i { s with frames := F }
  obtain ⟨t0, ht0⟩ := hst
  have hJ'0 : J' 0 (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, ⟨by simpa using hI, hm, hx, hy, hc⟩, by simpa using hJe _ _ E1 hJ0⟩
  obtain ⟨s', hrun, -, ht1, E, F, hF, -, hJn⟩ := hpack YB
    (St.mk E1 st.out st.heap (E1 :: st.frames)) J' G ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro i hi s v ⟨E, F, hF, hE, hJs⟩ hus hR
      subst hYB
      obtain ⟨s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ := hY i hi { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } v
        (hJe _ _ _ hJs) hus hR
      have hfi : Fits c.mode (o + i + 1) := by
        have := hfit (i + 1) (by omega); simpa [Int.add_assoc] using this
      obtain ⟨E', hrun, hE'⟩ := wiBody_ok (ms := ms) (k := k) hfi hF hE hY2 (by simpa using he2)
      exact ⟨_, hrun, rfl, ⟨t, ht⟩, E', s2.frames, rfl, hE', by simpa using hJe _ _ s.env hJ2⟩)
  have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
  exact ⟨{ s' with env := E, frames := F }, hcb, ht1, by simpa using hJe _ _ E hJn⟩

/-- **`with_index`・`each_with_index` の本体の繰り返し（ブロックの値が状態で決まる形）**: `wi_core_maps` の `PackMapsW` 版。 -/
theorem wi_core_mapsW {ms : Methods} {k a n : Nat} {c : Ctx} {W : Nat → Prop} {h : Heap} {R : Nat → Heap → Value → Prop}
    {o : Int} (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMapsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (E1 : Env) (hE1 : WiFrame o 0 E1)
    (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∃ vs s', callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk E1 st.out st.heap st.frames) =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = n ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  let J' : List Value → St → Prop := fun vs s => ∃ E F, s.frames = E :: F ∧ WiFrame o vs.length E ∧ J vs { s with frames := F }
  have hJ'0 : J' [] (St.mk E1 st.out st.heap (E1 :: st.frames)) :=
    ⟨E1, st.frames, rfl, hE1, by simpa using hJe _ _ E1 hJ0⟩
  obtain ⟨vs, s', hrun, hlen, -, hu, E, F, hF, -, hJn⟩ := hpack _ (St.mk E1 st.out st.heap (E1 :: st.frames)) J' hst
    (fun _ s e ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJe _ _ e hJ⟩)
    (fun _ s t ⟨E, F, hF, h1, hJ⟩ => ⟨E, F, hF, h1, hJh _ _ t hJ⟩)
    hJ'0 (by
      intro vs s v hl ⟨E, F, hF, hE, hJs⟩ hus hR
      obtain ⟨w, s2, hY2, he2, hu2, hJ2⟩ := hY vs { env := E.set "%x" v, out := s.out, heap := s.heap, frames := F } v hl
        (hJe _ _ _ hJs) hus hR
      have hfi : Fits c.mode (o + vs.length + 1) := by
        have := hfit (vs.length + 1) (by omega); simpa [Int.add_assoc] using this
      obtain ⟨E', hrun, hE'⟩ := wiBody_ok (ms := ms) (k := k) hfi hF hE hY2 (by simpa using he2)
      refine ⟨w, _, hrun, rfl, hu2, E', s2.frames, rfl, by simpa using hE', ?_⟩
      simpa using hJe _ _ s.env hJ2)
  have hcb := callBlockO_ok (st := St.mk E1 st.out st.heap st.frames) hrun hF
  exact ⟨vs, { s' with env := E, frames := F }, hcb, hlen, hu, by simpa using hJe _ _ E hJn⟩

/-! ## Enumerator のメソッド -/

/-- ブロックつきの `with_index(o)` を開く: 本体は `%each_pack` に `wiBodyE` のブロックを渡す呼び出しで、値はその値。 -/
theorem enumr_with_index_unfold {ms : Methods} {k a : Nat} {c : Ctx} {o : Int} (hms : NoDef ms "Enumerator#with_index&")
    {Y : Blk} {st s' : St} {r : Value}
    (hrun : callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
          st.out st.heap st.frames) = (.ok r, s')) :
    table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
      (.ok r, { s' with env := st.env }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var cmpA))).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, selfKey, cmpA, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, Env.lookup, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  rfl

/-- 引数を省いたブロックつきの `with_index` を開く（添字 0 から。既定値の式が `%u` に true を入れる）。 -/
theorem enumr_with_index0_unfold {ms : Methods} {k a : Nat} {c : Ctx} (hms : NoDef ms "Enumerator#with_index&")
    {Y : Blk} {st s' : St} {r : Value}
    (hrun : callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk [("%i", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
          ("self", Value.ref "Enumerator" a)] st.out st.heap st.frames) = (.ok r, s')) :
    table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
      (.ok r, { s' with env := st.env }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_withIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp [MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, selfKey, cmpA]
  have hpr : (Expr.seq (Expr.assign "%a" enumOptU)
      (enumrWithIndexE ((Expr.var enumU).ite (Expr.int 0) (Expr.var "%a")))).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, enumOptU, denote, rubym, enumU, blockGivenM, blockMarker, isAM]
  simp [enumI, Env.set, List.lookup, List.filter, selfVal, evalSelf, liftE, denoteArgs_nil]
  simp [selfKey]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  rfl

/-- ブロックつきの `each_with_index` を開く（添字 0 から）。 -/
theorem enumr_each_with_index_unfold {ms : Methods} {k a : Nat} {c : Ctx} (hms : NoDef ms "Enumerator#each_with_index&")
    {Y : Blk} {st s' : St} {r : Value}
    (hrun : callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some Y })) })
        (St.mk [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
          st.out st.heap st.frames) = (.ok r, s')) :
    table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
      (.ok r, { s' with env := st.env }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : (enumrWithIndexE (.int 0)).hasProcRet = false := by decide
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachWithIndex]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  simp only [hpr, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some Y }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]


/-- ブロックなしの `with_index(o)` の Enumerator の `each` の、外の段で使う転送のブロック。 -/
abbrev wiFwdBlk (ms : Methods) (k : Nat) (c : Ctx) (Y : Blk) : Blk :=
  yieldBlkO [enumX, enumY] [enumX, enumY] (denote (table ms (k + 5)) (.yield [.var enumX, .var enumY]) { c with blk := some Y })

theorem enumr_wi_each_unfold {ms : Methods} {k a b : Nat} {fs : List (String × Value)} {c : Ctx} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    {Y : Blk} {st s' : St} {r : Value} {E : Env} {F : List Env} (hf : fieldsGet st.heap a = some fs)
    (hrun : callBlockO (table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
        { c with blk := some (yieldBlkO [enumX] [enumX, enumY, cmpVar]
          (denote (table ms (k + 4)) wiBodyE { c with blk := some (wiFwdBlk ms k c Y) })) })
        (St.mk [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)]
          st.out st.heap ([("%block", Value.bool true), ("self", Value.ref "Enumerator" a)] :: st.frames)) = (.ok r, s'))
    (hF : s'.frames = E :: F) :
    table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
      (.ok r, { s' with env := st.env, frames := F }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs17 : caseSelect c.mode (Value.sym "with_index") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 17 := by
    cases c.mode <;> rfl
  simp only [hcs17, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 17 (by decide)]
  rw [show (enumrKinds.map (enumrCallE false))[17]'_ = _ from enumrCallE_with_index_self]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg, denoteArgs_cons,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hFW : yieldBlkO _ _ _ = FW
  have hFW' : wiFwdBlk ms k c Y = FW := by
    rw [← hFW]; congr 1
  clear hFW
  obtain ⟨w1, w2, w3⟩ := hms1
  simp only [callBlockO]
  rw [show k + 5 = (k + 4) + 1 by omega, table_succ]
  simp only [blockName] at w1 w2 w3 ⊢
  simp [invokeO, w1, w2, w3, procCallName, builtinEnumTarget_wiEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, Methods.find?]
  have hpr2 : (enumrWithIndexE (.var cmpA)).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [enumrWithIndexE, denote, rubym, liftE, Env.set, enumI, blockGivenM, blockMarker, List.lookup, cmpA,
    selfVal, evalSelf, denoteArgs_nil, bindO, catchRetO, selfKey, isAM]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  generalize hYB : yieldBlkO _ _ _ = YB
  have hYB' : yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 4)) wiBodyE { c with blk := some FW }) = YB := by
    rw [← hYB]; congr 1; simp [wiBodyE, denote, rubym, enumI]
  subst hYB' hFW'
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  erw [hrun]
  simp only [popFrameO, hF]


/-- **ブロックつきの Enumerator の `with_index(o)`（値を集める形）**: 番地 `a` の Enumerator の `%each_pack` が値を集める形
（`PackMaps`）なら、`with_index(o) { |v, i| ... }` は `i` 番目の値と添字 `o + i` をブロックに渡し、ブロックの値 `G i` を並べた
新しい配列を返す（`xs.map.with_index(1) { |x, i| x * i }`）。添字 `o + j`（`j ≤ n`）が整数のモードに収まること。 -/
theorem enumr_with_index_maps {ms : Methods} {k a n : Nat} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  obtain ⟨s', hrun, ht, hJn⟩ := wi_core_maps hfit hpack Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    rfl rfl rfl rfl rfl J G hst hJe hJh hJ0 hY
  exact ⟨{ s' with env := st.env }, enumr_with_index_unfold hms hrun, rfl, ht, hJe _ _ _ hJn⟩

/-- **ブロックつきの Enumerator の `with_index(o)`（ブロックの値が状態で決まる形）**: `enumr_with_index_maps` の `PackMapsW` 版。
結果は、ブロックが返した値の列 `vs`（長さ `n`）の新しい配列。 -/
theorem enumr_with_index_mapsW {ms : Methods} {k a n : Nat} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms : NoDef ms "Enumerator#with_index&")
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMapsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = n ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  obtain ⟨vs, s', hrun, hlen, hu, hJn⟩ := wi_core_mapsW hfit hpack Y st
    [("%i", Value.int o), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a), ("%a", Value.int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J hst hJe hJh hJ0 hY
  exact ⟨vs, { s' with env := st.env }, enumr_with_index_unfold hms hrun, hlen, rfl, hu, hJe _ _ _ hJn⟩

/-- **引数を省いたブロックつきの `with_index`（ブロックの値が状態で決まる形）**: `enumr_with_index_mapsW` の、添字を 0 から数える形
（`xs.map.with_index { |x, i| [i, x] }`）。Spinel のモードでは `n` が `2^63 - 1` より小さいこと。 -/
theorem enumr_with_index0_mapsW {ms : Methods} {k a n : Nat} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#with_index&")
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : PackMapsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', Y [v, .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = n ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  have hfits := fits_of_n hmode
  obtain ⟨vs, s', hrun, hlen, hu, hJn⟩ := wi_core_mapsW (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("%block", Value.bool true),
      ("self", Value.ref "Enumerator" a)]
    (by simp [WiFrame, List.lookup, blockMarker]) J hst hJe hJh hJ0 (fun vs s v hl hJ hh hR => by simpa using hY vs s v hl hJ hh hR)
  exact ⟨vs, { s' with env := st.env }, enumr_with_index0_unfold hms hrun, hlen, rfl, hu, hJe _ _ _ hJn⟩

/-- **ブロックつきの Enumerator の `each_with_index`（値を集める形）**: `enumr_with_index_maps` の添字を 0 から数える形
（`xs.map.each_with_index { |x, i| x + i }`）。Spinel のモードでは `n` が `2^63 - 1` より小さいこと。 -/
theorem enumr_each_with_index_maps {ms : Methods} {k a n : Nat} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  have hfits := fits_of_n hmode
  obtain ⟨s', hrun, ht, hJn⟩ := wi_core_maps (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)] rfl rfl rfl rfl rfl J G
    hst hJe hJh hJ0 (fun i hi s v hJ hh hR => by simpa using hY i hi s v hJ hh hR)
  exact ⟨{ s' with env := st.env }, enumr_each_with_index_unfold hms hrun, rfl, ht, hJe _ _ _ hJn⟩

/-- **ブロックつきの Enumerator の `each_with_index`（ブロックの値が状態で決まる形）**: `enumr_each_with_index_maps` の `PackMapsW` 版。 -/
theorem enumr_each_with_index_mapsW {ms : Methods} {k a n : Nat} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#each_with_index&")
    (hmode : c.mode = .cruby ∨ n < 9223372036854775807)
    (hpack : PackMapsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', Y [v, .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = n ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  have hfits := fits_of_n hmode
  obtain ⟨vs, s', hrun, hlen, hu, hJn⟩ := wi_core_mapsW (o := 0) (fun j hj => by simpa using hfits j hj) hpack Y st
    [("%i", Value.int 0), ("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
    (by simp [WiFrame, List.lookup, blockMarker]) J
    hst hJe hJh hJ0 (fun vs s v hl hJ hh hR => by simpa using hY vs s v hl hJ hh hR)
  exact ⟨vs, { s' with env := st.env }, enumr_each_with_index_unfold hms hrun, hlen, rfl, hu, hJe _ _ _ hJn⟩

/-- **ブロックなしの `with_index(o)` の Enumerator の `each`（値を集める形）**: 番地 `a` の Enumerator が、番地 `b` の Enumerator の
`with_index(o)` を覚えていて、`b` の `%each_pack` が値を集める形（`PackMaps`）なら、`each { |v, i| ... }` は `b` の
`with_index(o) { |v, i| ... }` と同じく、ブロックの値を並べた新しい配列を返す（`xs.map.with_index(1).each { |x, i| x * i }`）。 -/
theorem enumr_wi_each_maps {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMaps (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ s', Y [v, .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range n).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s' := by
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : Nat → St → Prop := fun i s => ∃ E F, s.frames = E :: F ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J i { s with frames := F }
  have hJ00 : J0 0 st0 := ⟨E0, st.frames, rfl, rfl, rfl, rfl, by simpa using hJe _ _ E0 hJ0⟩
  obtain ⟨s', hrun, ht, E, F, hF, -, -, -, hJn⟩ := wi_core_maps hfit hpack (wiFwdBlk ms k c Y) st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)] rfl rfl rfl rfl rfl J0 G
    ⟨t0, ht0⟩
    (fun i s e ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun i s t ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro i hi s v ⟨E, F, hF, hm, hx, hy, hJs⟩ hus hR
      obtain ⟨s2, hY2, he2, ⟨t, ht⟩, hJ2⟩ :=
        hY i hi { env := (E.set "%x" v).set "%y" (.int (o + i)), out := s.out, heap := s.heap, frames := F } v
          (hJe _ _ _ hJs) hus hR
      exact ⟨{ s2 with env := s.env, frames := E :: s2.frames }, fwdBlk2_ok hm hx hy hF hY2 he2, rfl, ⟨t, ht⟩,
        E, s2.frames, rfl, hm, hx, hy, by simpa using hJe _ _ s.env hJ2⟩)
  exact ⟨{ s' with env := st.env, frames := F }, enumr_wi_each_unfold hms0 hms1 hrecv hmeth harg hf' hrun hF, rfl, ht,
    by simpa using hJe _ _ st.env hJn⟩

/-- **ブロックなしの `with_index(o)` の Enumerator の `each`（ブロックの値が状態で決まる形）**: `enumr_wi_each_maps` の `PackMapsW` 版。
ブロックは番地 `a` の Enumerator を書き換えない。 -/
theorem enumr_wi_each_mapsW {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx} {W : Nat → Prop}
    {h : Heap} {R : Nat → Heap → Value → Prop} {o : Int}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hWa : ¬ W a) (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (o + j))
    (hpack : PackMapsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" b] { c with blk := some y } s) h n R)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s v, vs.length < n → J vs s → HeapUpd W h s.heap → R vs.length s.heap v →
      ∃ w s', Y [v, .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = n ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' := by
  have hf' : fieldsGet st.heap a = some fs := hst.fieldsGet hWa hf
  let E0 : Env := [("%block", Value.bool true), ("self", Value.ref "Enumerator" a)]
  let st0 : St := ⟨E0, st.out, st.heap, E0 :: st.frames⟩
  let J0 : List Value → St → Prop := fun vs s => ∃ E F, s.frames = E :: F ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    J vs { s with frames := F }
  have hJ00 : J0 [] st0 := ⟨E0, st.frames, rfl, rfl, rfl, rfl, by simpa using hJe _ _ E0 hJ0⟩
  obtain ⟨vs, s', hrun, hlen, hu, E, F, hF, -, -, -, hJn⟩ := wi_core_mapsW hfit hpack (wiFwdBlk ms k c Y) st0
    [("%i", .int o), ("%block", .bool true), ("self", .ref "Enumerator" b), ("%a", .int o)]
    (by simp [WiFrame, List.lookup, blockMarker]) J0
    hst
    (fun _ s e ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJe _ _ e hJ⟩)
    (fun _ s t ⟨E, F, hF, h1, h2, h3, hJ⟩ => ⟨E, F, hF, h1, h2, h3, hJh _ _ t hJ⟩)
    hJ00 (by
      intro vs s v hl ⟨E, F, hF, hm, hx, hy, hJs⟩ hus hR
      obtain ⟨w, s2, hY2, he2, hu2, hJ2⟩ :=
        hY vs { env := (E.set "%x" v).set "%y" (.int (o + vs.length)), out := s.out, heap := s.heap, frames := F } v hl
          (hJe _ _ _ hJs) hus hR
      refine ⟨w, { s2 with env := s.env, frames := E :: s2.frames }, fwdBlk2_ok hm hx hy hF hY2 he2, rfl, hu2, ?_⟩
      exact ⟨E, s2.frames, rfl, hm, hx, hy, by simpa using hJe _ _ s.env hJ2⟩)
  exact ⟨vs, { s' with env := st.env, frames := F }, enumr_wi_each_unfold hms0 hms1 hrecv hmeth harg hf' hrun hF, hlen, rfl,
    hu, by simpa using hJe _ _ st.env hJn⟩


/-! ## ブロックなしの `xs.map` -/

/-- 組み込みの `Array#map` の本体（ブロックなしなら `map` を覚えた Enumerator を作る）。 -/
def arrMapBodyE : Expr :=
  .ite .blockGiven
    (.seq (.assign "%r" (.arr []))
      (.seq (.sendBlock .self "each" [] ["%x"] ["%x", "%y", "%c"] (.send (.var "%r") "<<" [.yield [.var "%x"]]))
        (.var "%r")))
    (.new "Enumerator" [.self, .sym "map", .nil])

theorem builtinEnumTarget_arrMap :
    builtinEnumTarget? "Array#map" = some ({ name := "Array#map", params := ["self"], body := arrMapBodyE }, false) := by
  with_unfolding_all rfl

/-- `arr_map_enumr` に、作った Enumerator には `to_enum` の大きさの印がないことを足した形。 -/
theorem arr_map_enumr_sized {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms) (hr : NoDef ms "Array#map") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "map" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Array" b) (.sym "map") .nil 0 none ∧
      Env.lookup fs enumrUnsized = .nil := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrMap, invokeBuiltinO, invokeDefO]
  have hpr : arrMapBodyE.hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [arrMapBodyE, denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  refine ⟨⟨_, fieldsGet_append_self _ _, ?_, ?_, ?_, .inr ⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    simp [Env.lookup, List.lookup, enumrRecv, enumrMeth, enumrArg, enumrPos, enumrDone, enumrHasPeek, enumrUnsized, Value.truthy]

/-- `xs.map`（ブロックなし）は、ヒープの末尾に、配列の `map` を覚えた Enumerator を作る（位置 0）。 -/
theorem arr_map_enumr {ms : Methods} {k b : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms) (hr : NoDef ms "Array#map") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "map" [] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      EnumSt (st.heap ++ [.fields fs]) st.heap.length (.ref "Array" b) (.sym "map") .nil 0 none := by
  obtain ⟨fs, h, hO, -⟩ := arr_map_enumr_sized hms hr
  exact ⟨fs, h, hO⟩

/-! ## 配列の `map` の Enumerator の当てはめ -/

/-- 配列の要素 `ys` についてのブロックの前提を、`seqR ys` の形にする。 -/
theorem seqR_step {ys : List Value} {Y : Blk} {J : Nat → St → Prop} {G : Nat → Value} {h : Heap} {f : Nat → Value}
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], f i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∀ i (_ : i < ys.length) s v, J i s → (∃ t, s.heap = h ++ t) → seqR ys i s.heap v →
      ∃ s', Y [v, f i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s' := by
  intro i hi s v hJ hh ⟨hi', hv⟩
  subst hv
  exact hY i hi' s hJ hh

/-- **`xs.map.with_index(o).each { |x, i| ... }`**: 番地 `a` の Enumerator が、配列 `ys`（番地 `r`）の `map` を覚えた番地 `b` の
Enumerator の `with_index(o)` を覚えていれば、`each` はブロックに `ys[i]` と添字 `o + i` を順に渡し、ブロックの値 `G i` を並べた
新しい配列を返す。ブロックは不変条件 `J i` を `J (i + 1)` に進め、ヒープを末尾に伸ばすだけ。 -/
theorem arr_map_wi_each {ms : Methods} {k a b r : Nat} {fs fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_wi_each_maps hms0 hms1 hf hrecv hmeth harg hfit
    (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int (o + i)) hY)

/-- **`xs.map.with_index(o) { |x, i| ... }`**（ブロックつきの `with_index`）: `arr_map_wi_each` と同じ値を返す。 -/
theorem arr_map_with_index {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&")
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int (o + i)] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_with_index_maps hms1 hfit (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int (o + i)) hY)

/-- **`xs.map.each_with_index { |x, i| ... }`**: ブロックに `ys[i]` と添字 `i` を渡し、ブロックの値を並べた新しい配列を返す。 -/
theorem arr_map_each_with_index {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_with_index&")
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : Nat → St → Prop) (G : Nat → Value) (hst : ∃ t, st.heap = h ++ t)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hJ0 : J 0 st)
    (hY : ∀ i (hi : i < ys.length) s, J i s → (∃ t, s.heap = h ++ t) →
      ∃ s', Y [ys[i], .int i] s = (.ok (G i), s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" b] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr ((List.range ys.length).map G)] }) ∧
        s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J ys.length s' :=
  enumr_each_with_index_maps hms1 hmode (arr_map_packMaps (k := k + 2) hms hfb hrecvb hmethb hr hfuel) Y st J G hst hJe hJh hJ0
    (seqR_step (f := fun i => .int i) hY)

/-! ## 配列の `map` の Enumerator の当てはめ（ブロックの値が状態で決まる形） -/

/-- 配列の要素 `ys` についてのブロックの前提を、`seqR ys` の形にする（値の列 `vs` を追う形）。 -/
theorem seqR_stepW {ys : List Value} {Y : Blk} {W : Nat → Prop} {J : List Value → St → Prop} {h : Heap} {f : Nat → Value}
    (hY : ∀ vs s (hi : vs.length < ys.length), J vs s → HeapUpd W h s.heap →
      ∃ w s', Y [ys[vs.length], f vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s') :
    ∀ vs s v, vs.length < ys.length → J vs s → HeapUpd W h s.heap → seqR ys vs.length s.heap v →
      ∃ w s', Y [v, f vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (vs ++ [w]) s' := by
  intro vs s v _ hJ hh ⟨hi', hv⟩
  subst hv
  exact hY vs s hi' hJ hh

/-- **`xs.map.with_index(o).each { |x, i| ... }`（ブロックの値が状態で決まる形）**: `arr_map_wi_each` の一般化。ブロックは
番地 `W` だけを書き換え（Enumerator `a`・`b` と配列 `r` は書き換えない）、`J vs` を `J (vs ++ [w])` に進める。結果は、ブロックが
返した値の列 `vs`（長さ `ys.length`）の新しい配列。 -/
theorem arr_map_wi_eachW {ms : Methods} {k a b r : Nat} {fs fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {W : Nat → Prop} {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Enumerator#%with_index_each&")
    (hWa : ¬ W a) (hWb : ¬ W b) (hWr : ¬ W r)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" b)
    (hmeth : Env.lookup fs enumrMeth = .sym "with_index") (harg : Env.lookup fs enumrArg = .int o)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s (hi : vs.length < ys.length), J vs s → HeapUpd W h s.heap →
      ∃ w s', Y [ys[vs.length], .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
        J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 6) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = ys.length ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_wi_each_mapsW hms0 hms1 hWa hf hrecv hmeth harg hfit
    (arr_map_packMapsW (k := k + 2) hms hWb hWr hfb hrecvb hmethb hr hfuel) Y st J hst hJe hJh hJ0
    (seqR_stepW (f := fun i => .int (o + i)) hY)

/-- **`xs.map.with_index(o) { |x, i| ... }`（ブロックの値が状態で決まる形）**: `arr_map_with_index` の一般化。 -/
theorem arr_map_with_indexW {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {W : Nat → Prop} {h : Heap} {o : Int}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&") (hWb : ¬ W b) (hWr : ¬ W r)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (o + j))
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s (hi : vs.length < ys.length), J vs s → HeapUpd W h s.heap →
      ∃ w s', Y [ys[vs.length], .int (o + vs.length)] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
        J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b, .int o] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = ys.length ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_with_index_mapsW hms1 hfit (arr_map_packMapsW (k := k + 2) hms hWb hWr hfb hrecvb hmethb hr hfuel) Y st J hst hJe hJh
    hJ0 (seqR_stepW (f := fun i => .int (o + i)) hY)

/-- **`xs.map.each_with_index { |x, i| ... }`（ブロックの値が状態で決まる形）**: `arr_map_each_with_index` の一般化。 -/
theorem arr_map_each_with_indexW {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {W : Nat → Prop} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_with_index&") (hWb : ¬ W b) (hWr : ¬ W r)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s (hi : vs.length < ys.length), J vs s → HeapUpd W h s.heap →
      ∃ w s', Y [ys[vs.length], .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
        J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#each_with_index") [.ref "Enumerator" b] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = ys.length ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_each_with_index_mapsW hms1 hmode (arr_map_packMapsW (k := k + 2) hms hWb hWr hfb hrecvb hmethb hr hfuel) Y st J hst
    hJe hJh hJ0 (seqR_stepW (f := fun i => .int i) hY)

/-- **`xs.map.with_index { |x, i| ... }`（引数を省いた `with_index`、ブロックの値が状態で決まる形）**: `arr_map_with_indexW` の
添字を 0 から数える形。 -/
theorem arr_map_with_index0W {ms : Methods} {k b r : Nat} {fsb : List (String × Value)} {ys : List Value} {c : Ctx}
    {W : Nat → Prop} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#with_index&") (hWb : ¬ W b) (hWr : ¬ W r)
    (hfb : fieldsGet h b = some fsb) (hrecvb : Env.lookup fsb enumrRecv = .ref "Array" r)
    (hmethb : Env.lookup fsb enumrMeth = .sym "map") (hr : arrGet h r = some ys) (hfuel : ys.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (Y : Blk) (st : St) (J : List Value → St → Prop) (hst : HeapUpd W h st.heap)
    (hJe : ∀ vs s (e : Env), J vs s → J vs { s with env := e })
    (hJh : ∀ vs s (t : Heap), J vs s → J vs { s with heap := s.heap ++ t })
    (hJ0 : J [] st)
    (hY : ∀ vs s (hi : vs.length < ys.length), J vs s → HeapUpd W h s.heap →
      ∃ w s', Y [ys[vs.length], .int vs.length] s = (.ok w, s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧
        J (vs ++ [w]) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#with_index") [.ref "Enumerator" b] { c with blk := some Y } st =
        (.ok (.ref "Array" s'.heap.length), { s' with heap := s'.heap ++ [.arr vs] }) ∧
        vs.length = ys.length ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J vs s' :=
  enumr_with_index0_mapsW hms1 hmode (arr_map_packMapsW (k := k + 2) hms hWb hWr hfb hrecvb hmethb hr hfuel) Y st J hst
    hJe hJh hJ0 (seqR_stepW (f := fun i => .int i) hY)

end SpinelSem
