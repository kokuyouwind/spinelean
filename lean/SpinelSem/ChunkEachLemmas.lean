import SpinelSem.EwiEnumLemmas
import SpinelSem.ArrFindLemmas
import SpinelSem.ProcLemmas

/-!
# 段階60: ブロックを覚える `chunk` の Enumerator の `each`

docs/decisions/2026-12-03-chunk-each.md。`xs.chunk { |x| key }`（すぐに `.to_a` をつけない形）を、`harness/ast.rb` は
`xs.%chunk_e(proc { |x| key })` にする。`%chunk_e` は組の配列 `[xs, pr]` を作り、その `%chunk_y` を覚えた Enumerator を返す。
その Enumerator の `each { |k, v| ... }` は、組の配列の `%chunk_y` を呼び、`%chunk_y` は `xs.%chunk_p(pr)` に `|x| yield x` の
ブロックを渡し、`%chunk_p` は `chunk` の手順でキーを Proc で計算しながら、区切りごとに新しい配列 `[キー, 要素の配列]` を渡す。

- `chunkRuns`: `chunk` の区切りのモデル（キーと要素の組の列から、同じキーが続く区切りの列）。`chunkRuns_length_le` は区切りの数が要素の数以下
- `ChunkYields`: 区切りを順にブロックに渡す呼び出しの仕様（ヒープが末尾に伸びてよく、不変条件を区切りの数だけ進める）
- `arr_chunk_p_yields`: 中心の繰り返し（`%chunk_p`）。キーは Integer・true / false・String（`PlainKey`）で、Proc は状態を変えない
- `chunkYields_fwd`: 受けた値をそのまま `yield` するブロックをつけて呼び出しを重ねても `ChunkYields` は保たれる
- `arr_chunk_y_yields`・`enumr_chunk_each_yields`: 組の配列の `%chunk_y` と Enumerator の `each`
- `arr_chunk_enumr`: `xs.%chunk_e(pr)` が組の配列と Enumerator をヒープの末尾に作る
-/

namespace SpinelSem

/-- `chunk` の途中の状態: ためている区切り（キーと要素）と、渡し終えた区切り。 -/
abbrev ChunkSt := Option (Value × List Value) × List (Value × List Value)

/-- 要素1つぶん（キー `k` と要素 `x`）進める（`chunk_ii` の、特別なキーでない場合）。 -/
def chunkStep : ChunkSt → Value × Value → ChunkSt
  | (none, acc), (k, x) => (some (k, [x]), acc)
  | (some (w, s), acc), (k, x) => if w = k then (some (w, s ++ [x]), acc) else (some (k, [x]), acc ++ [(w, s)])

def chunkAcc (kxs : List (Value × Value)) : ChunkSt := kxs.foldl chunkStep (none, [])

/-- **`chunk` の区切り**（モデル）: キーと要素の組の列から、同じキーが続く区切り（キーと要素の列）の列。 -/
def chunkRuns (kxs : List (Value × Value)) : List (Value × List Value) := (chunkAcc kxs).2 ++ (chunkAcc kxs).1.toList

theorem chunkStep_acc (st : ChunkSt) (kx : Value × Value) : ∃ more, (chunkStep st kx).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => exact ⟨[], by simp [chunkStep]⟩
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = kx.1
    · exact ⟨[], by simp [chunkStep, h]⟩
    · exact ⟨[(w, s)], by simp [chunkStep, h]⟩

theorem foldl_chunkStep_acc (l : List (Value × Value)) (st : ChunkSt) :
    ∃ more, (l.foldl chunkStep st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons kx l ih =>
    obtain ⟨m1, h1⟩ := chunkStep_acc st kx
    obtain ⟨m2, h2⟩ := ih (chunkStep st kx)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem chunkAcc_take_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ rest, chunkRuns kxs = (chunkAcc (kxs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_chunkStep_acc (kxs.drop i) (chunkAcc (kxs.take i))
  refine ⟨m ++ (chunkAcc kxs).1.toList, ?_⟩
  have : chunkAcc kxs = (kxs.drop i).foldl chunkStep (chunkAcc (kxs.take i)) := by
    simp only [chunkAcc]; rw [← List.foldl_append, List.take_append_drop]
  simp [chunkRuns, this, hm]

theorem chunkAcc_take_succ (kxs : List (Value × Value)) (i : Nat) (hi : i < kxs.length) :
    chunkAcc (kxs.take (i + 1)) = chunkStep (chunkAcc (kxs.take i)) kxs[i] := by
  simp only [chunkAcc]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl


/-- `chunk` のキーにする値（Integer・true / false・String）。`==` は値の等しさで、nil でも Symbol でもない。 -/
def PlainKey (v : Value) : Prop := (∃ n, v = .int n) ∨ (∃ b, v = .bool b) ∨ (∃ s, v = .str s)

/-- `i` 番目に渡す値: ヒープ `H` の新しい配列 `[キー, 区切りの要素の配列]`。 -/
def runR (runs : List (Value × List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q r, v = .ref "Array" q ∧ arrGet H q = some [runs[i].1, .ref "Array" r] ∧ arrGet H r = some runs[i].2

/-- **区切りを順にブロックに渡す呼び出しの仕様**（段階60）: `run y st` はブロック `y` を受けて動く呼び出し。前提 `P st` のもとで、
`i < n` についてそのときのヒープで `R i` を満たす値を順にブロックに渡す。ブロックはヒープの末尾に足してよく、不変条件 `J i` を
`J (i + 1)` に進めるなら、呼び出しは正常に終わり、ローカル変数を変えず、ヒープは末尾に足すだけで、`J n` が成り立つ。 -/
def ChunkYields (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → (∃ t, st.heap = h ++ t) →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → (∃ t, s.heap = h ++ t) → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) s') →
    ∃ r s', run y st = (.ok r, s') ∧ s'.env = st.env ∧ (∃ t, s'.heap = h ++ t) ∧ J n s'

theorem set_append_ext {H0 t : Heap} {q : Nat} (hq : H0.length ≤ q) (o : HeapObj) :
    ∃ t', (H0 ++ t).set q o = H0 ++ t' := ⟨t.set (q - H0.length) o, by rw [List.set_append_right _ _ hq]⟩

/-! ### 段階63: ブロックがヒープの決まった番地を書き換えてよい形（docs/decisions/2026-12-03-chunk-map.md）

`map` の本体は、`each` に渡すブロックの中で、呼び出しの前に作った結果の配列に `<<` で足す。これはヒープの末尾に足すのではなく、
決まった番地のオブジェクトを書き換えるので、`ChunkYields` のブロックの条件（ヒープは末尾に伸びるだけ）に収まらない。
そこで、書き換えてよい番地の集まり `W` を引数にした形 `ChunkYieldsW` を足す。`W` が空なら `ChunkYields` と同じ（`chunkYields_of_W`）。 -/

/-- **ヒープの書き換え**: `H'` は `H` を末尾に伸ばし、`W` の番地だけを書き換えたもの（`W` の外の番地のオブジェクトは同じ）。 -/
def HeapUpd (W : Nat → Prop) (H H' : Heap) : Prop :=
  H.length ≤ H'.length ∧ ∀ i, i < H.length → ¬ W i → H'[i]? = H[i]?

theorem HeapUpd.refl (W : Nat → Prop) (H : Heap) : HeapUpd W H H := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem HeapUpd.trans {W : Nat → Prop} {H1 H2 H3 : Heap} (a : HeapUpd W H1 H2) (b : HeapUpd W H2 H3) : HeapUpd W H1 H3 :=
  ⟨Nat.le_trans a.1 b.1, fun i hi hw => by rw [b.2 i (Nat.lt_of_lt_of_le hi a.1) hw, a.2 i hi hw]⟩

theorem HeapUpd.append (W : Nat → Prop) (H t : Heap) : HeapUpd W H (H ++ t) :=
  ⟨by simp, fun i hi _ => List.getElem?_append_left hi⟩

theorem HeapUpd.set {W : Nat → Prop} {H : Heap} {q : Nat} (hq : W q) (o : HeapObj) : HeapUpd W H (H.set q o) := by
  refine ⟨by simp, fun i _ hw => ?_⟩
  have : q ≠ i := fun h => hw (h ▸ hq)
  simp [List.getElem?_set, this]

theorem HeapUpd.arrGet {W : Nat → Prop} {H H' : Heap} {b : Nat} {ys : List Value} (hu : HeapUpd W H H') (hb : ¬ W b)
    (ha : arrGet H b = some ys) : arrGet H' b = some ys := by
  have hl := arrGet_lt ha
  unfold SpinelSem.arrGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

theorem HeapUpd.fieldsGet {W : Nat → Prop} {H H' : Heap} {b : Nat} {fs : List (String × Value)} (hu : HeapUpd W H H')
    (hb : ¬ W b) (ha : fieldsGet H b = some fs) : fieldsGet H' b = some fs := by
  have hl := fieldsGet_lt ha
  unfold SpinelSem.fieldsGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

theorem HeapUpd.getElem? {W : Nat → Prop} {H H' : Heap} {b : Nat} {o : HeapObj} (hu : HeapUpd W H H') (hb : ¬ W b)
    (ha : H[b]? = some o) : H'[b]? = some o := by
  have hl : b < H.length := by
    rcases Nat.lt_or_ge b H.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; cases ha
  rw [hu.2 b hl hb]; exact ha

/-- 書き換えてよい番地がなければ、ヒープは末尾に伸びるだけ。 -/
theorem heapUpd_false_iff {H H' : Heap} : HeapUpd (fun _ => False) H H' ↔ ∃ t, H' = H ++ t := by
  constructor
  · intro ⟨hl, he⟩
    have htake : H'.take H.length = H := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take]
      by_cases hi : i < H.length
      · simp only [hi, if_true]; exact he i hi id
      · simp only [hi, if_false]; rw [List.getElem?_eq_none (by omega)]
    refine ⟨H'.drop H.length, ?_⟩
    calc H' = H'.take H.length ++ H'.drop H.length := (List.take_append_drop _ _).symm
      _ = H ++ H'.drop H.length := by rw [htake]
  · rintro ⟨t, rfl⟩; exact HeapUpd.append _ _ _

/-- **区切りを順にブロックに渡す呼び出しの仕様（書き換えてよい番地つき）**: `ChunkYields` の、ブロックがヒープの `W` の番地を
書き換えてよい形。呼び出し全体もヒープを末尾に伸ばし、`W` の番地だけを書き換える。 -/
def ChunkYieldsW (W : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → R i s.heap v →
      ∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') →
    ∃ r s', run y st = (.ok r, s') ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s'

/-- 書き換えてよい番地がない `ChunkYieldsW` は `ChunkYields`。 -/
theorem chunkYields_of_W {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} (hw : ChunkYieldsW (fun _ => False) run P h n R) : ChunkYields run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, he, hu, hJ⟩ := hw y st J hP (heapUpd_false_iff.2 hst) hJe hJh hJ0 (by
    intro i hi s v hJ hs hR
    obtain ⟨v', s', h1, h2, ⟨t, ht⟩, h4⟩ := hy i hi s v hJ (heapUpd_false_iff.1 hs) hR
    exact ⟨v', s', h1, h2, heapUpd_false_iff.2 ⟨t, ht⟩, h4⟩)
  exact ⟨r, s', hr, he, heapUpd_false_iff.1 hu, hJ⟩

end SpinelSem

namespace SpinelSem

set_option linter.unusedSimpArgs false

theorem builtinEnumTarget_arrChunkP :
    builtinEnumTarget? "Array#%chunk_p&" = some (enumMethod "Array" chunkPName [cmpA] [] enumChunkPE, true) := by
  with_unfolding_all rfl

end SpinelSem

namespace SpinelSem
set_option linter.unusedSimpArgs false

theorem plainKey_sym {v : Value} (hv : PlainKey v) (H : Heap) : isAVH H v "Symbol" = false := by
  rw [isAVH_reserved H _ (by decide)]
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> (try cases b) <;> rfl

theorem plainKey_nil {v : Value} (hv : PlainKey v) (H : Heap) : isAVH H v "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> (try cases b) <;> rfl

theorem plainKey_notRef {v : Value} (hv : PlainKey v) : ∀ d y, v ≠ .ref d y := by
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> intro d y h <;> cases h

/-- キーどうしの `==` は値の等しさ。 -/
theorem plainKey_eq {v w : Value} (hv : PlainKey v) (hw : PlainKey w) (call : Callee) (c : Ctx) (st : St) :
    binopM call .eq w v c st = (.ok (.bool (decide (w = v))), st) := by
  rcases hw with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩
  · rw [binopM_int _ _ _ _ (plainKey_notRef hv)]
    rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp [binop, binopO, evalBinOp, intBinOp, liftE, Value.isObj]
  · rw [binopM_bool]
    rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]
  · rw [binopM_str]
    rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]

theorem lookup_filter_keys (E : Env) (p : String → Bool) (z : String) :
    List.lookup z (E.filter (fun a => p a.1)) = if p z then List.lookup z E else none := by
  induction E with
  | nil => simp
  | cons q E ih =>
    obtain ⟨x, v⟩ := q
    by_cases hzx : z = x
    · subst hzx
      by_cases hz : p z <;> simp [List.filter, List.lookup, hz, ih]
    · have hb : (z == x) = false := by simpa using hzx
      by_cases hx : p x <;> simp [List.filter, List.lookup, hx, hb, ih]

theorem lookup_restore_xyc {E0 : Env} (hx : List.lookup "%x" E0 = none) (hy : List.lookup "%y" E0 = none)
    (hc : List.lookup "%c" E0 = none) (E : Env) (z : String) :
    List.lookup z (restoreVars E0 ["%x", "%y", "%c"] E) = if z = "%x" ∨ z = "%y" ∨ z = "%c" then none else List.lookup z E := by
  simp only [restoreVars, hx, hy, hc]
  by_cases h3 : z = "%c"
  · subst h3; rw [lookup_filter_self]; simp
  · rw [lookup_filter_ne _ h3]
    by_cases h2 : z = "%y"
    · subst h2; rw [lookup_filter_self]; simp
    · rw [lookup_filter_ne _ h2]
      by_cases h1 : z = "%x"
      · subst h1; rw [lookup_filter_self]; simp
      · rw [lookup_filter_ne _ h1]; simp [h1, h2, h3]

theorem isAVH_nil_nil (H : Heap) : isAVH H .nil "NilClass" = true := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_arr_nil (H : Heap) (q : Nat) : isAVH H (.ref "Array" q) "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

/-- `%chunk_p` の本体の、ためている区切りの状態（変数 `%s`・`%w` と、ヒープの `L` 番地以降に置いた配列）。 -/
def ChunkCur : Option (Value × List Value) → Nat → St → Prop
  | none, _, s => List.lookup enumS s.env = some .nil
  | some (wk, run), L, s => PlainKey wk ∧ List.lookup enumW s.env = some wk ∧
      ∃ q, List.lookup enumS s.env = some (.ref "Array" q) ∧ L ≤ q ∧ arrGet s.heap q = some run

/-- 段階64: `runR` に、渡す配列 `[キー, 区切りの配列]` と区切りの配列がどちらも番地 `lo` 以降（呼び出しの中で新しく作ったもの）に
あることを足したもの。`to_a`・`select` が渡された値そのものを結果の配列に入れるとき、結果の配列の書き換えで中身が変わらないことに使う。 -/
def runRF (lo : Nat) (runs : List (Value × List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q r, v = .ref "Array" q ∧ lo ≤ q ∧ lo ≤ r ∧
    arrGet H q = some [runs[i].1, .ref "Array" r] ∧ arrGet H r = some runs[i].2

theorem runRF_runR {lo : Nat} {runs : List (Value × List Value)} {i : Nat} {H : Heap} {v : Value}
    (h : runRF lo runs i H v) : runR runs i H v := by
  obtain ⟨hi, q, r, h1, -, -, h2, h3⟩ := h
  exact ⟨hi, q, r, h1, h2, h3⟩

/-- 渡す値についての性質 `R'` が `R` より強ければ、`R'` の `ChunkYieldsW` から `R` の `ChunkYieldsW` が従う。 -/
theorem ChunkYieldsW.mono_R {W : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat}
    {R R' : Nat → Heap → Value → Prop} (hRR : ∀ i H v, R' i H v → R i H v) (hw : ChunkYieldsW W run P h n R') :
    ChunkYieldsW W run P h n R := by
  intro y st J hP hst hJe hJh hJ0 hy
  exact hw y st J hP hst hJe hJh hJ0 (fun i hi s v hJ hs hR => hy i hi s v hJ hs (hRR i s.heap v hR))

/-- 段階64: `arr_chunk_p_yieldsW` の、渡す配列が新しい番地にあること（`runRF`）まで述べる形。 -/
theorem arr_chunk_p_yieldsF {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  intro y st J _ hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumChunkPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, symIsE, enumPushE]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (.ok .nil, S) ∧
      HeapUpd W h S.heap ∧ J (chunkRuns (ks.zip ys)).length S := by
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
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAcc (kxs.take i)).2.length { s with heap := H0 } ∧
        ChunkCur (chunkAcc (kxs.take i)).1 H0.length s
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ False) := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      left
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set enumX ys[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hil : i < ks.length := by omega
      have hκ : PlainKey ks[i] := hplain _ (List.getElem_mem hil)
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
          { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
          (.ok ks[i], { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
        simp only [cmpA] at ha'
        rw [Env.lookup_of_lookup ha', dispatch_proc]
        exact hkey i hi k _ _ rfl hext
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hdisp, plainKey_sym hκ, plainKey_nil hκ]
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hki : kxs[i]'(by simp [kxs, hlen]; omega) = (ks[i], ys[i]) := by simp [kxs]
      have hsucc := chunkAcc_take_succ kxs i (by simp [kxs, hlen]; omega)
      rw [hki] at hsucc
      generalize hcs : chunkAcc (kxs.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        simp only [chunkStep] at hsucc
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
          simp only [ChunkCur, lookup_restore_xyc hx hyv hcv]
          refine ⟨hκ, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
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
        simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil, plainKey_eq hκ hwk]
        simp only [chunkStep] at hsucc
        by_cases hk : wk = ks[i]
        · subst hk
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
            simp only [ChunkCur, lookup_restore_xyc hx hyv hcv]
            refine ⟨hwk, by simpa [lookup_set_ne, enumW] using hw, q, by simpa [lookup_set_ne, enumS] using hsq, hq, ?_⟩
            exact arrGet_set_self hql _
        · simp only [hk, ite_false] at hsucc
          have hdk : decide (wk = ks[i]) = false := by simp [hk]
          simp [hk, hdk, Env.lookup_set_of_ne, Env.lookup_set_self, hs0, hw0, isAVH_arr_nil, arrLit, allocO]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" ks[i]) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          obtain ⟨rest, hrest⟩ := chunkAcc_take_prefix kxs (i + 1)
          rw [hsucc] at hrest
          have hlt : acc.length < (chunkRuns kxs).length := by rw [hrest]; simp
          have hget : (chunkRuns kxs)[acc.length] = (wk, run) := by
            simp only [hrest, List.append_assoc, List.singleton_append]; simp
          have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" ks[i]) s.out
              (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
            have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
            have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" ks[i]) this
            simpa [hH] using this
          have hR : runRF h.length (chunkRuns kxs) acc.length (s.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s.heap.length) :=
            ⟨hlt, s.heap.length, q, rfl, hext.1, by omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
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
            simp only [ChunkCur, lookup_restore_xyc hx hyv hcv, he3]
            refine ⟨hκ, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
              by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
            simp [arrGet]
    have h0 : I 0 { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAcc] using hJe _ _ _ hJ0
    obtain ⟨s', hloop, hI⟩ := (each_arr_stops (mode := c.mode) I (fun _ _ => False) (fun i s hI => hI.1) hstep hfuel h0).resolve_right
      (fun ⟨_, _, _, hF⟩ => hF)
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    have htk : kxs.take ys.length = kxs := List.take_of_length_le (by simp [kxs, hlen])
    rw [htk] at hJs hcur
    generalize hcs : chunkAcc kxs = cs at hJs hcur
    have hruns : chunkRuns kxs = cs.2 ++ cs.1.toList := by simp [chunkRuns, hcs]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨hext, ?_⟩
      have := hJh _ _ t hJs
      show J (chunkRuns kxs).length s'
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
      have hruns' : chunkRuns kxs = acc ++ [(wk, run)] := by simpa using hruns
      have hlt : acc.length < (chunkRuns kxs).length := by rw [hruns']; simp
      have hget : (chunkRuns kxs)[acc.length] = (wk, run) := by simp only [hruns']; simp
      have hJ2 : J acc.length (St.mk s'.env s'.out (s'.heap ++ [.arr [wk, .ref "Array" q]]) s'.frames) := by
        have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
        simpa [hH] using this
      have hR : runRF h.length (chunkRuns kxs) acc.length (s'.heap ++ [.arr [wk, .ref "Array" q]]) (.ref "Array" s'.heap.length) :=
        ⟨hlt, s'.heap.length, q, rfl, hext.1, by have := hH0.1; omega, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩
      obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, rfl, (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_⟩
      show J (chunkRuns kxs).length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨S, hS, hSh, hSJ⟩ := key
  rw [hS]
  exact ⟨_, _, rfl, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩


/-- 段階63 の形。段階64 で `arr_chunk_p_yieldsF` の系にした（主張は変えていない）。 -/
theorem arr_chunk_p_yieldsW {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h) (arr_chunk_p_yieldsF hms hbW ha hlen hfuel hkey hplain)

/-- 段階60 の形（ブロックはヒープを末尾に伸ばすだけ）。段階63 で `arr_chunk_p_yieldsW` の系にした。 -/
theorem arr_chunk_p_yields {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&")
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  chunkYields_of_W (arr_chunk_p_yieldsW (W := fun _ => False) hms id ha hlen hfuel
    (fun i hi k' c' s hm hs => hkey i hi k' c' s hm (heapUpd_false_iff.1 hs)) hplain)

end SpinelSem

namespace SpinelSem
set_option linter.unusedSimpArgs false

theorem restore_x_set {E : Env} (hx : List.lookup "%x" E = none) (v : Value) : restoreVars E ["%x"] (E.set "%x" v) = E :=
  restore_set_of_none hx

theorem restore_xy_set {E : Env} (hx : List.lookup "%x" E = none) (hy : List.lookup "%y" E = none) (v : Value) :
    restoreVars E ["%x", "%y"] (E.set "%x" v) = E := by
  have h1 : restoreVars E ["%x"] (E.set "%x" v) = E := restore_set_of_none hx
  simp only [restoreVars, hx, hy] at h1 ⊢
  rw [h1]; exact filter_ne_of_lookup_none hy

/-- **受け渡しの段**: 受けた値をそのまま `yield` するブロック `|%x| yield %x` をつけて呼び出しを重ねても、`ChunkYields` は保たれる
（ブロックを渡した呼び出し `callBlockO` は呼び出し元の変数を積み、ブロックはそれを読んで外のブロックを呼ぶ）。 -/
theorem chunkYields_fwd {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkYields inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkYields (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J ⟨hm, hx, hls⟩ hst hJe hJh hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  obtain ⟨r, s', hrun, he', hh', F, hF, hJn⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' trivial hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hm1 : List.lookup blockMarker (E0.set "%x" v) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      obtain ⟨v', s2, hY2, he2, ht2, hJ2⟩ := hY i hi _ v hJ1 hext hR
      refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
      · rw [yieldBlkO_cons hF]
        simp [bindParams, yieldArgs_one, enumX, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self,
          yieldM, yieldO, hm1, hY2]
        simp at he2
        rw [he2, hrs _ _ hx hls]
      · simpa using hJe _ _ s.env hJ2)
  refine ⟨r, { s' with env := E0, frames := F }, callBlockO_ok hrun hF, rfl, hh', ?_⟩
  simpa using hJe _ _ E0 hJn

end SpinelSem

namespace SpinelSem
set_option linter.unusedSimpArgs false

theorem sendBlock_array_enum (call : Callee) (a : Nat) {f : String} (hf : enumFallback "Array" f true = true)
    (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.ref "Array" a) f vs blk c st =
      callBlockO (call (blockName (methodKey "Array" f)) (.ref "Array" a :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, hf]

theorem builtinEnumTarget_arrChunkY :
    builtinEnumTarget? "Array#%chunk_y&" = some (enumMethod "Array" chunkYName [] [] (enumChunkFwdE chunkPName), true) := by
  with_unfolding_all rfl

/-- 組の配列 `[xs, pr]` の `%chunk_y`（`Enumerator#each` が呼ぶ）も、`xs` の区切りを順にブロックに渡す。 -/
theorem arr_chunk_y_yields {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms1
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkYName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  obtain ⟨t0, ht0⟩ := hst
  have hw' : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p] := by rw [ht0]; exact arrGet_append_list hw _
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw', arrIndex, blockMarker, normIndex]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_p_yields (k := k) hms2 ha hlen hfuel hkey hplain
  have hfw := chunkYields_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX]⟩ ⟨t0, ht0⟩ hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩


theorem builtinEnumTarget_enumrEach :
    builtinEnumTarget? "Enumerator#each&" = some (enumMethod "Enumerator" "each" [] [] (enumrEachE false), true) := by
  with_unfolding_all rfl

/-- **`chunk` の Enumerator の `each`**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、
`xs` の区切りを順にブロックに渡す。 -/
theorem enumr_chunk_each_yields {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms0
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEach]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE false) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨t0, ht0⟩ := hst
  have hf' : fieldsGet st.heap a = some fs := by rw [ht0]; exact fieldsGet_append_list hf _
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf', hmeth]
  have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
    cases c.mode <;> rfl
  simp only [caseM, hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 19 (by decide)]
  simp [enumrKinds, enumrCallE, enumrValueKinds, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf', hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_array_enum _ _ (by decide)]
  have hin := arr_chunk_y_yields (k := k) (c := c) hms1 hms2 hw ha hlen hfuel hkey hplain
  have hfw := chunkYields_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ ⟨t0, ht0⟩ hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩


theorem builtinEnumTarget_arrChunkE :
    builtinEnumTarget? "Array#%chunk_e" = some (enumMethod "Array" chunkEName [cmpA] [] (enumChunkEnumrE chunkYName), false) := by
  with_unfolding_all rfl

/-- **`xs.chunk { ... }`**（`%chunk_e(pr)`）は、ヒープの末尾に組の配列 `[xs, pr]` と、その `%chunk_y` を覚えた Enumerator を作る。 -/
theorem arr_chunk_enumr {ms : Methods} {k b p : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms "Array#%chunk_e") :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) "%chunk_e" [.ref "Proc" p] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs] }) ∧
      fieldsGet (st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs]) (st.heap.length + 1) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" st.heap.length ∧ Env.lookup fs enumrMeth = .sym "%chunk_y" := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [dispatch, dispatchO]
  rw [table_succ]
  simp [invokeO, methodKey, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkE, invokeBuiltinO, invokeDefO,
    enumMethod, enumChunkEnumrE]
  have hpr : (Expr.new "Enumerator" [Expr.arr [Expr.self, Expr.var cmpA], Expr.sym chunkYName, Expr.nil]).hasProcRet = false := by
    decide
  simp only [hpr, withHomeO_false]
  simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, Env.lookup, cmpA, arrLit, allocO, bindO]
  simp only [table_succ]
  simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  rfl


def chunkSize (st : ChunkSt) : Nat := st.2.length + st.1.toList.length

theorem chunkStep_size (st : ChunkSt) (kx : Value × Value) : chunkSize (chunkStep st kx) ≤ chunkSize st + 1 := by
  obtain ⟨cur, acc⟩ := st
  cases cur with
  | none => simp [chunkStep, chunkSize]
  | some ws =>
    obtain ⟨w, s⟩ := ws
    by_cases h : w = kx.1
    · simp [chunkStep, chunkSize, h]
    · simp [chunkStep, chunkSize, h]

theorem foldl_chunkStep_size (l : List (Value × Value)) (st : ChunkSt) :
    chunkSize (l.foldl chunkStep st) ≤ chunkSize st + l.length := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih =>
    have h1 := chunkStep_size st kx
    have h2 := ih (chunkStep st kx)
    simp only [List.foldl, List.length_cons]; omega

/-- 区切りの数は要素の数以下。 -/
theorem chunkRuns_length_le (kxs : List (Value × Value)) : (chunkRuns kxs).length ≤ kxs.length := by
  have := foldl_chunkStep_size kxs (none, [])
  simpa [chunkRuns, chunkAcc, chunkSize] using this

theorem restoreVars_lookup_notin (saved : Env) {ls : List String} {x : String} (h : x ∉ ls) (env : Env) :
    List.lookup x (restoreVars saved ls env) = List.lookup x env := by
  induction ls generalizing env with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [restoreVars]
    rw [ih h.2]
    cases List.lookup y saved with
    | some v => exact lookup_set_ne _ _ h.1
    | none => exact lookup_filter_ne _ h.1

theorem restoreVars_lookup_none (saved : Env) {ls : List String} {x : String} (hs : List.lookup x saved = none) :
    ∀ env, (List.lookup x env = none ∨ x ∈ ls) → List.lookup x (restoreVars saved ls env) = none := by
  induction ls with
  | nil => intro env h; simp only [List.not_mem_nil, or_false] at h; exact h
  | cons y ys ih =>
    intro env h
    simp only [restoreVars]
    apply ih
    by_cases hxy : x = y
    · subst hxy; left; simp only [hs]; exact lookup_filter_self _ _
    · rcases h with h | h
      · left
        cases List.lookup y saved with
        | some v => rw [lookup_set_ne _ _ hxy]; exact h
        | none => rw [lookup_filter_ne _ hxy]; exact h
      · simp only [List.mem_cons, hxy, false_or] at h; right; exact h


end SpinelSem
