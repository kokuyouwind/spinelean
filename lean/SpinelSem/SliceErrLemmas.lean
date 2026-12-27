import SpinelSem.ChunkReservedLemmas
import SpinelSem.SliceEachLemmas

/-!
# `chunk_while`・`slice_when` のブロックが例外で止まるとき

docs/decisions/2026-12-04-slice-raise-rotate.md。`xs.slice_when { |a, b| ... }`・`xs.chunk_while { |a, b| ... }` のブロック（`harness/ast.rb`
が Proc にする）が、となりどうしの `ys[m-1]`・`ys[m]` で例外を起こすとき、CRuby は先頭 `m` 個で閉じた区切りをブロックに渡したあと、
その例外で止まる（`enum.c` の `slicewhen_ii` は要素を1つ受けるたびに Proc を呼ぶ）。

評価器を開いて示すのは `SliceEachLemmas.lean` の `arr_slice_p_core` だけで、ここではその例外の場合を、`YieldProtocol.lean` の
受け渡しの段（`chunkErrStopsW_layer`・`enumr_fwd_pack_errStops`・`enumr_fwd_each_errStops`）に通し、Enumerator のメソッドの一般の仕様
（`enumr_map_errW`・`enumr_to_a_errW`・`enumr_select_errW` など）に渡す。

- `SliceProcErr`: Proc についての前提をまとめたもの（先頭 `m` 個までは状態を変えずに値を返し、`ys[m-1]`・`ys[m]` で例外）
- `arr_slice_p_errStopsF_v`・`arr_slice_y_errStopsF_v`・`enumr_slice_pack_errStopsF_v`・`enumr_slice_each_errStopsF_v`: 区切り
  `(sliceAcc cut (ys.take m)).2` を順にブロックに渡したあと、同じ例外で止まる（ブロックは `break` してもよい。`ChunkErrStopsW`）
- `enumr_slice_packErrF_v`: 結果の配列を先に作ってある形（`map`・`to_a`・`select` などの本体が呼ぶ。`ChunkErrW`）
- `enumr_slice_map_err`・`enumr_slice_to_a_err`・`enumr_slice_select_err`: Enumerator の `map`・`to_a`・`select` が同じ例外で止まる

Spinel はこの形で CRuby と違う（区切りを先に全部作るので、例外の前の区切りをブロックに渡さない）。下書きは
`reports/2026-12-04-slice-when-eager-raise.md`。
-/

namespace SpinelSem


/-- **Proc が例外で止まる前提**: Proc `p` は、先頭 `m` 個の要素のとなりどうし `ys[i-1]`・`ys[i]`（`0 < i < m`）では状態を
変えずに値を返し、その真偽が `g`。`ys[m-1]`・`ys[m]` では例外 `.exc cl msg rv` で止まる（ヒープは末尾に足すだけで、出力は変えない）。
呼び出しの状態の前提は、ヒープが `h` を `W` の番地だけ書き換えたものであること。 -/
structure SliceProcErr (W : Nat → Prop) (ms : Methods) (mode : IntMode) (h : Heap) (p : Nat) (ys : List Value)
    (g : Value → Value → Bool) (m : Nat) (cl msg : String) (rv : Value) : Prop where
  pos : 0 < m
  lt : m < ys.length
  ok : ∀ i (h0 : 0 < i) (hi : i < m) k' (c' : Ctx) (s : St), c'.mode = mode → HeapUpd W h s.heap →
    ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, ys[i - 1]'(by omega), ys[i]'(by omega)] c' s = (.ok v, s) ∧
      v.truthy = g (ys[i - 1]'(by omega)) (ys[i]'(by omega))
  err : ∀ k' (c' : Ctx) (s : St), c'.mode = mode → HeapUpd W h s.heap →
    ∃ s', table ms (k' + 1) procCallName [.ref "Proc" p, ys[m - 1]'(by omega), ys[m]'(by omega)] c' s =
      (.error (.exc cl msg rv), s') ∧ s'.out = s.out ∧ ∃ t, s'.heap = s.heap ++ t

/-- 書き換えてよい番地を狭めても、前提は保たれる。 -/
theorem SliceProcErr.mono {W W' : Nat → Prop} {ms : Methods} {mode : IntMode} {h : Heap} {p : Nat} {ys : List Value}
    {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value} (hW : ∀ j, W' j → W j)
    (hp : SliceProcErr W ms mode h p ys g m cl msg rv) : SliceProcErr W' ms mode h p ys g m cl msg rv :=
  ⟨hp.pos, hp.lt, fun i h0 hi k' c' s hm hu => hp.ok i h0 hi k' c' s hm (hu.mono hW),
    fun k' c' s hm hu => hp.err k' c' s hm (hu.mono hW)⟩

/-- 結果の配列を先に作った（番地 `h.length` の空の配列を足し、そこだけを書き換える）ヒープでも、前提は保たれる。 -/
theorem SliceProcErr.alloc {ms : Methods} {mode : IntMode} {h : Heap} {p : Nat} {ys : List Value}
    {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hp : SliceProcErr (fun j => h.length ≤ j) ms mode h p ys g m cl msg rv) :
    SliceProcErr (· = h.length) ms mode (h ++ [.arr []]) p ys g m cl msg rv :=
  ⟨hp.pos, hp.lt, fun i h0 hi k' c' s hm hu => hp.ok i h0 hi k' c' s hm (heapUpd_alloc_mono hu),
    fun k' c' s hm hu => hp.err k' c' s hm (heapUpd_alloc_mono hu)⟩

/-- 先頭 `m` 個で閉じた区切りは、全体の区切りの先頭にある（`sliceRF` を短いほうに読み替える）。 -/
theorem sliceRF_take_prefix {cut : Value → Value → Bool} {ys : List Value} {m lo i : Nat} {H : Heap} {v : Value}
    (hi : i < (sliceAcc cut (ys.take m)).2.length) (hR : sliceRF lo (sliceRuns cut ys) i H v) :
    sliceRF lo (sliceAcc cut (ys.take m)).2 i H v := by
  obtain ⟨_, q, h1, h2, h3⟩ := hR
  obtain ⟨rest, hrest⟩ := sliceAcc_take_prefix cut ys m
  refine ⟨hi, q, h1, h2, ?_⟩
  rw [h3]
  have : ∀ (L : List (List Value)) (hL : L = (sliceAcc cut (ys.take m)).2 ++ rest) (h' : i < L.length),
      L[i] = (sliceAcc cut (ys.take m)).2[i] := by
    intro L hL h'; subst hL; exact List.getElem_append_left hi
  exact congrArg some (this _ hrest _)

/-- Proc（lambda でないもの）の本体が Ruby の例外で止まれば、呼び出しも同じ例外で止まる（ローカル変数と呼び出し元の変数の積みを戻す）。 -/
theorem table_proc_call_exc {ms : Methods} {k : Nat} {p : Nat} {ps : List String} {body : Expr} {env : Env}
    {ws : List Value} {c : Ctx} {st st2 : St} {cl msg : String} {rv : Value}
    (hf : ms.find? procCallName = none) (hbt : blockTarget? ms procCallName = none)
    (hpt : procArgTarget? ms procCallName = none)
    (hh : st.heap[p]? = some (.proc false ps body env))
    (hb : denote (table ms k) body c { st with env := bindParams env ps (yieldArgs ps ws st.heap) } = (.error (.exc cl msg rv), st2))
    (hp : body.hasProcRet = false := by no_proc_ret)
    (hr : procRest? ps = none := by no_proc_rest) :
    table ms (k + 1) procCallName (.ref "Proc" p :: ws) c st =
      (.error (.exc cl msg rv), { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, hf, hbt, hpt, invokeProcO, procCallO, hr, procApplyO, hh, hb, hp]

/-! ## 中心の繰り返しと受け渡しの段 -/

/-- **`%chunk_while_p(pr)`・`%slice_when_p(pr)` が Proc の例外で止まる**: `SliceProcErr` のもとで、先頭 `m` 個で閉じた区切り
`(sliceAcc cut (ys.take m)).2` の配列を順にブロックに渡したあと、Proc と同じ例外で止まる。ブロックは番地 `W` を書き換えてよく、
`break` で抜けてもよい（`ChunkErrStopsW`）。 -/
theorem arr_slice_p_errStopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hp : SliceProcErr W ms c.mode h p ys g m cl msg rv) :
    ChunkErrStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceAcc (sliceCut inv g) (ys.take m)).2.length
      (sliceRF h.length (sliceAcc (sliceCut inv g) (ys.take m)).2) (.exc cl msg rv) := by
  intro y st J Q _ hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hcase⟩ := arr_slice_p_core inv (m := m) (n := (sliceAcc (sliceCut inv g) (ys.take m)).2.length)
    (k := k) hms hbW ha hfuel (Nat.le_of_lt hp.lt) hp.ok (fun _ => ⟨hp.pos, hp.err⟩)
    (fun h' => absurd h' (Nat.ne_of_lt hp.lt)) (Nat.le_refl _) y st J Q hst hJe hJh hJ0
    (fun i hi s v hJ hu hR => hy i hi s v hJ hu (sliceRF_take_prefix hi hR))
  refine ⟨r, s', hr, ?_⟩
  rcases hcase with ⟨hmeq, -⟩ | ⟨-, hr', hu, e, F, hJ⟩ | ⟨e, hre, hQ⟩
  · exact absurd hmeq (Nat.ne_of_lt hp.lt)
  · exact .inl ⟨hr', hu, e, F, hJ⟩
  · exact .inr ⟨e, hre, hQ⟩

/-- 組の配列 `[xs, pr]` の `%chunk_while_y`・`%slice_when_y` も、`arr_slice_p_errStopsF_v` と同じく止まる。 -/
theorem arr_slice_y_errStopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hp : SliceProcErr W ms c.mode h p ys g m cl msg rv) :
    ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceAcc (sliceCut inv g) (ys.take m)).2.length
      (sliceRF h.length (sliceAcc (sliceCut inv g) (ys.take m)).2) (.exc cl msg rv) :=
  chunkErrStopsW_layer (ls := [enumX]) (table ms (k + 2)) c (fun E v hx _ => restore_x_set hx v)
    (arr_slice_p_errStopsF_v inv (k := k) hms2 hbW ha hfuel hp)
    (fun Y st hst => arr_slice_y_unfold inv hms1 (hst.arrGet hwW hw)) ⟨rfl, rfl, by simp [enumX]⟩

/-- **`chunk_while`・`slice_when` の Enumerator の `%each_pack` が Proc の例外で止まる**（Enumerable の本体が呼ぶ `each`）。 -/
theorem enumr_slice_pack_errStopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hp : SliceProcErr W ms c.mode h p ys g m cl msg rv) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceAcc (sliceCut inv g) (ys.take m)).2.length
      (sliceRF h.length (sliceAcc (sliceCut inv g) (ys.take m)).2) (.exc cl msg rv) :=
  enumr_fwd_pack_errStops (fwdMeth_slice inv) hms0 haW hf hrecv hmeth
    (arr_slice_y_errStopsF_v inv hms1 hms2 hwW hbW hw ha hfuel hp)

/-- **`chunk_while`・`slice_when` の Enumerator の `each` が Proc の例外で止まる**: `enumr_slice_pack_errStopsF_v` の `each` 版。 -/
theorem enumr_slice_each_errStopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hp : SliceProcErr W ms c.mode h p ys g m cl msg rv) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceAcc (sliceCut inv g) (ys.take m)).2.length
      (sliceRF h.length (sliceAcc (sliceCut inv g) (ys.take m)).2) (.exc cl msg rv) :=
  enumr_fwd_each_errStops (fwdMeth_slice inv) hms0 haW hf hrecv hmeth
    (arr_slice_y_errStopsF_v inv hms1 hms2 hwW hbW hw ha hfuel hp)

/-- 結果の配列（番地 `h.length`）を先に作ってある形: `%each_pack` は、新しい番地（`h.length + 1` 以降）に作った区切りの配列を
順に渡したあと、Proc の例外で止まる（ブロックは `break` しない。`ChunkErrW`）。`map`・`to_a`・`select` などの本体が呼ぶ形。 -/
theorem enumr_slice_packErrF_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hp : SliceProcErr (fun j => h.length ≤ j) ms c.mode h p ys g m cl msg rv) :
    ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []])
      (sliceAcc (sliceCut inv g) (ys.take m)).2.length
      (sliceRF (h.length + 1) (sliceAcc (sliceCut inv g) (ys.take m)).2) (.exc cl msg rv) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_slice_pack_errStopsF_v inv (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hfuel hp.alloc
  simpa using chunkErrW_of_errStopsW this

/-- **`chunk_while`・`slice_when` の Enumerator の `map` が Proc の例外で止まる**: `xs.slice_when { |a, b| ... }.map { |r| ... }` は、
`SliceProcErr` のもとで、先頭 `m` 個で閉じた区切りの配列を順にブロックに渡したあと、Proc と同じ例外で止まる。 -/
theorem enumr_slice_map_err (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool} {m : Nat} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hp : SliceProcErr (fun j => h.length ≤ j) ms c.mode h p ys g m cl msg rv)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (sliceAcc (sliceCut inv g) (ys.take m)).2.length) vs s v, J i vs s →
      HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      sliceRF (h.length + 1) (sliceAcc (sliceCut inv g) (ys.take m)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env),
        J (sliceAcc (sliceCut inv g) (ys.take m)).2.length vs { s' with env := e, frames := F } :=
  enumr_map_errW hms (ValsOther.of_meth hf hmeth (by cases inv <;> decide)) (enumr_slice_packErrF_v inv (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hp)
    Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
