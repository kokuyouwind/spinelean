import SpinelSem.ChunkKeyWhileLemmas

/-!
# `chunk` のブロックが `_` で始まるほかの Symbol を返したときの RuntimeError

docs/decisions/2026-12-03-chunk-reserved-key.md。CRuby の `chunk`（enum.c の `chunk_ii`）は、ブロックの値（キー）が
`:_alone`・`:_separator` 以外の `_` で始まる Symbol なら RuntimeError（`symbols beginning with an underscore are reserved`）を
起こす。意味論（`enumChunkPE`）はこの手順どおりだが、一般の仕様はキーを `ChunkKey`（予約された
Symbol を含まない）に限っていた。その場合の仕様を足した。予約された Symbol の名前 `ReservedSym` は `ChunkModel.lean`、
区切りを渡したあと決まった失敗で止まる形 `ChunkErrW` は `YieldProtocol.lean`、中心の繰り返しと受け渡しの段の仕様
（`arr_chunk_p_errK`・`enumr_chunk_pack_errK`・`enumr_chunk_each_errK`）は `ChunkPLemmas.lean`・`ChunkEachLemmas.lean` にある。
ここには次を置く。

- `enumr_map_errW`: **Enumerator の `map` の一般の仕様（`%each_pack` が途中で例外で止まるとき）**。それまでに渡された値について
  ブロックを呼んだあと、同じ例外で止まる
- `enumr_chunk_map_errK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `map`
-/

namespace SpinelSem


/-! ### Enumerator の `map` -/

/-- **Enumerator の `map` が止まる形**（`enumr_map_yieldsW` の失敗版）: `%each_pack` が `n` 個を渡したあと例外で止まれば、
`map` も同じ例外で止まる。止まったときの状態は、`env`・`frames` を除いて `J n` を満たす（`vs` はそれまでに集めた値）。 -/
theorem enumr_map_errW {ms : Methods} {k a n : Nat} {cl m : String} {rv : Value} {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop}
    (hms : NoDef ms "Enumerator#map&") (hvo : ValsOther h a)
    (hpack : ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) n R (.exc cl m rv))
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < n) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap → h.length < s.heap.length →
      R i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl m rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ ∃ (vs : List Value) (e : Env) (F : List Env), J n vs { s' with env := e, frames := F } :=
  (enumr_map_endW hms hvo rfl Y st J hst hJe hJh hJq hJ0 hY).2 cl m rv hpack

/-- **`chunk` の Enumerator の `map` が途中の要素で止まる**: `xs.chunk { |x| key }.map { |k, v| ... }` は、`xs` の先頭の
`ks.length` 個のキーが `ChunkKey` で、次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、ブロック（Proc）が例外
`.exc cl msg rv` を起こす）なら、それまでに閉じた区切り `[キー, 要素の配列]` を順にブロックに渡したあと、同じ例外で止まる。 -/
theorem enumr_chunk_map_errG {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error (.exc cl msg rv), s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } := by
  have hpack := ChunkErrW.mono_R (fun _ _ _ h => runRF_runR h)
    (enumr_chunk_pack_errGF (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck)
  exact enumr_map_errW hms (ValsOther.of_meth hf hmeth) hpack Y st J hst hJe hJh hJq hJ0 hY

/-- **`chunk` の Enumerator の `map` が予約された Symbol のキーで止まる**: `xs.chunk { |x| key }.map { |k, v| ... }` は、
`xs` の先頭の `ks.length` 個のキーが `ChunkKey` で、次のキーが予約された Symbol なら、それまでに閉じた区切り
`[キー, 要素の配列]` を順にブロックに渡したあと、`chunkReservedError`（RuntimeError）で止まる。 -/
theorem enumr_chunk_map_errK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkAccK (ks.zip ys)).2.length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkAccK (ks.zip ys)).2 i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.error chunkReservedError, s') ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧
      ∃ (vs : List Value) (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length vs { s' with env := e, frames := F } :=
  enumr_chunk_map_errG hms hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck Y st J hst hJe hJh hJq hJ0 hY

end SpinelSem
