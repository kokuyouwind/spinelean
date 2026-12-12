import SpinelSem.HashSliceConsEwoLemmas

/-!
# Hash の `each_slice(n)`・`each_cons(n)` の Enumerator に `each_with_object(memo)` と `with_index(off)` を両方重ねた `%each_pack`

docs/decisions/2026-12-12-hash-slice-cons-ewo-wi.md。Hash の区切り・窓の Enumerator は回しているあいだだけ Hash の番地を書き換える
（`ChunkStopsETX` の `T`）ので、配列・Range の版（`wi_chunkStopsE`・`ewo_enumr_chunkStopsE`）は使えない。`ChunkStopsETX` を
`chunkStopsETXSG_of_ETX` で `ChunkStopsETXSG` に入れ、`wi_chunkStopsETXSG`・`ewo_enumr_chunkStopsETXSG` を通して
`chunkStopsETX_of_ETXSG` で戻す。

- `wi_chunkStopsETX`・`ewo_enumr_chunkStopsETX`: 中の Enumerator の約束が `ChunkStopsETX` のときの `with_index(off)`・
  `each_with_object(g)` の Enumerator の `%each_pack`（同じ `T` の約束になる）
- `hash_slice_ewo_wi_chunkStopsETX`・`hash_cons_ewo_wi_chunkStopsETX`: `h.each_slice(n).each_with_object(g).with_index(off)`。
  `i` 番目に組 `[[区切り・窓, g], off + i]` を渡す
- `hash_slice_wi_ewo_chunkStopsETX`・`hash_cons_wi_ewo_chunkStopsETX`: `h.each_slice(n).with_index(off).each_with_object(g)`。
  `i` 番目に組 `[[区切り・窓, off + i], g]` を渡す
-/

namespace SpinelSem

/-- **`with_index(off)` の Enumerator の `%each_pack`（中が例外で抜けてよく、回しているあいだだけ番地 `T` を書き換える形）**:
`wi_chunkStopsET` の、`break`・例外で抜けたあとも `T` が戻る（`ChunkStopsETX`）形。`wi_chunkStopsETXSG` の系。 -/
theorem wi_chunkStopsETX {B X : Prop} {W T : Nat → Prop} {ms : Methods} {k a b n : Nat} {off : Int} {c : Ctx} {h : Heap}
    {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&")
    (hb : ChunkStopsETX B X W T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) (hfit : ∀ j : Nat, j ≤ n → Fits c.mode (off + j)) :
    ChunkStopsETX B X W T (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => WiRecv st.heap a b off ∧ Pb st.heap) h n (wiR R0 off h.length) :=
  chunkStopsETX_of_ETXSG (wi_chunkStopsETXSG (G := fun _ _ => True) hms hwi (chunkStopsETXSG_of_ETX hb) hmono hfit
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))

/-- **`each_with_object(g)` の Enumerator の `%each_pack`（中が例外で抜けてよく、回しているあいだだけ番地 `T` を書き換える形）**:
`ewo_enumr_chunkStopsE` の `ChunkStopsETX` 版。`ewo_enumr_chunkStopsETXSG` の系。 -/
theorem ewo_enumr_chunkStopsETX {B X : Prop} {W T : Nat → Prop} {ms : Methods} {k a b n : Nat} {g : Value} {c : Ctx}
    {h : Heap} {Pb : Heap → Prop} {R0 : Nat → Heap → Value → Prop}
    (hms : EnumrFree ms) (hwo : NoDef ms "Enumerator#each_with_object&")
    (hb : ChunkStopsETX B X W T (fun y st => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b]
      { c with blk := some y } st) (fun st => Pb st.heap) h n R0)
    (hmono : RMono R0) :
    ChunkStopsETX B X W T (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" b) (.sym "each_with_object") g ∧ Pb st.heap) h n (ewoRF R0 g h.length) :=
  chunkStopsETX_of_ETXSG (ewo_enumr_chunkStopsETXSG (G := fun _ _ => True) hms hwo (chunkStopsETXSG_of_ETX hb) hmono
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial))

/-- **Hash の `each_slice(n).each_with_object(g).with_index(off)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が
番地 `ha` の Hash（組の列 `es`）の `each_slice(n)` を、番地 `a'` の Enumerator が `b` の `each_with_object(g)` を覚えていれば、
番地 `a` の `with_index(off)` の Enumerator の `%each_pack` は `i` 番目に組 `[[区切り, g], off + i]` を渡す。 -/
theorem hash_slice_ewo_wi_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a a' b ha n : Nat} {g : Value}
    {off : Int} {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hwo : NoDef ms "Enumerator#each_with_object&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y st => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => WiRecv st.heap a a' off ∧ EnumObj st.heap a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h
      (sliceLen es.length n) (wiR (ewoRF (assocSliceR es n h.length) g h.length) off h.length) :=
  wi_chunkStopsETX (Pb := fun H => EnumObj H a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) hms hwi
    (hash_slice_ewo_chunkStopsETX (k := k) hms hwo hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)
    (ewoRF_mono _ _ _ assocSliceR_mono) hfit

/-- **Hash の `each_cons(n).each_with_object(g).with_index(off)` の Enumerator の `%each_pack`**:
`hash_slice_ewo_wi_chunkStopsETX` の `each_cons` 版。`i` 番目に組 `[[窓, g], off + i]` を渡す。 -/
theorem hash_cons_ewo_wi_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a a' b ha n : Nat} {g : Value}
    {off : Int} {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hwo : NoDef ms "Enumerator#each_with_object&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length + 1 - n → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y st => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => WiRecv st.heap a a' off ∧ EnumObj st.heap a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) h
      (es.length + 1 - n) (wiR (ewoRF (assocConsR es n h.length) g h.length) off h.length) :=
  wi_chunkStopsETX (Pb := fun H => EnumObj H a' (.ref "Enumerator" b) (.sym "each_with_object") g ∧ True) hms hwi
    (hash_cons_ewo_chunkStopsETX (k := k) hms hwo hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel)
    (ewoRF_mono _ _ _ assocConsR_mono) hfit

/-- **Hash の `each_slice(n).with_index(off).each_with_object(g)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が
番地 `ha` の Hash（組の列 `es`）の `each_slice(n)` を、番地 `a'` の Enumerator が `b` の `with_index(off)` を覚えていれば、
番地 `a` の `each_with_object(g)` の Enumerator の `%each_pack` は `i` 番目に組 `[[区切り, off + i], g]` を渡す。 -/
theorem hash_slice_wi_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a a' b ha n : Nat} {g : Value}
    {off : Int} {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hwo : NoDef ms "Enumerator#each_with_object&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_slice&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_slice") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y st => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" a') (.sym "each_with_object") g ∧ WiRecv st.heap a' b off ∧ True) h
      (sliceLen es.length n) (ewoRF (wiR (assocSliceR es n h.length) off h.length) g h.length) :=
  ewo_enumr_chunkStopsETX (Pb := fun H => WiRecv H a' b off ∧ True) hms hwo
    (wi_chunkStopsETX (k := k + 2) (Pb := fun _ => True) hms hwi
      (hash_slice_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel) assocSliceR_mono hfit)
    (wiR_mono _ _ _ assocSliceR_mono)

/-- **Hash の `each_cons(n).with_index(off).each_with_object(g)` の Enumerator の `%each_pack`**:
`hash_slice_wi_ewo_chunkStopsETX` の `each_cons` 版。`i` 番目に組 `[[窓, off + i], g]` を渡す。 -/
theorem hash_cons_wi_ewo_chunkStopsETX {B X : Prop} {W : Nat → Prop} {ms : Methods} {k a a' b ha n : Nat} {g : Value}
    {off : Int} {fs : List (String × Value)} {es : List (Value × Value)} {d : Value} {m : Nat} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hwi : NoDef ms "Enumerator#with_index&") (hwo : NoDef ms "Enumerator#each_with_object&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Hash#each_cons&") (hbW : ¬ W b) (haW : ¬ W ha)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Hash" ha)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hh : hashGet h ha = some (es, d, m)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length + 1 - n → Fits c.mode (off + j)) :
    ChunkStopsETX B X W (· = ha) (fun y st => table ms (k + 8) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st)
      (fun st => EnumObj st.heap a (.ref "Enumerator" a') (.sym "each_with_object") g ∧ WiRecv st.heap a' b off ∧ True) h
      (es.length + 1 - n) (ewoRF (wiR (assocConsR es n h.length) off h.length) g h.length) :=
  ewo_enumr_chunkStopsETX (Pb := fun H => WiRecv H a' b off ∧ True) hms hwo
    (wi_chunkStopsETX (k := k + 2) (Pb := fun _ => True) hms hwi
      (hash_cons_enumr_chunkStopsETX hms0 hms1 hbW haW hWt hf hrecv hmeth harg hh hn hn' hfuel) assocConsR_mono hfit)
    (wiR_mono _ _ _ assocConsR_mono)

end SpinelSem
