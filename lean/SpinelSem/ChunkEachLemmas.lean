import SpinelSem.ChunkPLemmas

/-!
# 段階60: ブロックを覚える `chunk` の Enumerator の `each`（受け渡しの段）

docs/decisions/2026-12-03-chunk-each.md・docs/decisions/2026-12-04-yield-protocol.md。`xs.chunk { |x| key }`（すぐに `.to_a` を
つけない形）を、`harness/ast.rb` は `xs.%chunk_e(proc { |x| key })` にする。`%chunk_e` は組の配列 `[xs, pr]` を作り、その `%chunk_y` を
覚えた Enumerator を返す（`arr_chunk_enumr`）。その Enumerator の `each { |k, v| ... }`（Enumerable の本体からは `%each_pack`）は
組の配列の `%chunk_y` を呼び、`%chunk_y` は `xs.%chunk_p(pr)` を呼ぶ。どちらも、受けた値をそのまま `yield` するブロックをつけて
呼ぶだけ。

    Enumerator の each・%each_pack  →  組の配列 [xs, pr] の %chunk_y  →  配列 xs の %chunk_p(pr)

いちばん下の `%chunk_p` の仕様は `ChunkPLemmas.lean` にある。このファイルは、上の2つの段でも同じ仕様が成り立つことを示す。

## 証明の組み立て

段ごとに評価器を開いて示すのは、**メソッドを開く等式** だけ: その段の呼び出しは、1つ下の段の呼び出しに `blockCallEnd` を
かぶせたものに等しい（`arr_chunk_y_unfold`、Enumerator は `enumr_fwd_pack_unfold`・`enumr_fwd_each_unfold`）。この形の呼び出しに
ついては、`YieldProtocol.lean` の `packStopsW_layer`・`chunkErrStopsW_layer` が、下の段の仕様から上の段の仕様を出す。Enumerator の
段は `chunk_while`・`slice_when`（`SliceEachLemmas.lean`）と共通なので、覚えているメソッドを引数にした形で示してある
（`enumr_fwd_pack_stops` など）。

段ごとの定理は、終わり方の違う 2 本（正常に終わる `*_stopsK` と、予約された Symbol のキーで止まる `*_errStopsK`）をこうして出し、
残りは `ChunkPLemmas.lean` と同じやり方でその系にしている（段階60〜78 では形ごとに評価器を開いていた。主張は変えていない）。

| 形 | キー | ブロックの `break` | 終わり方 | 何から従うか |
| --- | --- | --- | --- | --- |
| `*_stopsK` | `ChunkKey` | してよい | 正常 | 下の段の `*_stopsK` |
| `*_yieldsK` | `ChunkKey` | しない | 正常 | `*_stopsK` |
| `*_stopsF` | `PlainKey` | してよい | 正常 | `*_stopsK` |
| `*_yieldsF` | `PlainKey` | しない | 正常 | `*_stopsF` |
| `*_yieldsW`・`*_yieldsWK` | 渡す値が新しい番地にあることを言わない（`runR`） | しない | 正常 | `*_yieldsF`・`*_yieldsK` |
| `*_yields`・`*_yieldsK0`・`enumr_chunk_each_yieldsK` | ブロックはヒープの末尾に足すだけ | しない | 正常 | 書き換えてよい番地を空にしたもの |
| `*_errStopsK` | `ChunkKey` のあとに予約された Symbol | してよい | 例外 | 下の段の `*_errStopsK` |
| `*_errK` | 同上 | しない | 例外 | `*_errStopsK` |

Enumerator の `%each_pack` には、`map`・`select`・`partition`・`take_while` などの本体が使う「結果の配列を先に作ってある」形もある
（`enumr_chunk_packSK`・`enumr_chunk_packPK`・`enumr_chunk_pack_errStopsKF` と、その系）。
-/

namespace SpinelSem


/-! ## 組の配列の `%chunk_y` を開く -/

theorem sendBlock_array_enum (call : Callee) (a : Nat) {f : String} (hf : enumFallback "Array" f true = true)
    (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.ref "Array" a) f vs blk c st =
      callBlockO (call (blockName (methodKey "Array" f)) (.ref "Array" a :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, hf]

theorem builtinEnumTarget_arrChunkY :
    builtinEnumTarget? "Array#%chunk_y&" = some (enumMethod "Array" chunkYName [] [] (enumChunkFwdE chunkPName), true) := by
  with_unfolding_all rfl

/-- 組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` は、受けた値をそのまま `yield` するブロックをつけて `xs.%chunk_p(pr)` を呼ぶ。 -/
theorem arr_chunk_y_unfold {ms : Methods} {k w b p : Nat} {c : Ctx} {Y : Blk} {st : St}
    (hms1 : NoDef ms "Array#%chunk_y&") (hw : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p]) :
    table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
        { c with blk := some (fwdBlk (table ms (k + 2)) c [enumX] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Array" w)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms1
  rw [table_succ]
  simp only [blockName, methodKey, chunkYName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw, arrIndex, blockMarker, normIndex]
  rw [sendBlock_array_enum _ _ (by decide)]
  rfl

/-! ## ブロックを覚える Enumerator の段（`chunk`・`chunk_while`・`slice_when` に共通） -/

/-- ブロックを覚える Enumerator が覚えるメソッドの名前: 組の配列 `[xs, pr]` の `%chunk_y`・`%chunk_while_y`・`%slice_when_y`。 -/
def FwdMeth (f : String) : Prop := f = "%chunk_y" ∨ f = "%chunk_while_y" ∨ f = "%slice_when_y"

theorem builtinEnumTarget_enumrEach :
    builtinEnumTarget? "Enumerator#each&" = some (enumMethod "Enumerator" "each" [] [] (enumrEachE false), true) := by
  with_unfolding_all rfl

/-- ブロックを覚える Enumerator（番地 `a`。組の配列（番地 `w`）のメソッド `f` を覚えている）の `%each_pack`（Enumerable の本体が呼ぶ
`each`）は、受けた値をそのまま `yield` するブロックをつけて、組の配列の `f` を呼ぶ。 -/
theorem enumr_fwd_pack_unfold {f : String} (hfm : FwdMeth f) {ms : Methods} {k a w : Nat} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" a)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  -- 覚えているメソッドの名前で、`case` の何番目の枝に入るかが決まる（`enumrKinds` の 19・20・21 番目）
  rcases hfm with rfl | rfl | rfl
  · have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 19 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl
  · have hcs : caseSelect c.mode (Value.sym "%chunk_while_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 20 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 20 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl
  · have hcs : caseSelect c.mode (Value.sym "%slice_when_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 21 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 21 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl

/-- ブロックを覚える Enumerator の `each` も同じ（`enumr_fwd_pack_unfold` の `each` 版）。 -/
theorem enumr_fwd_each_unfold {f : String} (hfm : FwdMeth f) {ms : Methods} {k a w : Nat} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#each&") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f) :
    table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" a)] }) := by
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
  -- 覚えているメソッドの名前で、`case` の何番目の枝に入るかが決まる（`enumrKinds` の 19・20・21 番目）
  rcases hfm with rfl | rfl | rfl
  · have hcs : caseSelect c.mode (Value.sym "%chunk_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 19 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 19 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl
  · have hcs : caseSelect c.mode (Value.sym "%chunk_while_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 20 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 20 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl
  · have hcs : caseSelect c.mode (Value.sym "%slice_when_y") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 21 := by
      cases c.mode <;> rfl
    simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE false)) _ 21 (by decide)]
    simp [enumrKinds, enumrCallE, enumrValueKinds, aseqName, denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
      denoteArgs_nil, List.lookup]
    rw [sendBlock_array_enum _ _ (by decide)]
    rfl

/-- **ブロックを覚える Enumerator の `%each_pack` の段（途中で止まりうる形）**: 番地 `a` の Enumerator が組の配列（番地 `w`）の
メソッド `f` を覚えていれば、`f` の `PackStopsW` から Enumerator の `%each_pack` の `PackStopsW` が従う。 -/
theorem enumr_fwd_pack_stops {f : String} (hfm : FwdMeth f) {W : Nat → Prop} {ms : Methods} {k a w : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hin : PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
      { c with blk := some y } s) h n R) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h n R :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st hst => enumr_fwd_pack_unfold hfm hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **ブロックを覚える Enumerator の `%each_pack` の段（例外で止まる形）**: `enumr_fwd_pack_stops` の `ChunkErrStopsW` 版。 -/
theorem enumr_fwd_pack_errStops {f : String} (hfm : FwdMeth f) {W : Nat → Prop} {ms : Methods} {k a w : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hin : ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h n R (.exc cl m rv)) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h n R (.exc cl m rv) :=
  chunkErrStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st hst => enumr_fwd_pack_unfold hfm hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **ブロックを覚える Enumerator の `each` の段（途中で止まりうる形）**: `enumr_fwd_pack_stops` の `each` 版。 -/
theorem enumr_fwd_each_stops {f : String} (hfm : FwdMeth f) {W : Nat → Prop} {ms : Methods} {k a w : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hms0 : NoDef ms "Enumerator#each&") (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hin : PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
      { c with blk := some y } s) h n R) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) h n R :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st hst => enumr_fwd_each_unfold hfm hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **ブロックを覚える Enumerator の `each` の段（例外で止まる形）**: `enumr_fwd_pack_errStops` の `each` 版。 -/
theorem enumr_fwd_each_errStops {f : String} (hfm : FwdMeth f) {W : Nat → Prop} {ms : Methods} {k a w : Nat}
    {fs : List (String × Value)} {c : Ctx} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop} {cl m : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#each&") (haW : ¬ W a) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Array" w) (hmeth : Env.lookup fs enumrMeth = .sym f)
    (hin : ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" f)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h n R (.exc cl m rv)) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h n R (.exc cl m rv) :=
  chunkErrStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) hin
    (fun Y st hst => enumr_fwd_each_unfold hfm hms0 (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## 組の配列の `%chunk_y` -/

/-- **組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` の一般の仕様（正常に終わる形）**: `arr_chunk_p_stopsK` と同じことが `%chunk_y` でも
成り立つ。区切り `chunkRunsK (ks.zip ys)` を順に、新しい番地に作った配列 `[キー, 要素の配列]`（`runRF`）としてブロックに渡す。
ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい。 -/
theorem arr_chunk_y_stopsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  packStopsW_layer (ls := [enumX]) (table ms (k + 2)) c (fun E v hx _ => restore_x_set hx v)
    (arr_chunk_p_stopsK (k := k) hms2 hbW ha hlen hfuel hkey hck)
    (fun Y st hst => arr_chunk_y_unfold hms1 (hst.arrGet hwW hw)) ⟨rfl, rfl, by simp [enumX]⟩

/-- 組の配列の `%chunk_y` の一般の仕様（途中の要素で止まる形。段階86）: `arr_chunk_p_errStopsG` と同じことが `%chunk_y` でも成り立つ。止まる理由は `ChunkStop`（予約された Symbol のキーか、Proc の例外）。 -/
theorem arr_chunk_y_errStopsG {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop W ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) :=
  chunkErrStopsW_layer (ls := [enumX]) (table ms (k + 2)) c (fun E v hx _ => restore_x_set hx v)
    (arr_chunk_p_errStopsG (k := k) hms2 hbW ha hj hfuel hkey hstop hck)
    (fun Y st hst => arr_chunk_y_unfold hms1 (hst.arrGet hwW hw)) ⟨rfl, rfl, by simp [enumX]⟩

/-- **組の配列の `%chunk_y` の一般の仕様（予約された Symbol のキーで止まる形）**: `arr_chunk_p_errStopsK` と同じことが `%chunk_y` でも
成り立つ。それまでに閉じた区切りを順にブロックに渡したあと、`chunkReservedError` で止まる。ブロックは `break` で抜けてもよい。 -/
theorem arr_chunk_y_errStopsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  arr_chunk_y_errStopsG hms1 hms2 hwW hbW hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-- 段階70: `arr_chunk_y_yieldsF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。
`arr_chunk_y_stopsK` の、ブロックが `break` しない場合。 -/
theorem arr_chunk_y_yieldsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (arr_chunk_y_stopsK hms1 hms2 hwW hbW hw ha hlen hfuel hkey hck)

/-- 段階69: `arr_chunk_y_yieldsF` の、外のブロックが `break` で抜けてよい形。`arr_chunk_y_stopsK` の、キーがすべて `PlainKey` の場合
（区切りは `chunkRuns` と同じになる）。 -/
theorem arr_chunk_y_stopsF {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact arr_chunk_y_stopsK hms1 hms2 hwW hbW hw ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- 段階64: 組の配列 `[xs, pr]` の `%chunk_y`（書き換えてよい番地つき。渡す配列は新しい番地にある）。`arr_chunk_y_stopsF` の、
ブロックが `break` しない場合。 -/
theorem arr_chunk_y_yieldsF {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (arr_chunk_y_stopsF hms1 hms2 hwW hbW hw ha hlen hfuel hkey hplain)

/-- 段階63 の形（`runR`）。段階64 で `arr_chunk_y_yieldsF` の系にした（主張は変えていない）。 -/
theorem arr_chunk_y_yieldsW {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h) (arr_chunk_y_yieldsF hms1 hms2 hwW hbW hw ha hlen hfuel hkey hplain)

/-- 組の配列 `[xs, pr]` の `%chunk_y`（`Enumerator#each` が呼ぶ）も、`xs` の区切りを順にブロックに渡す。
段階60 の形（`arr_chunk_y_yieldsW` の、書き換えてよい番地がない場合）。 -/
theorem arr_chunk_y_yields {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  chunkYields_of_W (arr_chunk_y_yieldsW (W := fun _ => False) hms1 hms2 id id hw ha hlen hfuel
    (fun i hi k' c' s hm hs => hkey i hi k' c' s hm (heapUpd_false_iff.1 hs)) hplain)

/-- 段階70: `arr_chunk_y_yields` の、キーに `ChunkKey` を許す形（ブロックはヒープを末尾に伸ばすだけ）。 -/
theorem arr_chunk_y_yieldsK0 {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runR (chunkRunsK (ks.zip ys))) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h)
    (arr_chunk_y_yieldsK (W := fun _ => False) hms1 hms2 id id hw ha hlen hfuel
      (fun i hi k' c' s hm hs => hkey i hi k' c' s hm (heapUpd_false_iff.1 hs)) hck))

/-- 組の配列 `[xs, pr]` の `%chunk_y`（予約された Symbol のキーで止まる形）。 `arr_chunk_y_errStopsK` の、ブロックが `break` しない場合。 -/
theorem arr_chunk_y_errK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  chunkErrW_of_errStopsW (arr_chunk_y_errStopsK hms1 hms2 hwW hbW hw ha hj hfuel hkey hkeyr hck hr)

/-! ## Enumerator の `%each_pack` -/

/-- **`chunk` の Enumerator の `%each_pack` の一般の仕様（正常に終わる形）**（Enumerable の本体が呼ぶ `each`）: 番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、`arr_chunk_p_stopsK` と同じことが成り立つ。`xs` の区切りを順に、新しい
番地に作った配列 `[キー, 要素の配列]` としてブロックに渡す。ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい。 -/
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
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  enumr_fwd_pack_stops (.inl rfl) hms0 haW hf hrecv hmeth
    (arr_chunk_y_stopsK hms1 hms2 hwW hbW hw ha hlen hfuel hkey hck)

/-- `chunk` の Enumerator の `%each_pack`（途中の要素で止まる形。段階86）: `arr_chunk_y_errStopsG` を受け渡しの段に通したもの。 -/
theorem enumr_chunk_pack_errStopsG {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop W ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) :=
  enumr_fwd_pack_errStops (.inl rfl) hms0 haW hf hrecv hmeth
    (arr_chunk_y_errStopsG hms1 hms2 hwW hbW hw ha hj hfuel hkey hstop hck)

/-- **`chunk` の Enumerator の `%each_pack` の一般の仕様（予約された Symbol のキーで止まる形）**: `arr_chunk_p_errStopsK` と同じことが
成り立つ。それまでに閉じた区切りを順にブロックに渡したあと、`chunkReservedError` で止まる。ブロックは `break` で抜けてもよい。 -/
theorem enumr_chunk_pack_errStopsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  enumr_chunk_pack_errStopsG hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-- 段階70: `enumr_chunk_pack_yieldsF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。
`enumr_chunk_pack_stopsK` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_pack_yieldsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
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
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (enumr_chunk_pack_stopsK hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey hck)

/-- 段階69: `enumr_chunk_pack_yieldsF` の、外のブロックが `break` で抜けてよい形。`enumr_chunk_pack_stopsK` の、キーがすべて
`PlainKey` の場合（区切りは `chunkRuns` と同じになる）。 -/
theorem enumr_chunk_pack_stopsF {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact enumr_chunk_pack_stopsK hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- 段階64: `chunk` の Enumerator の `%each_pack`（書き換えてよい番地つき。渡す配列は新しい番地にある）。`enumr_chunk_pack_stopsF` の、
ブロックが `break` しない場合。 -/
theorem enumr_chunk_pack_yieldsF {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (enumr_chunk_pack_stopsF hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey hplain)

/-- 段階63 の形（`runR`）。段階64 で `enumr_chunk_pack_yieldsF` の系にした（主張は変えていない）。 -/
theorem enumr_chunk_pack_yieldsW {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h)
    (enumr_chunk_pack_yieldsF hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey hplain)

/-- 段階70: `enumr_chunk_pack_yieldsW` の、キーに `ChunkKey` を許す形（渡す値は `runR`）。 -/
theorem enumr_chunk_pack_yieldsWK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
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
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runR (chunkRunsK (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h)
    (enumr_chunk_pack_yieldsK hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hlen hfuel hkey hck)

/-- `chunk` の Enumerator の `%each_pack`（Enumerable の本体が呼ぶ `each`）が途中の要素で止まる（段階87）。
`enumr_chunk_pack_errStopsG` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_pack_errG {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop W ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) :=
  chunkErrW_of_errStopsW (enumr_chunk_pack_errStopsG hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hj hfuel hkey hstop hck)

/-- `enumr_chunk_pack_errG` の、キーが予約された Symbol の場合（`chunkReservedError` で止まる）。 -/
theorem enumr_chunk_pack_errK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  enumr_chunk_pack_errG hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-! ### 結果の配列を先に作ってある形

`to_a`・`select`・`map`・`take_while` などの本体は、結果の配列（番地 `h.length`）を作ってから `%each_pack` を呼び、ブロックの中で
その配列に足す。`partition` は結果の配列を 2 つ作る。その形に合わせて、上の定理のヒープと書き換えてよい番地を具体的にしたもの。 -/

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

/-- `enumr_chunk_packSK` の、キーがすべて `PlainKey` の場合（段階69 の形。区切りは `chunkRuns`）。 -/
theorem enumr_chunk_packS {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (chunkRuns (ks.zip ys)).length
      (runRF (h.length + 1) (chunkRuns (ks.zip ys))) := by
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact enumr_chunk_packSK hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- 段階70: `enumr_chunk_packF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。
`enumr_chunk_packSK` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_packK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkRunsK (ks.zip ys)).length
      (runRF (h.length + 1) (chunkRunsK (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (enumr_chunk_packSK hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck)

/-- 共通の前提をまとめた形: `chunk` の Enumerator の `%each_pack` は、結果の配列（番地 `h.length`）を書き換えてよい形で、
新しい番地（`h.length + 1` 以降）に作った `[キー, 区切りの配列]` を順に渡す。 `enumr_chunk_packS` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_packF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkRuns (ks.zip ys)).length
      (runRF (h.length + 1) (chunkRuns (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (enumr_chunk_packS hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hplain)

/-- `chunk` の Enumerator の `%each_pack` は、`partition` の2つの結果の配列を書き換えてよい形で、新しい番地（`h.length + 2` 以降）に
作った `[キー, 区切りの配列]` を順に渡す（キーは `ChunkKey`。区切りは `chunkRunsK`）。 -/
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
  have := enumr_chunk_pack_yieldsK (W := PartW h) (k := k) (c := c) hms0 hms1 hms2
    (by simp [PartW]; omega) (by simp [PartW]; omega) (by simp [PartW]; omega)
    (fieldsGet_append_list hf [HeapObj.arr [], HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_part_mono hu)) hck
  simpa [Nat.add_assoc] using this

/-- `enumr_chunk_packPK` の、キーがすべて `PlainKey` の場合（段階66 の形。区切りは `chunkRuns`）。 -/
theorem enumr_chunk_packP {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []])
      (chunkRuns (ks.zip ys)).length (runRF (h.length + 2) (chunkRuns (ks.zip ys))) := by
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact enumr_chunk_packPK hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- `enumr_chunk_pack_errStopsG` の、結果の配列（番地 `h.length`）を書き換えてよい形（`map`・`take_while` などが使う形。段階86）。 -/
theorem enumr_chunk_pack_errStopsGF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_errStopsG (W := (· = h.length)) (k := k) (c := c)
    hms0 hms1 hms2 (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth
    (arrGet_append_list hw _) (arrGet_append_list ha _) hj hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu))
    (hstop.of_upd fun _ hu => heapUpd_alloc_mono hu) hck
  simpa using this

/-- `enumr_chunk_pack_errStopsK` の、結果の配列（番地 `h.length`）を書き換えてよい形（`take_while` が使う形）。 -/
theorem enumr_chunk_pack_errStopsKF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  enumr_chunk_pack_errStopsGF hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-- `enumr_chunk_pack_errStopsGF` の、ブロックが `break` しない形（`ChunkErrW`。`map`・`to_a`・`select` などの本体が使う形。段階86）。 -/
theorem enumr_chunk_pack_errGF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop (fun j => h.length ≤ j) ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) :=
  chunkErrW_of_errStopsW (enumr_chunk_pack_errStopsGF hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey hstop hck)

/-- `chunk` の Enumerator の `%each_pack` が、結果の配列（番地 `h.length`）を書き換えてよい形で、新しい番地に作った閉じた区切りを
渡したあと予約された Symbol のキーで止まる（`to_a`・`select`・`filter_map` が使う形）。
`enumr_chunk_pack_errStopsKF` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_pack_errKF {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (chunkAccK (ks.zip ys)).2.length
      (runRF (h.length + 1) (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  enumr_chunk_pack_errGF hms0 hms1 hms2 hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-! ## Enumerator の `each` -/

/-- **`chunk` の Enumerator の `each` の一般の仕様（正常に終わる形）**: `enumr_chunk_pack_stopsK` の `each` 版。番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、`xs` の区切りを順にブロックに渡す。ブロックは番地 `W` を書き換えてよく、
`break` で抜けてもよい。 -/
theorem enumr_chunk_each_stopsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  enumr_fwd_each_stops (.inl rfl) hms0 haW hf hrecv hmeth
    (arr_chunk_y_stopsK hms1 hms2 hwW hbW hw ha hlen hfuel hkey hck)

/-- `chunk` の Enumerator の `each`（途中の要素で止まる形。段階86）: `arr_chunk_y_errStopsG` を受け渡しの段に通したもの。 -/
theorem enumr_chunk_each_errStopsG {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {cl msg : String} {rv : Value}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop W ms c.mode h p ys[ks.length] (.exc cl msg rv)) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) (.exc cl msg rv) :=
  enumr_fwd_each_errStops (.inl rfl) hms0 haW hf hrecv hmeth
    (arr_chunk_y_errStopsG hms1 hms2 hwW hbW hw ha hj hfuel hkey hstop hck)

/-- **`chunk` の Enumerator の `each` の一般の仕様（予約された Symbol のキーで止まる形）**: `enumr_chunk_pack_errStopsK` の `each` 版。 -/
theorem enumr_chunk_each_errStopsK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  enumr_chunk_each_errStopsG hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hj hfuel hkey (.reserved hkeyr hr) hck

/-- 段階70: `enumr_chunk_each_yields` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。
`enumr_chunk_each_stopsK` の、ブロックが `break` せず、ヒープの末尾に足すだけの場合。 -/
theorem enumr_chunk_each_yieldsK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runR (chunkRunsK (ks.zip ys))) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h) (chunkYieldsW_of_packStopsW
    (enumr_chunk_each_stopsK (W := fun _ => False) hms0 hms1 hms2 id id id hf hrecv hmeth hw ha hlen hfuel
      (fun i hi k' c' s hm hs => hkey i hi k' c' s hm (heapUpd_false_iff.1 hs)) hck)))

/-- **`chunk` の Enumerator の `each`**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の `%chunk_y` を覚えていれば、
`xs` の区切りを順にブロックに渡す。 段階60 の形（`enumr_chunk_each_yieldsK` の、キーがすべて `PlainKey` の場合）。 -/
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
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact enumr_chunk_each_yieldsK hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- **`chunk` の Enumerator の `each` が予約された Symbol のキーで止まる**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の
`%chunk_y` を覚えていて、`xs` の先頭の `ks.length` 個のキーが `ChunkKey`、次のキーが予約された Symbol なら、`each` はそれまでに
閉じた区切り `[キー, 要素の配列]` を順にブロックに渡したあと、`chunkReservedError`（RuntimeError）で止まる。
`enumr_chunk_each_errStopsK` の、ブロックが `break` しない場合。 -/
theorem enumr_chunk_each_errK {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys ks : List Value} {r : String}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  chunkErrW_of_errStopsW (enumr_chunk_each_errStopsK hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hj hfuel hkey hkeyr hck hr)

/-! ## `xs.chunk { ... }` が Enumerator を作る -/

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
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
    denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, Env.lookup, cmpA, arrLit, allocO, bindO]
  simp only [table_succ]
  simp [invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]
  rfl

end SpinelSem
