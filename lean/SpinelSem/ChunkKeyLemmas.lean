import SpinelSem.EnumrSelectLemmas

/-!
# 段階70: `chunk` のブロックが Symbol・nil・特別な Symbol を返す場合

docs/decisions/2026-12-03-chunk-keys.md。CRuby の `chunk`（enum.c の `chunk_ii`）は、ブロックの値（キー）が

- nil か `:_separator` なら、その要素を捨てる（ためている区切りがあれば、そこで区切りを閉じる）
- `:_alone` なら、その要素だけの区切り `[:_alone, [x]]` を作る（ためている区切りは先に閉じる）
- ほかの `_` で始まる Symbol なら RuntimeError
- それ以外なら、ふつうのキーとして、同じキー（`==`）が続くあいだ同じ区切りに入れる

と扱う。意味論（`enumChunkE`・`enumChunkPE`）は段階50 からこの手順どおりだが、段階60〜69 の一般の仕様はキーを
Integer・true / false・String（`PlainKey`）に限っていた。ここでは

- `chunkRunsK`: 特別な値を含むキーの区切りのモデル。キーがすべてふつう（`NormKey`）なら段階60 の `chunkRuns` と同じ
  （`chunkRunsK_eq_of_norm`）
- `NormKey`: ふつうのキー。`PlainKey` に `_` で始まらない Symbol（`:even` など）を足したもの
- `ChunkKey`: ブロックが返してよい値（`NormKey` と nil・`:_separator`・`:_alone`）
- `arr_chunk_p_yieldsK`: 中心の繰り返し（`%chunk_p`）の一般の仕様。段階64 の `arr_chunk_p_yieldsF` の、キーを `ChunkKey` に
  広げた形（`arr_chunk_p_yieldsF` はキーがすべて `PlainKey` の場合として従う。`arr_chunk_p_yieldsF_of_K`）
- `%chunk_y`・Enumerator の `each`・`%each_pack`・`to_a`・`map` まで同じように広げる
- 区切りの中身の性質: 区切りのキーは nil・`:_separator` にならない、`:_alone` の区切りは要素1つ、区切りの要素をつなぐと
  捨てなかった要素の列になる
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-- ふつうの Symbol の名前（`_` で始まらない）。 -/
def OrdSym (s : String) : Prop := s.toList.head? ≠ some '_'

/-- `chunk` のふつうのキー: Integer・true / false・String（`PlainKey`）と、`_` で始まらない Symbol。`==` は値の等しさ。 -/
def NormKey (v : Value) : Prop := PlainKey v ∨ ∃ s, v = .sym s ∧ OrdSym s

/-- `chunk` のブロックが返してよい値: ふつうのキーと、特別な値 nil・`:_separator`・`:_alone`。
（ほかの `_` で始まる Symbol は RuntimeError になるので含めない。） -/
def ChunkKey (v : Value) : Prop := NormKey v ∨ v = .nil ∨ v = .sym "_separator" ∨ v = .sym "_alone"

theorem PlainKey.norm {v : Value} (h : PlainKey v) : NormKey v := .inl h
theorem NormKey.chunkKey {v : Value} (h : NormKey v) : ChunkKey v := .inl h

/-- 要素を捨てるキー（nil か `:_separator`）か。 -/
def DropKey (k : Value) : Prop := k = .nil ∨ k = .sym "_separator"

instance (k : Value) : Decidable (DropKey k) := by unfold DropKey; infer_instance

/-- 要素1つぶん進める（`chunk_ii` の手順。特別なキーも扱う）。 -/
def chunkStepK : ChunkSt → Value × Value → ChunkSt
  | (cur, acc), (k, x) =>
    if DropKey k then (none, acc ++ cur.toList)
    else if k = .sym "_alone" then (none, acc ++ cur.toList ++ [(.sym "_alone", [x])])
    else chunkStep (cur, acc) (k, x)

def chunkAccK (kxs : List (Value × Value)) : ChunkSt := kxs.foldl chunkStepK (none, [])

/-- **`chunk` の区切り**（特別なキーを含むモデル）: キーと要素の組の列から、区切り（キーと要素の列）の列。 -/
def chunkRunsK (kxs : List (Value × Value)) : List (Value × List Value) := (chunkAccK kxs).2 ++ (chunkAccK kxs).1.toList

theorem normKey_not_drop {k : Value} (h : NormKey k) : ¬ DropKey k := by
  rcases h with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, hs⟩ <;> simp [DropKey]
  rintro rfl; exact hs (by decide)

theorem normKey_ne_alone {k : Value} (h : NormKey k) : k ≠ .sym "_alone" := by
  rcases h with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, hs⟩ <;> simp
  rintro rfl; exact hs (by decide)

theorem chunkStepK_norm (st : ChunkSt) {k x : Value} (h : NormKey k) : chunkStepK st (k, x) = chunkStep st (k, x) := by
  obtain ⟨cur, acc⟩ := st
  simp [chunkStepK, normKey_not_drop h, normKey_ne_alone h]

/-- キーがすべてふつうなら、段階60 の区切りのモデル `chunkRuns` と同じ。 -/
theorem chunkRunsK_eq_of_norm {kxs : List (Value × Value)} (h : ∀ kx ∈ kxs, NormKey kx.1) : chunkRunsK kxs = chunkRuns kxs := by
  have : ∀ (l : List (Value × Value)) (st : ChunkSt), (∀ kx ∈ l, NormKey kx.1) → l.foldl chunkStepK st = l.foldl chunkStep st := by
    intro l
    induction l with
    | nil => intro st _; rfl
    | cons kx l ih =>
      intro st hl
      obtain ⟨k, x⟩ := kx
      simp only [List.foldl]
      rw [chunkStepK_norm st (hl (k, x) (by simp)), ih _ (fun y hy => hl y (by simp [hy]))]
  simp [chunkRunsK, chunkRuns, chunkAccK, chunkAcc, this kxs _ h]

theorem chunkStepK_acc (st : ChunkSt) (kx : Value × Value) : ∃ more, (chunkStepK st kx).2 = st.2 ++ more := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · exact ⟨cur.toList, by simp [chunkStepK, hd]⟩
  by_cases ha : k = .sym "_alone"
  · subst ha; exact ⟨cur.toList ++ [(.sym "_alone", [x])], by simp only [chunkStepK, hd, ite_false, ite_true]; simp⟩
  simp only [chunkStepK, hd, ha, ite_false]
  exact chunkStep_acc _ _

theorem foldl_chunkStepK_acc (l : List (Value × Value)) (st : ChunkSt) :
    ∃ more, (l.foldl chunkStepK st).2 = st.2 ++ more := by
  induction l generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons kx l ih =>
    obtain ⟨m1, h1⟩ := chunkStepK_acc st kx
    obtain ⟨m2, h2⟩ := ih (chunkStepK st kx)
    exact ⟨m1 ++ m2, by simp [List.foldl, h2, h1]⟩

/-- 先頭 `i` 個で渡し終えた区切りは、全体の区切りの先頭にある。 -/
theorem chunkAccK_take_prefix (kxs : List (Value × Value)) (i : Nat) :
    ∃ rest, chunkRunsK kxs = (chunkAccK (kxs.take i)).2 ++ rest := by
  obtain ⟨m, hm⟩ := foldl_chunkStepK_acc (kxs.drop i) (chunkAccK (kxs.take i))
  refine ⟨m ++ (chunkAccK kxs).1.toList, ?_⟩
  have : chunkAccK kxs = (kxs.drop i).foldl chunkStepK (chunkAccK (kxs.take i)) := by
    simp only [chunkAccK]; rw [← List.foldl_append, List.take_append_drop]
  simp [chunkRunsK, this, hm]

theorem chunkAccK_take_succ (kxs : List (Value × Value)) (i : Nat) (hi : i < kxs.length) :
    chunkAccK (kxs.take (i + 1)) = chunkStepK (chunkAccK (kxs.take i)) kxs[i] := by
  simp only [chunkAccK]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl

/-! ### キーの判定を計算する補題 -/

theorem isAVH_sym_symbol (H : Heap) (s : String) : isAVH H (.sym s) "Symbol" = true := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_sym_nilc (H : Heap) (s : String) : isAVH H (.sym s) "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_nil_symbol (H : Heap) : isAVH H .nil "Symbol" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem normKey_nilc {v : Value} (hv : NormKey v) (H : Heap) : isAVH H v "NilClass" = false := by
  rcases hv with hp | ⟨s, rfl, -⟩
  · exact plainKey_nil hp H
  · exact isAVH_sym_nilc H s

theorem normKey_notRef {v : Value} (hv : NormKey v) : ∀ d y, v ≠ .ref d y := by
  rcases hv with hp | ⟨s, rfl, -⟩
  · exact plainKey_notRef hp
  · intro d y h; cases h

theorem normKey_isObj {v : Value} (hv : NormKey v) : v.isObj = false := by
  rcases hv with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, -⟩ <;> rfl

/-- ふつうのキーと Symbol の `==` は値の等しさ。 -/
theorem normKey_binop_sym {v : Value} (hv : NormKey v) (name : String) (c : Ctx) (st : St) :
    binop .eq v (.sym name) c st = (.ok (.bool (decide (v = .sym name))), st) := by
  rcases hv with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, -⟩ <;>
    simp [binop, binopO, evalBinOp, liftE, Value.isObj]

theorem normKey_ne_sep {k : Value} (h : NormKey k) : k ≠ .sym "_separator" := fun he => normKey_not_drop h (.inr he)

/-- キーどうしの `==` は値の等しさ（段階60 の `plainKey_eq` の、Symbol を含む形）。 -/
theorem normKey_eq {v w : Value} (hv : NormKey v) (hw : NormKey w) (call : Callee) (c : Ctx) (st : St) :
    binopM call .eq w v c st = (.ok (.bool (decide (w = v))), st) := by
  rcases hw with hwp | ⟨s, rfl, -⟩
  · rcases hv with hvp | ⟨s', rfl, -⟩
    · exact plainKey_eq hvp hwp call c st
    · rcases hwp with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩
      · rw [binopM_int _ _ _ _ (by intro d y h; cases h)]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      · rw [binopM_bool]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      · rw [binopM_str]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
  · rw [binopM_sym]
    rcases hv with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s', rfl⟩) | ⟨s', rfl, -⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]

theorem dispatch_sym_to_s (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.sym s) "to_s" [] c st = (.ok (.str s), st) := by
  simp [dispatch, dispatchO, primSendO, evalSend, liftE]

theorem dispatch_str_index (call : Callee) (s : String) (i : Int) (c : Ctx) (st : St) :
    dispatch call (.str s) "[]" [.int i] c st = (.ok (strIndex s i), st) := by
  rw [dispatch_str call s "[]" [.int i]]; simp [evalSend, liftE]

/-- ふつうの Symbol の名前の先頭は `_` でない。 -/
theorem ordSym_index {s : String} (hs : OrdSym s) (mode : IntMode) :
    evalBinOp mode .eq (strIndex s 0) (.str "_") = .ok (.bool false) := by
  unfold strIndex
  cases hl : s.toList with
  | nil => simp [evalBinOp, Value.isObj]
  | cons ch rest =>
    have hc : ch ≠ '_' := by intro he; apply hs; simp [hl, he]
    have hne : String.singleton ch ≠ "_" := by
      intro he; apply hc
      have := congrArg String.toList he
      simpa using this
    simp [evalBinOp, Value.isObj, hne]

/-- `%chunk_p` の本体の、ためている区切りの状態（段階60 の `ChunkCur` の、キーを `NormKey` にした形）。 -/
def ChunkCurK : Option (Value × List Value) → Nat → St → Prop
  | none, _, s => List.lookup enumS s.env = some .nil
  | some (wk, run), L, s => NormKey wk ∧ List.lookup enumW s.env = some wk ∧
      ∃ q, List.lookup enumS s.env = some (.ref "Array" q) ∧ L ≤ q ∧ arrGet s.heap q = some run

theorem arr_chunk_p_yieldsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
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
      HeapUpd W h S.heap ∧ J (chunkRunsK (ks.zip ys)).length S := by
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
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ False) := by
      intro i hi s ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      left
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
            obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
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
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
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
          obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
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
          obtain ⟨v5, s5, hy5, he5, hu5, hJ5⟩ := hy (acc.length + 1) hlt2 _ _ hJ4 (hext3.trans (HeapUpd.append _ _ _)) hR2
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
    obtain ⟨s', hloop, hI⟩ := (each_arr_stops (mode := c.mode) I (fun _ _ => False) (fun i s hI => hI.1) hstep hfuel h0).resolve_right
      (fun ⟨_, _, _, hF⟩ => hF)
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
      refine ⟨hext, ?_⟩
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
      obtain ⟨v3, s3, hy3, he3, hu3, hJ3⟩ := hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, rfl, (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_⟩
      show J (chunkRunsK kxs).length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨S, hS, hSh, hSJ⟩ := key
  rw [hS]
  exact ⟨_, _, rfl, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩




/-! ### 区切りの中身（`chunkRunsK` の性質） -/

theorem chunkStepK_flat (st : ChunkSt) (kx : Value × Value) :
    chunkFlat (chunkStepK st kx) = chunkFlat st ++ (if DropKey kx.1 then [] else [kx.2]) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  by_cases hd : DropKey k
  · simp [chunkStepK, hd, chunkFlat]
  by_cases ha : k = .sym "_alone"
  · subst ha; simp [chunkStepK, hd, chunkFlat]
  · simp only [chunkStepK, hd, ha, ite_false]
    simpa using chunkStep_flat (cur, acc) (k, x)

theorem foldl_chunkStepK_flat (l : List (Value × Value)) (st : ChunkSt) :
    chunkFlat (l.foldl chunkStepK st) = chunkFlat st ++ (l.filter (fun kx => !decide (DropKey kx.1))).map (·.2) := by
  induction l generalizing st with
  | nil => simp
  | cons kx l ih =>
    simp only [List.foldl, ih, chunkStepK_flat]
    by_cases hd : DropKey kx.1 <;> simp [hd, List.filter_cons]

/-- **区切りをつなぐと、捨てなかった要素の列**（キーが nil・`:_separator` の要素だけが消える）。 -/
theorem chunkRunsK_flatten (kxs : List (Value × Value)) :
    ((chunkRunsK kxs).map (·.2)).flatten = (kxs.filter (fun kx => !decide (DropKey kx.1))).map (·.2) := by
  have := foldl_chunkStepK_flat kxs (none, [])
  simpa [chunkFlat, chunkAccK, chunkRunsK] using this

/-- 途中の状態の区切りの性質: キーは nil・`:_separator` でなく、中身は空でなく、`:_alone` の区切りは要素1つ。
ためている区切りのキーは `:_alone` でない。 -/
def ChunkOkK (st : ChunkSt) : Prop :=
  (∀ r ∈ st.2, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1)) ∧
  (∀ r ∈ st.1, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ r.1 ≠ .sym "_alone")

theorem chunkStepK_ok {st : ChunkSt} (h : ChunkOkK st) (kx : Value × Value) : ChunkOkK (chunkStepK st kx) := by
  obtain ⟨cur, acc⟩ := st
  obtain ⟨k, x⟩ := kx
  obtain ⟨hacc, hcur⟩ := h
  have hcur' : ∀ r ∈ cur.toList, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1) := by
    intro r hr
    have := hcur r (by simpa using hr)
    exact ⟨this.1, this.2.1, fun h' => absurd h' this.2.2⟩
  by_cases hd : DropKey k
  · simp only [chunkStepK, hd, ite_true]
    refine ⟨?_, by simp⟩
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hacc r hr
    · exact hcur' r hr
  by_cases ha : k = .sym "_alone"
  · subst ha
    simp only [chunkStepK, hd, ite_false, ite_true]
    refine ⟨?_, by simp⟩
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (hr | hr) | rfl
    · exact hacc r hr
    · exact hcur' r hr
    · simp [DropKey]
  · simp only [chunkStepK, hd, ha, ite_false]
    cases cur with
    | none =>
      refine ⟨hacc, ?_⟩
      intro r hr
      simp [chunkStep] at hr
      subst hr
      exact ⟨hd, by simp, ha⟩
    | some ws =>
      obtain ⟨w, s⟩ := ws
      have hws := hcur (w, s) rfl
      by_cases hw : w = k
      · simp only [chunkStep, hw, ite_true]
        refine ⟨hacc, ?_⟩
        intro r hr
        simp at hr
        subst hr
        exact ⟨hd, by simp, ha⟩
      · simp only [chunkStep, hw, ite_false]
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_append.1 hr with hr | hr
          · exact hacc r hr
          · simp at hr; subst hr; exact ⟨hws.1, hws.2.1, fun h' => absurd h' hws.2.2⟩
        · intro r hr
          simp at hr
          subst hr
          exact ⟨hd, by simp, ha⟩

theorem chunkRunsK_ok (kxs : List (Value × Value)) :
    ∀ r ∈ chunkRunsK kxs, ¬ DropKey r.1 ∧ r.2 ≠ [] ∧ (r.1 = .sym "_alone" → r.2.length = 1) := by
  have : ∀ (l : List (Value × Value)) st, ChunkOkK st → ChunkOkK (l.foldl chunkStepK st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons kx l ih => intro st h; exact ih _ (chunkStepK_ok h kx)
  obtain ⟨h1, h2⟩ := this kxs (none, []) ⟨by simp, by simp⟩
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h1 r hr
  · have := h2 r (by simpa [chunkAccK] using hr)
    exact ⟨this.1, this.2.1, fun h' => absurd h' this.2.2⟩

/-- **区切りのキーは nil にも `:_separator` にもならない**。 -/
theorem chunkRunsK_key_not_drop (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.1 ≠ .nil ∧ r.1 ≠ .sym "_separator" :=
  fun r hr => by have := (chunkRunsK_ok kxs r hr).1; simp only [DropKey, not_or] at this; exact this

/-- **どの区切りも空でない**。 -/
theorem chunkRunsK_ne_nil (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.2 ≠ [] :=
  fun r hr => (chunkRunsK_ok kxs r hr).2.1

/-- **`:_alone` の区切りは要素1つ**。 -/
theorem chunkRunsK_alone (kxs : List (Value × Value)) : ∀ r ∈ chunkRunsK kxs, r.1 = .sym "_alone" → r.2.length = 1 :=
  fun r hr => (chunkRunsK_ok kxs r hr).2.2

/-- 段階70: 段階64 の `arr_chunk_p_yieldsF`（キーは `PlainKey`）は、`arr_chunk_p_yieldsK` からも従う（主張は同じ）。 -/
theorem arr_chunk_p_yieldsF_of_K {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  have hn : chunkRunsK (ks.zip ys) = chunkRuns (ks.zip ys) :=
    chunkRunsK_eq_of_norm (fun kx hkx => (hplain _ (List.of_mem_zip hkx).1).norm)
  rw [← hn]
  exact arr_chunk_p_yieldsK hms hbW ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-! ### `%chunk_y`・Enumerator の `each`・`%each_pack`・`to_a`・`select`・`reject`・`map`（キーに `ChunkKey` を許す形） -/

/-- 段階70: `arr_chunk_y_yieldsF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem arr_chunk_y_yieldsK {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&") (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" chunkYName)) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_p_yieldsK (k := k) hms2 hbW ha hlen hfuel hkey hck
  have hfw := chunkYieldsW_fwd (ls := [enumX]) (fun E v hx _ => restore_x_set hx v) hin (table ms (k + 2))
    { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Array" w)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩



/-- 段階70: `enumr_chunk_pack_yieldsF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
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
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro Y st J _ hst hJe hJh hJ0 hY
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
  have hin := arr_chunk_y_yieldsK (k := k) (c := c) hms1 hms2 hwW hbW hw ha hlen hfuel hkey hck
  have hfw := chunkYieldsW_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ hst hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩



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

/-- 段階70: `enumr_chunk_each_yields` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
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
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runR (chunkRunsK (ks.zip ys))) := by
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
  have hin := arr_chunk_y_yieldsK0 (k := k) (c := c) hms1 hms2 hw ha hlen hfuel hkey hck
  have hfw := chunkYields_fwd (ls := [enumX, enumY]) (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v)
    hin (table ms (k + 3)) { c with blk := some Y }
  obtain ⟨r, s', hr, he', hh', hJn⟩ := hfw Y (St.mk [("%block", .bool true), ("self", .ref "Enumerator" a)] st.out
    st.heap st.frames) J ⟨rfl, rfl, by simp [enumX, enumY]⟩ ⟨t0, ht0⟩ hJe hJh (by simpa using hJe _ _ _ hJ0) hY
  dsimp only [blockM] at hr ⊢
  simp only [denote] at hr
  dsimp only [chunkYName] at hr
  rw [hr]
  exact ⟨r, _, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩




/-- 段階70: `enumr_chunk_packF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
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
      (runRF (h.length + 1) (chunkRunsK (ks.zip ys))) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_chunk_pack_yieldsK (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hck
  simpa using this



/-- 段階70: `enumr_chunk_to_a` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_to_aK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (htgt : builtinEnumTarget? ("Enumerator#" ++ f) = some (enumMethod "Enumerator" f [] [] enumrToABody, false))
    (hms : NoDef ms ("Enumerator#" ++ f)) (hpc : ¬ ("Enumerator#" ++ f) = procCallName)
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (st : St) (hst : st.heap = h) :
    ∃ vs s', table ms (k + 5) ("Enumerator#" ++ f) [.ref "Enumerator" a] c st = (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ s'.out = st.out ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs (chunkRunsK (ks.zip ys)) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, hvl, hva, hu, ho, hR⟩ := enumr_to_a_yieldsW htgt hms hpc hpack st
    (fun i vs s => s.out = st.out ∧ RunsAtF (h.length + 1) s.heap vs ((chunkRunsK (ks.zip ys)).take i)) hst
    (fun _ _ _ _ h => h) (fun _ _ _ t ⟨ho, hr⟩ => ⟨ho, hr.append t⟩) (fun _ _ _ o ⟨ho, hr⟩ => ⟨ho, hr.set_lt (by omega) o⟩)
    ⟨rfl, by simp [RunsAtF]⟩ (fun i hi vs s v ⟨ho, hr⟩ _ _ hv => ⟨ho, by rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]; exact hr.snoc hv⟩)
  refine ⟨vs, s', hrun, he, ho, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR



/-- 段階70: `enumr_chunk_select` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_selectK {ms : Methods} {k a w b p : Nat} {f : String} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef ms (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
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
        v'.truthy = g (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName ("Enumerator#" ++ f)) [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).filter g) ∧ HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_select_yieldsW htgt hms hpc hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRunsK (ks.zip ys)).take i).filter g)) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRunsK (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil]
        exact (hr.snoc hv).append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simpa using hr.append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR



/-- 段階70: `enumr_chunk_reject` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_rejectK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value} {g : Value × List Value → Bool}
    (hms : NoDef ms "Enumerator#reject&")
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
        v'.truthy = g (chunkRunsK (ks.zip ys))[i]) :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#reject") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ I s' ∧ arrGet s'.heap h.length = some vs ∧
      RunsAtF (h.length + 1) s'.heap vs ((chunkRunsK (ks.zip ys)).filter (fun r => !g r)) ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap := by
  have hpack := enumr_chunk_packK (k := k) hms0 hms1 hms2 hf hrecv hmeth hw ha hlen hfuel hkey hck
  obtain ⟨vs, s', hrun, he, -, hva, hu, hI, hR⟩ := enumr_reject_yieldsW hms hpack Y st
    (fun i vs s => I s ∧ RunsAtF (h.length + 1) s.heap vs (((chunkRunsK (ks.zip ys)).take i).filter (fun r => !g r))) hst
    (fun _ _ _ e ⟨hi, hr⟩ => ⟨hIe _ e hi, hr⟩) (fun _ _ _ t ⟨hi, hr⟩ => ⟨hIh _ t hi, hr.append t⟩)
    (fun _ _ _ o ⟨hi, hr⟩ => ⟨hIq _ o hi, hr.set_lt (by omega) o⟩)
    ⟨hI0, by simp [RunsAtF]⟩ (by
      intro i hi vs s v ⟨hIs, hr⟩ hus hlt hv
      obtain ⟨v', s', hy, he, ⟨t, ht⟩, hI', hg⟩ := hY i hi s v hIs hus hlt hv
      refine ⟨v', s', hy, he, ⟨t, ht⟩, hI', ?_⟩
      have hi2 : i < (chunkRunsK (ks.zip ys)).length := hi
      rw [ht, List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.filter_append]
      rw [hg]
      by_cases hgi : g (chunkRunsK (ks.zip ys))[i] = true
      · simp only [hgi, ite_true, List.filter_cons, List.filter_nil, Bool.not_true]
        simpa using hr.append t
      · simp only [hgi, List.filter_cons, List.filter_nil]
        simp at hgi
        simp only [hgi, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        exact (hr.snoc hv).append t)
  refine ⟨vs, s', hrun, he, hI, hva, ?_, hu⟩
  rwa [List.take_of_length_le (Nat.le_refl _)] at hR




/-- 段階70: `enumr_chunk_map` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。 -/
theorem enumr_chunk_mapK {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys ks : List Value}
    (hms : NoDef ms "Enumerator#map&")
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%chunk_y&") (hms2 : NoDef ms "Array#%chunk_p&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym "%chunk_y")
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v)
    (Y : Blk) (st : St) (J : Nat → List Value → St → Prop) (hst : st.heap = h)
    (hJe : ∀ i vs s (e : Env), J i vs s → J i vs { s with env := e })
    (hJh : ∀ i vs s (t : Heap), J i vs s → J i vs { s with heap := s.heap ++ t })
    (hJq : ∀ i vs s (o : HeapObj), J i vs s → J i vs { s with heap := s.heap.set h.length o })
    (hJ0 : J 0 [] st)
    (hY : ∀ i (_ : i < (chunkRunsK (ks.zip ys)).length) vs s v, J i vs s → HeapUpd (fun j => h.length ≤ j) h s.heap →
      h.length < s.heap.length → runR (chunkRunsK (ks.zip ys)) i s.heap v →
      ∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ (∃ t, s'.heap = s.heap ++ t) ∧ J (i + 1) (vs ++ [v']) s') :
    ∃ vs s', table ms (k + 5) (blockName "Enumerator#map") [.ref "Enumerator" a] { c with blk := some Y } st =
        (.ok (.ref "Array" h.length), s') ∧
      s'.env = st.env ∧ vs.length = (chunkRunsK (ks.zip ys)).length ∧ arrGet s'.heap h.length = some vs ∧
      HeapUpd (fun j => h.length ≤ j) h s'.heap ∧ J (chunkRunsK (ks.zip ys)).length vs s' := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have hpack := enumr_chunk_pack_yieldsWK (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf _) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hlen hfuel
    (fun i hi k' c' s hm hu => hkey i hi k' c' s hm (heapUpd_alloc_mono hu)) hck
  exact enumr_map_yieldsW hms hpack Y st J hst hJe hJh hJq hJ0 hY


end SpinelSem
