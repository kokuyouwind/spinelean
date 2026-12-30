import SpinelSem.EnumrCallLemmas
import SpinelSem.EndlessAseqLemmas
import SpinelSem.BlockCtlLemmas
import SpinelSem.YieldLemmas

/-!
# `Enumerator.new { |y| … }` を書き換えた形の補題

docs/decisions/2026-12-24-enumerator-new.md。`Enumerator.new { |y| … }` は、読む前の書き換え（`harness/source_rewrite_generators.rb`）で、
ブロックの本体を `each` に持つクラスのオブジェクトと、その `each` を覚えた Enumerator になる。

- `newObj_enumr_obj`: その Enumerator を作る
- `enumr_obj_pack_unfold`: Enumerator の `%each_pack` は、オブジェクトの `each` を、値をそのまま渡すブロックをつけて呼ぶ
- `enumr_obj_untilW`: 終わりのない `each` が値を渡す約束（`PackUntilW`）を、Enumerator の `%each_pack` が受け継ぐ。
  `first(n)` などの一般の仕様（`enumr_first_untilW` ほか）につなぐ
- `whileLoop_until`: 自分では終わらない `while` が、中の `yield` の `break` で止まる
-/

namespace SpinelSem

/-- オブジェクト（クラス `cls`）の `each` を覚えた Enumerator の `%each_pack` は、受けた値をそのまま `yield` するブロックをつけて、
その `each` を呼ぶ。 -/
theorem enumr_obj_pack_unfold {ms : Methods} {k a : Nat} {cls : String} {gs fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = .obj cls gs) (hmeth : Env.lookup fs enumrMeth = .sym "each") :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName (methodKey cls "each")) [.obj cls gs]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" a)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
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
  have hcs : caseSelect c.mode (Value.sym "each") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 0 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 0 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[0]'_ = _ from enumrCallE_each]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv,
    denoteArgs_nil, List.lookup]
  rw [sendBlock_obj _ _ _ (by decide)]
  rfl

/-- オブジェクト `v` の `each` を覚えた Enumerator は、ヒープの末尾にできる。 -/
theorem newObj_enumr_obj {ms : Methods} {k : Nat} {v : Value} {c : Ctx} {st : St} (hms : EnumrFree ms) :
    ∃ fs, newObj (table ms (k + 1)) "Enumerator" [v, .sym "each", .nil] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      Env.lookup fs enumrRecv = v ∧ Env.lookup fs enumrMeth = .sym "each" := by
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  simp [newObj, ctorName, methodKey, table_succ, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
  have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                    ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                      ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                        ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
  simp only [hpr2, withHomeO_false]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
    enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]

/-- **`each` が自分では終わらないなら、その Enumerator の `%each_pack` も同じ**: 値を順に渡し、`N` 番目までに `break` すれば止まる。 -/
theorem enumr_obj_untilW {W : Nat → Prop} {ms : Methods} {k a N : Nat} {cls : String} {gs fs : List (String × Value)}
    {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop} (hms : NoDef ms "Enumerator#%each_pack&") (haW : ¬ W a)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .obj cls gs) (hmeth : Env.lookup fs enumrMeth = .sym "each")
    (heach : PackUntilW W (fun y st => table ms (k + 3) (blockName (methodKey cls "each")) [.obj cls gs] { c with blk := some y } st) h N R) :
    PackUntilW W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st) h N R :=
  packUntilW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun _ v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) heach
    (fun _ _ hst => enumr_obj_pack_unfold hms (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **自分では終わらない `while`**: 条件はいつも真で、`i` 回目の本体は、不変条件を次へ進めるか、外への `break` で止まる。`N` 回目までに
止まり、上限 `f` が残りの回数より大きければ、`while` もその `break` で止まる。 -/
theorem whileLoop_until {body : RubyM Value} {c : Ctx} {N : Nat} (I : Nat → St → Prop) (Q : Nat → Value → St → Prop)
    (hstep : ∀ i s, i ≤ N → I i s → (i < N ∧ ∃ v s', body c s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ d w s', body c s = (.error (.brkOut d w), s') ∧ Q d w s')) :
    ∀ f i s, i ≤ N → N - i < f → I i s →
      ∃ d w s', whileLoop (do pure (.bool true)) body c f s = (.error (.brkOut d w), s') ∧ Q d w s'
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, i, s, hi, hf, hI => by
    have hc : (do pure (.bool true) : RubyM Value) c s = (.ok (.bool true), s) := rfl
    rw [whileLoop_succ, hc, bindO_ok]
    rcases hstep i s hi hI with ⟨hlt, v, s', hb, hI'⟩ | ⟨d, w, s', hb, hQ⟩
    · simp only [Value.truthy, ite_true, hb, handleO_ok]
      exact whileLoop_until I Q hstep f (i + 1) s' hlt (by omega) hI'
    · simp only [Value.truthy, ite_true, hb, handleO_error_other (brkOut_ne_next d w) (brkOut_ne_brk d w)]
      exact ⟨d, w, s', rfl, hQ⟩

end SpinelSem
