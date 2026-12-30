import SpinelSem.EvalEqns
import SpinelSem.KernelRfl
import SpinelSem.DenoteProof

/-!
# 覚えたメソッドを呼ぶ式（`enumrCallE`）の計算

`enumrCallE` はメソッドの名前で場合を分けるので、証明の中で開くと式が大きくなる。名前ごとの結果をここで1度だけ計算する
（docs/decisions/2026-12-29-blockless-enumerable.md）。名前の終わりが `_self` のものは `Enumerator#each`、ほかは `%each_pack` が呼ぶ式。
-/

namespace SpinelSem

theorem enumrCallE_each : enumrCallE true ("each", false, false) =
    .sendBlock (.ivar enumrRecv) "each" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_each_with_index_self : enumrCallE false ("each_with_index", false, true) =
    .sendBlock (.ivar enumrRecv) "each_with_index" [] [enumX, enumY] [enumX, enumY] (.yield [.var enumX, .var enumY]) := by
  kernel_rfl

theorem enumrCallE_each_self : enumrCallE false ("each", false, false) =
    .sendBlock (.ivar enumrRecv) "each" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_map : enumrCallE true ("map", false, false) =
    .ite (.isA (.ivar enumrRecv) "Enumerator")
      (.ite (.send (.ivar enumrRecv) "%two" [])
        (.sendBlock (.ivar enumrRecv) "map" [] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]]))
        (.sendBlock (.ivar enumrRecv) "map" [] [enumX] [enumX, enumY] (.yield [.var enumX])))
      (.sendBlock (.ivar enumrRecv) "map" [] [enumX] [enumX, enumY] (.yield [.var enumX])) := by
  kernel_rfl

theorem enumrCallE_times : enumrCallE true ("times", false, false) =
    .sendBlock (.ivar enumrRecv) "times" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_upto : enumrCallE true ("upto", true, false) =
    .sendBlock (.ivar enumrRecv) "upto" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_downto : enumrCallE true ("downto", true, false) =
    .sendBlock (.ivar enumrRecv) "downto" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_each_char : enumrCallE true ("each_char", false, false) =
    .sendBlock (.ivar enumrRecv) "each_char" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_with_index : enumrCallE true ("with_index", true, true) =
    .sendBlock (.ivar enumrRecv) "with_index" [.ivar enumrArg] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]]) := by
  kernel_rfl

theorem enumrCallE_with_index_self : enumrCallE false ("with_index", true, true) =
    .sendBlock (.ivar enumrRecv) "%with_index_each" [.ivar enumrArg] [enumX, enumY] [enumX, enumY] (.yield [.var enumX, .var enumY]) := by
  kernel_rfl

theorem enumrCallE_assoc : enumrCallE true ("%each_assoc", false, false) =
    .sendBlock (.ivar enumrRecv) "%each_assoc" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_chunk_y : enumrCallE true ("%chunk_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%chunk_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_chunk_y_self : enumrCallE false ("%chunk_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%chunk_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_chunk_while_y : enumrCallE true ("%chunk_while_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%chunk_while_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_chunk_while_y_self : enumrCallE false ("%chunk_while_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%chunk_while_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_slice_when_y : enumrCallE true ("%slice_when_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%slice_when_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_slice_when_y_self : enumrCallE false ("%slice_when_y", false, false) =
    .sendBlock (.ivar enumrRecv) "%slice_when_y" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_aseq : enumrCallE true (aseqName, false, false) =
    .sendBlock (.ivar enumrRecv) aseqName [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

theorem enumrCallE_reverse_each : enumrCallE true ("reverse_each", false, false) =
    .sendBlock (.ivar enumrRecv) "reverse_each" [] [enumX] [enumX, enumY] (.yield [.var enumX]) := by
  kernel_rfl

/-- 受け手が組み込みの値の Enumerator には、`enumrVis` の印が付かない。 -/
def builtinRecv : Value → Bool
  | .ref c _ | .obj c _ => builtinClassNames.contains c
  | _ => true

theorem denote_vis_off (T : Callee) (e1 e2 : Expr) {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hself : evalSelf st.env = .ok (.ref "Enumerator" a)) (hf : fieldsGet st.heap a = some fs)
    (hrecv : Env.lookup fs enumrRecv = v) (hv : builtinRecv v = true) :
    denote T (.ite (.send .nil "%conv" [.str "%vis", .self]) e1 e2) c st = denote T e2 c st := by
  have ho : enumrVisOn st.heap a = false := by
    unfold enumrVisOn
    simp only [hf, hrecv]
    cases v <;> simp_all [builtinRecv]
  have hd : dispatch T .nil "%conv" [.str "%vis", .ref "Enumerator" a] c st = (.ok (.bool (enumrVisOn st.heap a)), st) := rfl
  have ha : denoteArgs T [Expr.str "%vis", Expr.self] c st = (.ok [.str "%vis", .ref "Enumerator" a], st) := by
    simp [denoteArgs_cons, denoteArgs_nil, denote, rubym, selfVal, strLit, evalStr, hself, liftE]
  have hc : denote T (.send .nil "%conv" [.str "%vis", .self]) c st = (.ok (.bool false), st) := by
    rw [ho] at hd
    simp only [denote]
    show ((pure Value.nil : RubyM Value) >>= fun r => denoteArgs T _ >>= fun vs => dispatch T r "%conv" vs) c st = _
    rw [RubyM.bind_run_ok (show (pure Value.nil : RubyM Value) c st = (.ok .nil, st) from rfl), RubyM.bind_run_ok ha, hd]
  rw [show denote T (.ite (.send .nil "%conv" [.str "%vis", .self]) e1 e2) =
    (denote T (.send .nil "%conv" [.str "%vis", .self]) >>= fun v => if v.truthy then denote T e1 else denote T e2) from by
      simp only [denote]]
  rw [RubyM.bind_run_ok hc]
  rfl

/-- ブロックつきの呼び出しが、プログラムのメソッド `call` によらず組み込みの処理になる受け手は、組み込みの値。 -/
theorem builtinRecv_of_sendBlock {rv : Value} {f : String} {vs : List Value} {R : Block → Ctx → St → Outcome Value}
    (hf : (f = "initialize") = False)
    (hsb : ∀ (call : Callee) (blk : Block) (c' : Ctx) (s : St), sendBlock call rv f vs blk c' s = R blk c' s) :
    builtinRecv rv = true := by
  have key : ∀ (blk : Block) (c' : Ctx) (s : St) (g1 g2 : Callee), sendBlock g1 rv f vs blk c' s = sendBlock g2 rv f vs blk c' s :=
    fun blk c' s g1 g2 => (hsb g1 blk c' s).trans (hsb g2 blk c' s).symm
  have k := key ⟨[], [], pure .nil⟩ { mode := .cruby, fuel := 0, blk := none } { env := [], out := [], heap := [], frames := [] }
    (fun _ _ _ s => (.ok .nil, s)) (fun _ _ _ s => (.ok (.bool true), s))
  refine Decidable.byContradiction fun hb => ?_
  cases rv <;> simp [builtinRecv] at hb
  · rename_i cls gs
    simp [sendBlock, blockDispatchO, callBlockO, popFrameO, hf] at k
  · rename_i cls b
    have h : ∀ x ∈ builtinClassNames, cls ≠ x := fun x hx he => hb (he ▸ hx)
    have h1 := h "Array" (by decide)
    have h2 := h "Hash" (by decide)
    have h3 := h "String" (by decide)
    have h4 := h "Proc" (by decide)
    simp [sendBlock, blockDispatchO, callBlockO, popFrameO, hf, h1, h2, h3, h4] at k

theorem denote_enumrCallE_each_with_index (T : Callee) {c : Ctx} {E : Env} {o : List String} {h : Heap} {fr : List Env} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hself : evalSelf E = .ok (.ref "Enumerator" a)) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = v) (hv : builtinRecv v = true) :
    denote T (enumrCallE true ("each_with_index", false, true)) c { env := E, out := o, heap := h, frames := fr } =
      denote T (.sendBlock (.ivar enumrRecv) "each_with_index" [] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]])) c { env := E, out := o, heap := h, frames := fr } := by
  have hs : ∃ s, enumrCallE true ("each_with_index", false, true) = .ite (.send .nil "%conv" [.str "%vis", .self]) s
      (.sendBlock (.ivar enumrRecv) "each_with_index" [] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]])) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  rw [hs, denote_vis_off T s _ hself hf hrecv hv]

theorem denote_enumrCallE_each_slice (T : Callee) {c : Ctx} {E : Env} {o : List String} {h : Heap} {fr : List Env} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hself : evalSelf E = .ok (.ref "Enumerator" a)) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = v) (hv : builtinRecv v = true) :
    denote T (enumrCallE true ("each_slice", true, false)) c { env := E, out := o, heap := h, frames := fr } =
      denote T (.sendBlock (.ivar enumrRecv) "each_slice" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX])) c { env := E, out := o, heap := h, frames := fr } := by
  have hs : ∃ s, enumrCallE true ("each_slice", true, false) = .ite (.send .nil "%conv" [.str "%vis", .self]) s
      (.sendBlock (.ivar enumrRecv) "each_slice" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX])) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  rw [hs, denote_vis_off T s _ hself hf hrecv hv]

theorem denote_enumrCallE_each_cons (T : Callee) {c : Ctx} {E : Env} {o : List String} {h : Heap} {fr : List Env} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hself : evalSelf E = .ok (.ref "Enumerator" a)) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = v) (hv : builtinRecv v = true) :
    denote T (enumrCallE true ("each_cons", true, false)) c { env := E, out := o, heap := h, frames := fr } =
      denote T (.sendBlock (.ivar enumrRecv) "each_cons" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX])) c { env := E, out := o, heap := h, frames := fr } := by
  have hs : ∃ s, enumrCallE true ("each_cons", true, false) = .ite (.send .nil "%conv" [.str "%vis", .self]) s
      (.sendBlock (.ivar enumrRecv) "each_cons" [.ivar enumrArg] [enumX] [enumX, enumY] (.yield [.var enumX])) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  rw [hs, denote_vis_off T s _ hself hf hrecv hv]

theorem denote_enumrCallE_each_with_object (T : Callee) {c : Ctx} {E : Env} {o : List String} {h : Heap} {fr : List Env} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hself : evalSelf E = .ok (.ref "Enumerator" a)) (hf : fieldsGet h a = some fs)
    (hrecv : Env.lookup fs enumrRecv = v) (hv : builtinRecv v = true) :
    denote T (enumrCallE true ("each_with_object", true, true)) c { env := E, out := o, heap := h, frames := fr } =
      denote T (.sendBlock (.ivar enumrRecv) "each_with_object" [.ivar enumrArg] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]])) c { env := E, out := o, heap := h, frames := fr } := by
  have hs : ∃ s, enumrCallE true ("each_with_object", true, true) = .ite (.send .nil "%conv" [.str "%vis", .self]) s
      (.sendBlock (.ivar enumrRecv) "each_with_object" [.ivar enumrArg] [enumX, enumY] [enumX, enumY] (.yield [.arr [.var enumX, .var enumY]])) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hs
  rw [hs, denote_vis_off T s _ hself hf hrecv hv]

end SpinelSem
