import SpinelSem.GeneratorLemmas
import SpinelSem.ReverseEachLemmas
import SpinelSem.ReturnLemmas

/-!
# `to_enum(:m)`・`enum_for(:m)` を書き換えた形の補題

docs/decisions/2026-12-24-to-enum.md。`to_enum(:m, …)` は、読む前の書き換え（`harness/source_rewrite_enum_for.rb`）で、
`def each; @r.m(…) { |a| yield(a) }; end` だけを持つクラスのオブジェクトの Enumerator になる。値は、m → この `each` →
Enumerator の `%each_pack` → `to_a` などのブロック、と渡っていく。

- `table_block_call_eq`: ブロックを渡した呼び出しを、本体の計算に直す
- `packStopsW_yield`: 受けた値をそのまま `yield` するブロック `{ |x| yield(x) }`（名前は何でもよい）をつけて m を呼ぶだけのメソッドは、
  m が値を渡す約束（`PackStopsW`）を受け継ぐ
- `enumr_obj_stopsW`: オブジェクトの `each` を覚えた Enumerator の `%each_pack` も、その約束を受け継ぐ（`enumr_obj_untilW` の、終わる列の版）
-/

namespace SpinelSem

/-- 受けた値をそのまま外のブロック `Y` に `yield` するブロック `{ |x| yield(x) }`。`fwdBlk` の、Ruby の文面に書いた変数の版。 -/
abbrev yieldBlk (x : String) (call : Callee) (c : Ctx) (Y : Blk) : Blk :=
  yieldBlkO [x] [x] (denote call (.yield [.var x]) { c with blk := some Y })

/-- `yieldBlk` は、変数 `x` に値を入れた環境で外のブロックを呼ぶ。 -/
theorem yieldBlk_run {x : String} (hxm : x ≠ blockMarker) {call : Callee} {c0 : Ctx} {Y : Blk} {E0 : Env} {F : List Env} {s : St}
    {v : Value} (hm : List.lookup blockMarker E0 = some (.bool true)) (hF : s.frames = E0 :: F) :
    yieldBlk x call c0 Y [v] s =
      excO (fun s' => { s' with env := s.env, frames := restoreVars E0 [x] s'.env :: s'.frames })
        (handleO (retToO (.retOut F.length) (Y [v] { env := E0.set x v, out := s.out, heap := s.heap, frames := F }))
          (fun w s' => (.ok w, { s' with env := s.env, frames := restoreVars E0 [x] s'.env :: s'.frames }))
          (fun w s' => (.error (.brkOut F.length w), s'))) := by
  have hm1 : List.lookup blockMarker (E0.set x v) = some (.bool true) := by
    rw [lookup_set_ne _ _ (Ne.symm hxm)]; exact hm
  rw [yieldBlk, yieldBlkO_cons hF]
  simp [bindParams, yieldArgs_one, denote, rubym, denoteArgs_cons, denoteArgs_nil, var, Env.lookup_set_self, yieldM, yieldO, hm1]

/-- ブロックを渡してメソッド `g` を呼んだ結果を、本体の結果から、終わり方によらずに書いたもの（`table_block_call` と
`table_block_call_error` をまとめた形）。 -/
theorem table_block_call_eq {ms : Methods} {k : Nat} {g : String} {m : MethodDef} {vs : List Value} {c : Ctx} {st : St}
    (hn : ms.find? (blockName g) = none) (ht : blockTarget? ms (blockName g) = some g) (hf : ms.find? g = some m)
    (hl : m.params.length = vs.length) (hp : m.body.hasProcRet = false := by no_proc_ret) (hrest : m.rest = none := by no_rest) :
    table ms (k + 1) (blockName g) vs c st =
      blockCallEnd st.env (denote (table ms k) m.body c { st with env := (blockMarker, .bool true) :: m.params.zip vs }) := by
  rw [table_succ]
  simp only [invokeO, invokeBlockO, hn, ht, hf, hl, hp, hrest, ite_true, withHomeO_false]
  rfl

/-- **`{ |x| yield(x) }` をはさむ受け渡しの段**: 呼び出し `run` が、メソッドのローカル変数 `E0` で始めて、このブロックをつけて
`inner` を呼ぶだけのメソッドなら、`inner` の `PackStopsW` を受け継ぐ。 -/
theorem packStopsW_yield {W : Nat → Prop} {run inner : Blk → St → Outcome Value} {h : Heap} {n : Nat}
    {R : Nat → Heap → Value → Prop} {x : String} {E0 : Env} (hxm : x ≠ blockMarker) (call : Callee) (c0 : Ctx)
    (hin : PackStopsW W inner h n R)
    (hrun : ∀ Y st, HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (yieldBlk x call c0 Y)) { st with env := E0 }))
    (hm : List.lookup blockMarker E0 = some (.bool true)) (hx : List.lookup x E0 = none) :
    PackStopsW W run h n R := by
  intro Y st J Q hst hJe hJh hJ0 hY
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  obtain ⟨r, s', hr, hcase⟩ := hin (yieldBlk x call c0 Y) { st with env := E0, frames := E0 :: st.frames } J' Q' hst
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s t ⟨F, hF, hJ⟩ => ⟨F, hF, hJh _ _ t hJ⟩)
    ⟨st.frames, rfl, by simpa using hJe _ _ E0 hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set x v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, s2.frames, rfl, ?_⟩
        · rw [yieldBlk_run hxm hm hF, hY2]
          simp [he2, restore_set_of_none hx]
        · simpa using hJe _ _ s.env hJ2
      · right
        refine ⟨d, w, { s2 with env := s.env, frames := restoreVars E0 [x] s2.env :: s2.frames }, ?_, by simp; omega,
          fun E => ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩
        rw [yieldBlk_run hxm hm hF, hY2]
        simp)
  rw [hrun Y st hst]
  rcases hcase with ⟨v', rfl, he', hh', F, hF, hJn⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · rw [callBlockO_ok hr hF]
    exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', by simpa using hJe _ _ st.env hJn⟩⟩
  · have hcb : callBlockO (inner (yieldBlk x call c0 Y)) { st with env := E0 } =
        (.error (.brkOut d w), popFrameSt { st with env := E0 } s') := by
      simp only [callBlockO]
      erw [hr]
      simp [Nat.ne_of_lt hd]
    rw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E0)⟩⟩

/-- **オブジェクトの `each` を覚えた Enumerator の `%each_pack` は、その `each` が値を渡す約束を受け継ぐ**（`enumr_obj_untilW` の、
終わる列の版）。`to_a` などの一般の仕様（`enumr_to_a_yieldsW` ほか）につなぐ。 -/
theorem enumr_obj_stopsW {W : Nat → Prop} {ms : Methods} {k a n : Nat} {cls : String} {gs fs : List (String × Value)}
    {c : Ctx} {h : Heap} {R : Nat → Heap → Value → Prop} (hms : NoDef ms "Enumerator#%each_pack&") (haW : ¬ W a)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .obj cls gs) (hmeth : Env.lookup fs enumrMeth = .sym "each")
    (heach : PackStopsW W (fun y st => table ms (k + 3) (blockName (methodKey cls "each")) [.obj cls gs] { c with blk := some y } st) h n R) :
    PackStopsW W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st) h n R :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun _ v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) heach
    (fun _ _ hst => enumr_obj_pack_unfold hms (hst.fieldsGet haW hf) hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

end SpinelSem
