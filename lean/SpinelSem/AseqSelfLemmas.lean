import SpinelSem.EnumSelectMutLemmas
import SpinelSem.EndlessAseqLemmas

/-!
# 段階112: ArithmeticSequence の `next` と、`next` を呼ぶブロックを渡す `map`・`select`・`reject`・`filter_map`

docs/decisions/2026-12-06-aseq-self.md。

- `aseq_packSeqR`・`enumr_aseq_next`・`enumr_aseq_next_end`: 終わりのある ArithmeticSequence（`a.step(b, s)`・`(a..b).step(s)`）の
  `next` は `i` 番目の値 `a + i * s` を返し、最後まで回ったら StopIteration を起こす（段階85 の終わりのない列の `next` の、終わりのある版）
- `AseqRecv`・`aseq_enum_chunkStopsW`・`aseq_enum_packYieldsW`: ArithmeticSequence の `%each_pack` は、覚えた内部の配列を呼んだときに
  1回読むだけなので、ブロックが Enumerator 自身（`next` の位置）を書き換えても `stepVals` を順に渡す
- `enumr_pack_{map,select,reject,filter_map}_mut`（`EnumStopIterLemmas.lean`・`EnumSelectMutLemmas.lean`）に上の約束ごとを渡すと、
  `e.map { |x| x * e.next }` などの仕様が出る
-/

namespace SpinelSem

/-- 番地 `a` の Enumerator が、番地 `w` の内部の配列の `%aseq_y` を覚えている（ArithmeticSequence。位置・`peek` で覚えた値・終わった印は
問わない）。`next` は位置などを書き換えるが、覚えた配列とメソッドは書き換えない。 -/
def AseqRecv (h : Heap) (a w : Nat) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs enumrRecv = .ref "Array" w ∧ Env.lookup fs enumrMeth = .sym aseqName

theorem EnumSt.aseqRecv {h : Heap} {a w i : Nat} {g : Value} {pk : Option Value}
    (hE : EnumSt h a (.ref "Array" w) (.sym aseqName) g i pk) : AseqRecv h a w := by
  obtain ⟨fs, hf, hr, hm, -⟩ := hE
  exact ⟨fs, hf, hr, hm⟩

theorem aseqRecv_of_append {h : Heap} {a w : Nat} (hR : AseqRecv h a w) :
    ∀ s : St, s.heap = h ++ [.arr []] → AseqRecv s.heap a w := by
  intro s hs
  obtain ⟨fs, hf, h1, h2⟩ := hR
  exact ⟨fs, by rw [hs]; exact fieldsGet_append_list hf _, h1, h2⟩

/-! ## Enumerator 自身を書き換えるブロック -/

/-- **ArithmeticSequence の `%each_pack`（Enumerator 自身を書き換えてよく、例外で抜けてよい形）**（段階113）: 番地 `a` の
Enumerator が内部の配列 `[r, a', b, s, x]`（番地 `w`）の `%aseq_y` を覚えていれば（呼ぶときの状態の前提 `AseqRecv`）、
`%each_pack` は `stepVals a' b x s` を順にブロックに渡す。ブロックは途中で `break` か例外で抜けてよく、そのときは `%each_pack` も
同じ失敗で終わる（たとえばブロックの中の `e.next` が最後で起こす StopIteration）。覚えた配列とメソッドを読むのは呼んだときの
1回だけなので、ブロックは Enumerator の番地 `a` を書き換えてよい（`W a` でもよい）。内部の配列 `w` は書き換えない。 -/
theorem aseq_enum_chunkStopsE {W : Nat → Prop} {ms : Methods} {k a w : Nat} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkStopsE W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => AseqRecv st.heap a w) h (stepVals a' b x s).length (seqR (stepVals a' b x s)) :=
  chunkStopsE_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (arr_aseq_y_stopsE hms1 hwW hw hr hs hfuel)
    (fun _ _ ⟨_, hf, hrecv, hmeth⟩ _ => enumr_aseq_pack_unfold hms0 hf hrecv hmeth) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- **ArithmeticSequence の `%each_pack`（Enumerator 自身を書き換えてよい形）**: 番地 `a` の Enumerator が内部の配列
`[r, a', b, s, x]`（番地 `w`）の `%aseq_y` を覚えていれば（呼ぶときの状態の前提 `AseqRecv`）、`%each_pack` は `stepVals a' b x s` を
順にブロックに渡す（途中で `break` で抜けてよい）。覚えた配列とメソッドを読むのは呼んだときの1回だけなので、ブロックは
Enumerator の番地 `a` を書き換えてよい（`W a` でもよい）。内部の配列 `w` は書き換えない。`enumr_aseq_packW`（`¬ W a` の形）の一般化。
段階113 から `aseq_enum_chunkStopsE` の系。 -/
theorem aseq_enum_chunkStopsW {W : Nat → Prop} {ms : Methods} {k a w : Nat} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {h : Heap}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Array#%aseq_y&") (hwW : ¬ W w)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkStopsW W (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } st) (fun st => AseqRecv st.heap a w) h (stepVals a' b x s).length (seqR (stepVals a' b x s)) :=
  chunkStopsW_of_chunkStopsE (aseq_enum_chunkStopsE hms0 hms1 hwW hw hr hs hfuel)

/-- ArithmeticSequence の Enumerator（番地 `a`、内部の配列は番地 `w`）の `%each_pack` は、ブロックが番地 `W0` と、呼び出し側が作った
結果の配列（番地 `h.length`）を書き換えても、`stepVals a' b x s` を順に渡して正常に終わる（ブロックが止まらなければ。
`arr_enum_packYieldsW` の ArithmeticSequence 版。`enumr_pack_*_mut` に渡す）。 -/
theorem aseq_enum_packYieldsW {ms : Methods} {k a w : Nat} {r : Value} {a' b s : Int} {x : Bool} {c : Ctx} {h : Heap}
    {W0 : Nat → Prop} (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&") (hwW : ¬ W0 w)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    ChunkYieldsW (fun j => W0 j ∨ j = h.length)
      (fun y st => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } st)
      (fun st => AseqRecv st.heap a w) (h ++ [.arr []]) (stepVals a' b x s).length (seqR (stepVals a' b x s)) := by
  have hwl : w < h.length := arrGet_lt hw
  exact chunkYieldsW_of_chunkStopsW (aseq_enum_chunkStopsW (hms _ (by decide)) hms1
    (fun h' => h'.elim hwW (by omega)) (arrGet_append_list hw _) hr hs hfuel)

/-! ## 終わりのある ArithmeticSequence の `next` -/

/-- ヒープを書き換えない（末尾に足すだけの）`%each_pack` の `PackStopsW` から、`next`・`peek` の前提 `PackSeqR` が出る
（`packSeqU_of_untilW` の終わりのある版）。 -/
theorem packSeqR_of_stopsW {ms : Methods} {c : Ctx} {h : Heap} {a d n : Nat} {R : Nat → Heap → Value → Prop}
    (hp : ∀ k, PackStopsW (fun _ => False) (fun y s => table ms (k + d + 2) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) h n R) : PackSeqR ms c h a d n R := by
  intro k y st J Q hst hJe hJh hJ0 hy
  obtain ⟨r, s', h1, hc⟩ := hp k y st J Q (by rw [hst]; exact HeapUpd.refl _ _) hJe hJh hJ0
    (fun i hi s v hJ hu hR => by
      rcases hy i hi s v hJ (heapUpd_false_iff.1 hu) hR with ⟨v', s', h1, h2, ⟨t, h3⟩, h4⟩ | hb
      · exact .inl ⟨v', s', h1, h2, by rw [h3]; exact HeapUpd.append _ _ _, h4⟩
      · exact .inr hb)
  exact ⟨r, s', h1, hc.imp (fun ⟨v', h1, h2, h3, h4⟩ => ⟨v', h1, h2, heapUpd_false_iff.1 h3, h4⟩) id⟩

/-- 終わりのある ArithmeticSequence の Enumerator の `%each_pack` は、`next`・`peek` の前提 `PackSeqR`（深さ 2、値 `stepVals`）を満たす。 -/
theorem aseq_packSeqR {ms : Methods} {a w : Nat} {fs : List (String × Value)} {r : Value} {a' b s : Int} {x : Bool}
    {c : Ctx} {h : Heap} (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym aseqName)
    (hw : arrGet h w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hfuel : (stepVals a' b x s).length < c.fuel) :
    PackSeqR ms c h a 2 (stepVals a' b x s).length (seqR (stepVals a' b x s)) :=
  packSeqR_of_stopsW (fun k => enumr_aseq_packW (k := k) (hms "Enumerator#%each_pack&" (by decide)) hms1
    (fun h => h) (fun h => h) hf hrecv hmeth hw hr hs hfuel)

/-- **終わりのある ArithmeticSequence の `next`**: 番地 `a` の Enumerator が内部の配列 `[r, a', b, s, x]`（番地 `w`）の `%aseq_y` を覚え、
次に返す位置が `i`（`peek` で覚えた値がない）で、`i` が列の長さより小さければ、`next` は `a' + i * s` を返し、位置を `i + 1` に進める
（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem enumr_aseq_next {ms : Methods} {k a w i : Nat} {r : Value} {a' b s : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hE : EnumSt st.heap a (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hil : i < (stepVals a' b x s).length) (hfuel : (stepVals a' b x s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a' b x s).length < 9223372036854775807) :
    ∃ t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" a] c st = (.ok (.int (a' + i * s)), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap a (.ref "Array" w) (.sym aseqName) .nil (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := id hE
  obtain ⟨v, t, st', h1, ⟨hi', hv⟩, rest⟩ := enum_next_r (k := k) hms hE
    (aseq_packSeqR hms hms1 hf hrecv hmeth hw hr hs hfuel)
    (nextOkNilD_mono (nextOkNilD_of (aseq_nextOkNil hms hf hrecv hmeth)) 2) hil hm
  rw [stepVals_getElem] at hv
  subst hv
  exact ⟨t, st', by simpa using h1, rest⟩

/-- **最後まで回った ArithmeticSequence の `next`**: 位置 `i` が列の長さ以上なら、`next` は StopIteration を起こし、終わった印を立てる。 -/
theorem enumr_aseq_next_end {ms : Methods} {k a w i : Nat} {r : Value} {a' b s : Int} {x : Bool} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Array#%aseq_y&")
    (hE : EnumSt st.heap a (.ref "Array" w) (.sym aseqName) .nil i none)
    (hw : arrGet st.heap w = some [r, .int a', .int b, .int s, .bool x])
    (hr : (r = .int a' ∧ x = false) ∨ r = .range a' b x) (hs : s ≠ 0)
    (hil : (stepVals a' b x s).length ≤ i) (hfuel : (stepVals a' b x s).length < c.fuel)
    (hm : c.mode = .cruby ∨ (stepVals a' b x s).length < 9223372036854775807) :
    ∃ t res st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" a] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap a (.ref "Array" w) (.sym aseqName) .nil ∧ enumResultOf st'.heap a = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ q, q ≠ a → st'.heap[q]? = (st.heap ++ t)[q]? := by
  obtain ⟨fs, hf, hrecv, hmeth, -⟩ := id hE
  exact enum_next_end_r (k := k) hms hE (aseq_packSeqR hms hms1 hf hrecv hmeth hw hr hs hfuel)
    (nextOkNilD_mono (nextOkNilD_of (aseq_nextOkNil hms hf hrecv hmeth)) 2) hil hm

end SpinelSem
