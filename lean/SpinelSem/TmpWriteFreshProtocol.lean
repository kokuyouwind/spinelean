import SpinelSem.TmpWriteProtocol

/-!
# 渡す値が、その回の始まりより後ろに作られることを言う約束

docs/decisions/2026-12-12-enumr-slice-fresh.md。`ChunkStopsETX` の値の関係 `R i H v` は、値を渡すときのヒープ `H` だけで言う。
値を受けてすぐ使うブロックならそれで足りるが、Enumerator の `each_slice(n)` のように、受けた値を区切りの配列にためておき、
あとでまとめて渡すブロックでは、ためた値が指す配列が、そのあとの書き換え（組み立てかけの区切りの配列への `<<`）で崩れないことを
言う必要がある。組み立てかけの区切りの配列はその回より前に作ったものなので、値が指す配列が「その回の始まりより後ろ」にあれば
重ならない。

- `ChunkStopsETXM`: `ChunkStopsETX` の値の関係に、その回の始まりのヒープの長さ `M` を足した形。ブロックに値を渡すときの状態は、
  呼ぶ側の不変条件 `J i` が成り立つ状態 `s0`（前の回のブロックが返った状態、または呼び出しの状態）から、`T` の番地の書き換えと
  末尾への追加だけで来たもの（`{ s0 with env := e, heap := H }`）で、値の関係は `R i s0.heap.length H v`
- `chunkStopsETX_of_ETXM`: `M` を存在で忘れると `ChunkStopsETX`
-/

namespace SpinelSem

/-- **値がその回の始まりより後ろに作られる `ChunkStopsETX`**: ブロックに `i` 回目の値を渡すときの状態は、`J i` が成り立つ状態 `s0` の
ローカル変数を `e` に、ヒープを `s0.heap` から `T` の番地だけを書き換えて伸ばした `H` に替えたもので、値は `R i s0.heap.length H v` を
満たす（`R` の2つ目の引数で、値が指す配列が `s0` のヒープより後ろにあることを言える）。ほかは `ChunkStopsETX` と同じ。 -/
def ChunkStopsETXM (B X : Prop) (W T : Nat → Prop) (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat)
    (R : Nat → Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → H.length = s.heap.length → Q e { s with heap := H }) → J 0 st →
    (∀ i (_ : i < n) s0 (e : Env) (H : Heap) v, J i s0 → HeapUpd T s0.heap H → HeapUpd (fun j => W j ∨ T j) h H →
      R i s0.heap.length H v →
      (∃ v' s', y [v] { s0 with env := e, heap := H } = (.ok v', s') ∧ s'.env = e ∧ HeapUpd W H s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] { s0 with env := e, heap := H } = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧
        (B → HeapUpd W H s'.heap) ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] { s0 with env := e, heap := H } = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W H s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ J n s') ∨
        (∃ e, r = .error e ∧ Q e s' ∧ (B → ∀ d w, e = .brkOut d w → HeapUpd W h s'.heap) ∧
          (X → ∀ cl m rv, e = .exc cl m rv → HeapUpd W h s'.heap)))

/-- `ChunkStopsETXM` から、その回の始まりのヒープの長さを存在で忘れた `ChunkStopsETX`。 -/
theorem chunkStopsETX_of_ETXM {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Nat → Heap → Value → Prop} (hc : ChunkStopsETXM B X W T run P h n R) :
    ChunkStopsETX B X W T run P h n (fun i H v => ∃ M, R i M H v) :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy =>
    hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s0 e H v hJ hT hu hR =>
      hy i hi { s0 with env := e, heap := H } v (hJe _ _ e (hJT _ _ H hJ hT)) hu ⟨_, hR⟩)

/-- **渡す値の関係を弱める**（`chunkStopsETX_mono_R` の `ChunkStopsETXM` 版）。 -/
theorem chunkStopsETXM_mono_R {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R R' : Nat → Nat → Heap → Value → Prop} (hR : ∀ i M H v, R' i M H v → R i M H v)
    (hc : ChunkStopsETXM B X W T run P h n R') : ChunkStopsETXM B X W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy =>
    hc y st J Q hP hst hJe hJT hQT hJ0 (fun i hi s0 e H v hJ hT hu hr => hy i hi s0 e H v hJ hT hu (hR _ _ _ _ hr))

end SpinelSem
