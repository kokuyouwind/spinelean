import SpinelSem.TmpWriteProtocol

/-!
# ブロックが形を保って書き換えてよい番地つきの約束

docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md。`ChunkStopsETX` の呼ぶ側の不変条件 `J` は、回しているあいだだけ書き換える番地
`T`（Hash の「動いている `each` の数」）のどんな書き換えでも崩れてはいけない。なので `J` は `T` の番地の中身（Hash の組）を言えず、
ブロックが受け手の Hash の既にあるキーの値を書き換える形を言えない。

そこで、2つのヒープの関係を約束に足す。

- `TR`: `J`・`Q` が崩れなくてよいのは、`T` の番地の書き換えのうち `TR` を満たすものだけ（Hash なら、組と既定値はそのままで数だけ変わる）
- `SR`: ブロックが成功して進むとき（`B`・`X` が成り立てば `break`・例外で抜けるときも）、受けたときのヒープとの間に `SR` が成り立つ
  （Hash なら、組の数と既定値と動いている `each` の数が変わらない）。呼び出しが終わったときも、呼び出しの前のヒープ `h` との間に成り立つ

`SR`・`TR` がどちらもいつも成り立つ関係なら `ChunkStopsETX` と同じ（`chunkStopsETXS_of_ETX`）。

- `ChunkStopsETXS`: その約束
- `chunkStopsETXS_of_ETX`: `SR`・`TR` が自明な形は `ChunkStopsETX` から従う
-/

namespace SpinelSem

/-- **形を保って書き換えてよい約束**: `ChunkStopsETX` に、`J`・`Q` が崩れなくてよい書き換えを絞る関係 `TR` と、ブロックと呼び出しが保つ
関係 `SR` を足した形。 -/
def ChunkStopsETXS (B X : Prop) (W T : Nat → Prop) (SR TR : Heap → Heap → Prop) (run : Blk → St → Outcome Value) (P : St → Prop)
    (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap → SR h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → TR s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H }) →
    J 0 st →
    (∀ i (_ : i < n) s v, J i s → HeapUpd (fun j => W j ∨ T j) h s.heap → R i s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap ∧ J (i + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧
        (B → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', y [v] s = (.error (.exc cl m rv), s') ∧ (X → HeapUpd W s.heap s'.heap ∧ SR s.heap s'.heap) ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) →
    ∃ r s', run y st = (r, s') ∧
      ((∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧ SR h s'.heap ∧ J n s') ∨
        (∃ e, r = .error e ∧ Q e s' ∧ (B → ∀ d w, e = .brkOut d w → HeapUpd W h s'.heap ∧ SR h s'.heap) ∧
          (X → ∀ cl m rv, e = .exc cl m rv → HeapUpd W h s'.heap ∧ SR h s'.heap)))

/-- `SR`・`TR` がいつも成り立つ `ChunkStopsETXS` は、`ChunkStopsETX` から従う。 -/
theorem chunkStopsETXS_of_ETX {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop} (hc : ChunkStopsETX B X W T run P h n R) :
    ChunkStopsETXS B X W T (fun _ _ => True) (fun _ _ => True) run P h n R :=
  fun y st J Q hP hst _ hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst hJe (fun i s H hJ hu => hJT i s H hJ hu trivial)
      (fun e s H hQ hu hl => hQT e s H hQ hu trivial hl) hJ0 (fun i hi s v hJ hu hR =>
        (hy i hi s v hJ hu hR).imp (fun ⟨v', s', a1, a2, a3, _, a5⟩ => ⟨v', s', a1, a2, a3, a5⟩)
          (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => (a3 hb).1, a4⟩)
            (fun ⟨cl, m, rv, s', a1, a2, a3⟩ => ⟨cl, m, rv, s', a1, fun hx => (a2 hx).1, a3⟩)))
    refine ⟨r, s', h1, hc.imp (fun ⟨v', a1, a2, a3, a4⟩ => ⟨v', a1, a2, a3, trivial, a4⟩)
      (fun ⟨e, a1, a2, a3, a4⟩ => ⟨e, a1, a2, fun hb d w he => ⟨a3 hb d w he, trivial⟩,
        fun hx cl m rv he => ⟨a4 hx cl m rv he, trivial⟩⟩)⟩

end SpinelSem
