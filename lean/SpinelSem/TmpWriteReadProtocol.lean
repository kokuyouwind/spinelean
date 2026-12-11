import SpinelSem.TmpWriteShapeProtocol

/-!
# 読む組を呼ぶ側の不変条件が決める約束

docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md。`ChunkStopsETXS` の渡す値の関係 `R` は、渡すときのヒープだけで言う。
Hash の `each_with_object` の Enumerator のように組を読んですぐ渡すならそれで足りるが、`each_cons(n)` の窓は前に読んだ組を持ち越すので、
ブロックが読んだあとの組を書き換えると、窓の中身は渡すときの Hash の組と食い違う。`each_slice(n)` の区切りも、Hash の組の配列を
読む時点と、区切りを渡す時点の間で、外の呼ぶ側の不変条件が何を言えるかで中身が決まる。

そこで、読む組の列を前もって決めて `R` をその列で言い、そのかわりに呼ぶ側の不変条件 `J` が、組を読むときのヒープについて
「その時点の組がその列のとおり」（`G`）を約束する形を足す（`hash_each_cons_mut`・`hash_each_slice_mutL` の `hread` と同じ考え）。

- `ChunkStopsETXSG`: `ChunkStopsETXS` に、`J i` が成り立つ状態のヒープで `G i` が成り立つという前提を足した形
- `chunkStopsETXSG_of_ETXS`: `ChunkStopsETXS` から従う（`G` は使わない）。`chunkStopsETX_of_ETXSG` は関係がどれも自明な形の逆向き
- `chunkStopsETXSG_fwd`・`chunkStopsETXSG_layer`: 受け渡しの段（`chunkStopsETX_fwd`・`chunkStopsETX_layer` の同じ形）
- `chunkStopsETXSG_mono_R_lt`・`chunkStopsETXSG_mono_G`: 渡す値の関係を弱める・`G` を強める
-/

namespace SpinelSem

/-- **読む組を呼ぶ側の不変条件が決める約束**: `ChunkStopsETXS` に、呼ぶ側の不変条件 `J i` が成り立つ状態のヒープでは `G i` が
成り立つ、という前提を足した形。 -/
def ChunkStopsETXSG (B X : Prop) (W T : Nat → Prop) (SR TR : Heap → Heap → Prop) (G : Nat → Heap → Prop)
    (run : Blk → St → Outcome Value) (P : St → Prop) (h : Heap) (n : Nat) (R : Nat → Heap → Value → Prop) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), P st → HeapUpd W h st.heap → SR h st.heap →
    (∀ i s (e : Env), J i s → J i { s with env := e }) →
    (∀ i s (H : Heap), J i s → HeapUpd T s.heap H → TR s.heap H → J i { s with heap := H }) →
    (∀ e s (H : Heap), Q e s → HeapUpd T s.heap H → TR s.heap H → H.length = s.heap.length → Q e { s with heap := H }) →
    (∀ i s, J i s → G i s.heap) →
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

/-- `ChunkStopsETXS` は、どの `G` についても `ChunkStopsETXSG`（`G` を使わない）。 -/
theorem chunkStopsETXSG_of_ETXS {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop}
    {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hc : ChunkStopsETXS B X W T SR TR run P h n R) : ChunkStopsETXSG B X W T SR TR G run P h n R :=
  fun y st J Q hP hst hsr hJe hJT hQT _ hJ0 hy => hc y st J Q hP hst hsr hJe hJT hQT hJ0 hy

/-- `ChunkStopsETX` は、`SR`・`TR` が自明で、どの `G` についても `ChunkStopsETXSG`。 -/
theorem chunkStopsETXSG_of_ETX {B X : Prop} {W T : Nat → Prop} {G : Nat → Heap → Prop}
    {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hc : ChunkStopsETX B X W T run P h n R) :
    ChunkStopsETXSG B X W T (fun _ _ => True) (fun _ _ => True) G run P h n R :=
  chunkStopsETXSG_of_ETXS (chunkStopsETXS_of_ETX hc)

/-- `SR`・`TR`・`G` がいつも成り立つ `ChunkStopsETXSG` から `ChunkStopsETX` が従う（`chunkStopsETXSG_of_ETX` の逆）。
`ChunkStopsETXSG` の補題から、`ChunkStopsETX` などの補題を系として出すのに使う。 -/
theorem chunkStopsETX_of_ETXSG {B X : Prop} {W T : Nat → Prop} {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop}
    (hc : ChunkStopsETXSG B X W T (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) run P h n R) :
    ChunkStopsETX B X W T run P h n R :=
  fun y st J Q hP hst hJe hJT hQT hJ0 hy => by
    obtain ⟨r, s', h1, hc⟩ := hc y st J Q hP hst trivial hJe (fun i s H hJ hu _ => hJT i s H hJ hu)
      (fun e s H hQ hu _ hl => hQT e s H hQ hu hl) (fun _ _ _ => trivial) hJ0 (fun i hi s v hJ hu hR =>
        (hy i hi s v hJ hu hR).imp (fun ⟨v', s', a1, a2, a3, a4⟩ => ⟨v', s', a1, a2, a3, trivial, a4⟩)
          (Or.imp (fun ⟨d, w, s', a1, a2, a3, a4⟩ => ⟨d, w, s', a1, a2, fun hb => ⟨a3 hb, trivial⟩, a4⟩)
            (fun ⟨cl, m, rv, s', a1, a2, a3⟩ => ⟨cl, m, rv, s', a1, fun hx => ⟨a2 hx, trivial⟩, a3⟩)))
    exact ⟨r, s', h1, hc.imp (fun ⟨v', a1, a2, a3, _, a5⟩ => ⟨v', a1, a2, a3, a5⟩)
      (fun ⟨e, a1, a2, a3, a4⟩ => ⟨e, a1, a2, fun hb d w he => (a3 hb d w he).1, fun hx cl m rv he => (a4 hx cl m rv he).1⟩)⟩

/-- **渡す値の関係を弱める**: `chunkStopsETX_mono_R` の `ChunkStopsETXSG` 版（回数より小さい添字でだけ関係を移せばよい形）。 -/
theorem chunkStopsETXSG_mono_R_lt {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop}
    {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat} {R R' : Nat → Heap → Value → Prop}
    (hR : ∀ i, i < n → ∀ H v, R' i H v → R i H v) (hc : ChunkStopsETXSG B X W T SR TR G run P h n R') :
    ChunkStopsETXSG B X W T SR TR G run P h n R :=
  fun y st J Q hP hst hsr hJe hJT hQT hG hJ0 hy =>
    hc y st J Q hP hst hsr hJe hJT hQT hG hJ0 (fun i hi s v hJ hu hr => hy i hi s v hJ hu (hR i hi _ _ hr))

/-- **`G` を強める**: 呼ぶ側に約束させる `G'` が `G` を含めば、`G` の約束から `G'` の約束が従う。 -/
theorem chunkStopsETXSG_mono_G {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G G' : Nat → Heap → Prop}
    {run : Blk → St → Outcome Value} {P : St → Prop} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    (hGG : ∀ i H, G' i H → G i H) (hc : ChunkStopsETXSG B X W T SR TR G run P h n R) :
    ChunkStopsETXSG B X W T SR TR G' run P h n R :=
  fun y st J Q hP hst hsr hJe hJT hQT hG hJ0 hy =>
    hc y st J Q hP hst hsr hJe hJT hQT (fun i s hJ => hGG _ _ (hG i s hJ)) hJ0 hy

/-- **受け渡しの段**: `chunkStopsETX_fwd` の `ChunkStopsETXSG` 版。受け渡しの呼び出しは積んだ変数を戻すだけでヒープを変えないので、
`SR`・`TR`・`G` もそのまま外に出る。 -/
theorem chunkStopsETXSG_fwd {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop}
    {inner : Blk → St → Outcome Value} {h : Heap} {n : Nat} {R : Nat → Heap → Value → Prop}
    {ls : List String} (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETXSG B X W T SR TR G inner (fun _ => True) h n R) (call : Callee) (c0 : Ctx) :
    ChunkStopsETXSG B X W T SR TR G
      (fun Y s => callBlockO (inner (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))) s)
      (fun s => List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
        ∀ z ∈ ls, List.lookup z s.env = none) h n R := by
  intro Y st J Q ⟨hm, hx, hls⟩ hst hsr hJe hJT hQT hG hJ0 hY
  let E0 := st.env
  let J' : Nat → St → Prop := fun i s => ∃ F, s.frames = E0 :: F ∧ J i { s with frames := F }
  let Q' : Error → St → Prop := fun e s => (∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
      ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }) ∨
    (∃ cl m rv, e = .exc cl m rv ∧ ∀ E : Env, Q e { s with env := E, frames := s.frames.tail })
  obtain ⟨r, s', hrun, hcase⟩ := hin
    (yieldBlkO [enumX] ls (denote call (.yield [.var enumX]) { c0 with blk := some Y }))
    { st with frames := E0 :: st.frames } J' Q' trivial hst hsr
    (fun i s e ⟨F, hF, hJ⟩ => ⟨F, hF, hJe _ _ e hJ⟩)
    (fun i s H ⟨F, hF, hJ⟩ hu ht => ⟨F, hF, hJT _ _ H hJ hu ht⟩)
    (fun e s H hQ hu ht hl => by
      rcases hQ with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
      · exact .inl ⟨d, w, rfl, hd, fun E => hQT _ _ H (hQ E) hu ht hl⟩
      · exact .inr ⟨cl, m, rv, rfl, fun E => hQT _ _ H (hQ E) hu ht hl⟩)
    (fun i s ⟨F, _, hJ⟩ => hG i { s with frames := F } hJ)
    ⟨st.frames, rfl, by simpa using hJ0⟩ (by
      intro i hi s v ⟨F, hF, hJs⟩ hext hR
      have hJ1 : J i { env := E0.set "%x" v, out := s.out, heap := s.heap, frames := F } := hJe _ _ _ hJs
      rcases hY i hi _ v hJ1 hext hR with ⟨v', s2, hY2, he2, ht2, hsr2, hJ2⟩ | ⟨d, w, s2, hY2, hd, hB, hQ⟩ |
          ⟨cl, m, rv, s2, hY2, hX, hQ⟩
      · left
        refine ⟨v', { s2 with env := s.env, frames := E0 :: s2.frames }, ?_, rfl, ht2, hsr2, s2.frames, rfl, ?_⟩
        · exact fwdBlk_ok hrs hm hx hls hF hY2 (by simpa using he2)
        · simpa using hJe _ _ s.env hJ2
      · right; left
        exact ⟨d, w, _, fwdBlk_brk hm hF hY2, by simp; omega, hB,
          fun E => .inl ⟨d, w, rfl, hd, fun E' => by simpa using hQ E'⟩⟩
      · right; right
        refine ⟨cl, m, rv, _, fwdBlk_exc hm hF hY2, hX, fun E => .inr ⟨cl, m, rv, rfl, fun E' => ?_⟩⟩
        simpa using hQ E')
  rcases hcase with ⟨v', rfl, he', hh', hsr', F, hF, hJn⟩ | ⟨e, rfl, hq, hBr, hXr⟩
  · exact ⟨_, _, callBlockO_ok hrun hF, .inl ⟨_, rfl, rfl, hh', hsr', by simpa using hJe _ _ E0 hJn⟩⟩
  rcases hq with ⟨d, w, rfl, hd, hQ⟩ | ⟨cl, m, rv, rfl, hQ⟩
  · refine ⟨_, popFrameSt st s', ?_, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD st.env),
      fun hb _ _ _ => hBr hb d w rfl, fun _ _ _ _ h => by cases h⟩⟩
    simp only [callBlockO]
    erw [hrun]
    simp [Nat.ne_of_lt hd]
  · refine ⟨.error (.exc cl m rv), excFix (popFrameSt st) (.exc cl m rv) s', ?_, .inr ⟨_, rfl, ?_, ?_, ?_⟩⟩
    · simp only [callBlockO]
      erw [hrun]
    · simpa [popFrameSt] using hQ (s'.frames.headD st.env)
    · intro _ _ _ h; cases h
    · intro hx' _ _ _ _; exact hXr hx' cl m rv rfl

/-- **メソッドをはさむ受け渡しの段**: `chunkStopsETX_layer` の `ChunkStopsETXSG` 版。 -/
theorem chunkStopsETXSG_layer {B X : Prop} {W T : Nat → Prop} {SR TR : Heap → Heap → Prop} {G : Nat → Heap → Prop}
    {run inner : Blk → St → Outcome Value} {P : St → Prop} {h : Heap}
    {n : Nat} {R : Nat → Heap → Value → Prop} {ls : List String} {E0 : Env} (call : Callee) (c0 : Ctx)
    (hrs : ∀ (E : Env) (v : Value), List.lookup "%x" E = none → (∀ z ∈ ls, List.lookup z E = none) →
      restoreVars E ls (E.set "%x" v) = E)
    (hin : ChunkStopsETXSG B X W T SR TR G inner (fun _ => True) h n R)
    (hrun : ∀ Y st, P st → HeapUpd W h st.heap →
      run Y st = blockCallEnd st.env (callBlockO (inner (fwdBlk call c0 ls Y)) { st with env := E0 }))
    (hE0 : List.lookup blockMarker E0 = some (.bool true) ∧ List.lookup "%x" E0 = none ∧ ∀ z ∈ ls, List.lookup z E0 = none) :
    ChunkStopsETXSG B X W T SR TR G run P h n R := by
  intro Y st J Q hP hst hsr hJe hJT hQT hG hJ0 hY
  obtain ⟨r, s', hr, hcase⟩ := chunkStopsETXSG_fwd hrs hin call c0 Y { st with env := E0 } J
    (fun e s => ((∃ d w, e = .brkOut d w) ∨ (∃ cl m rv, e = .exc cl m rv)) ∧ Q e s) hE0 hst hsr hJe hJT
    (fun e s H ⟨he, hQ⟩ hu ht hl => ⟨he, hQT e s H hQ hu ht hl⟩) hG (hJe _ _ _ hJ0)
    (fun i hi s v hJ hu hR => (hY i hi s v hJ hu hR).imp id (Or.imp
      (fun ⟨d, w, s', h1, h2, hB, h3⟩ => ⟨d, w, s', h1, h2, hB, fun E => ⟨.inl ⟨d, w, rfl⟩, h3 E⟩⟩)
      (fun ⟨cl, m, rv, s', h1, hX, h3⟩ => ⟨cl, m, rv, s', h1, hX, fun E => ⟨.inr ⟨cl, m, rv, rfl⟩, h3 E⟩⟩)))
  dsimp only at hr
  rw [hrun Y st hP hst, hr]
  rcases hcase with ⟨v', rfl, he', hh', hsr', hJn⟩ | ⟨e, rfl, ⟨⟨d, w, rfl⟩ | ⟨cl, m, rv, rfl⟩, hQ⟩, hBr, hXr⟩
  · exact ⟨_, _, rfl, .inl ⟨_, rfl, rfl, hh', hsr', hJe _ _ st.env hJn⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ, hBr, hXr⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ, hBr, hXr⟩⟩

end SpinelSem
