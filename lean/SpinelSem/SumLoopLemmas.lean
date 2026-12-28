import SpinelSem.EvalEqns

/-! # ブロックつきの sum の繰り返し（docs/decisions/2026-12-24-binary-keys-symbols.md）

ブロックつきの `sum` は、途中で抜けたときに、それまでの値を足せたかを確かめる繰り返し `sumLoop` で回る。
どの回も最後まで済めば `blockLoop`・`hashIterO` と同じ結果になるので、`blockLoop`・`hashIterO` についての補題をそのまま使える。 -/

namespace SpinelSem

/-- `blockLoop` が最後まで回れば、`sumLoop` も同じ結果になる。 -/
theorem sumLoop_of_blockLoop {chk : List Value → Bool} {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} :
    ∀ (n : Nat) (acc : List Value) (i : Nat) (st : St) (rs : List Value) (s : St),
      blockLoop blk next i n st = (.ok rs, s) → sumLoop chk blk next acc i n st = (.ok rs, s)
  | 0, _, _, _, _, _, h => by simp [blockLoop] at h
  | n + 1, acc, i, st, rs, s, h => by
    simp only [blockLoop, sumLoop] at h ⊢
    cases hx : next i st with
    | none => simpa [hx] using h
    | some x =>
      simp only [hx] at h ⊢
      rcases hb : blk [x] st with ⟨_ | v, st1⟩
      · simp [hb, bindO] at h
      · simp only [hb, bindO] at h ⊢
        rcases hl : blockLoop blk next (i + 1) n st1 with ⟨_ | vs, st2⟩
        · simp [hl] at h
        · rw [sumLoop_of_blockLoop n (v :: acc) (i + 1) st1 vs st2 hl]
          simpa [hl] using h

/-- `blockLoop` が上限で尽きれば、`sumLoop` も尽きる。 -/
theorem sumLoop_outOfFuel {chk : List Value → Bool} {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} :
    ∀ (n : Nat) (acc : List Value) (i : Nat) (st : St) (s : St),
      blockLoop blk next i n st = (.error .outOfFuel, s) → sumLoop chk blk next acc i n st = (.error .outOfFuel, s)
  | 0, _, _, _, _, h => by simpa [blockLoop, sumLoop] using h
  | n + 1, acc, i, st, s, h => by
    simp only [blockLoop, sumLoop] at h ⊢
    cases hx : next i st with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h ⊢
      rcases hb : blk [x] st with ⟨e | v, st1⟩
      · simp only [hb, bindO, Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp only [hb, bindO] at h ⊢
        rcases hl : blockLoop blk next (i + 1) n st1 with ⟨e | vs, st2⟩
        · simp only [hl, Prod.mk.injEq, Except.error.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [sumLoop_outOfFuel n (v :: acc) (i + 1) st1 st2 hl]
        · simp [hl] at h

/-- 配列・Range の `sum`: ブロックが最後まで回れば、値を `k` で足したもの。 -/
theorem sumIterO_of_blockLoop {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {bound : Nat}
    {k : List Value → St → Outcome Value} {st s : St} {rs : List Value} (h : blockLoop blk next 0 bound st = (.ok rs, s)) :
    sumIterO blk next bound k st = k rs s := by
  simp [sumIterO, sumLoop_of_blockLoop bound [] 0 st rs s h, catchBrkO]

/-- 足せない値で止まらなければ、`sumStopO` は `sumIterO` と同じ。 -/
theorem sumStopO_of_iter {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {bound : Nat}
    {k : List Value → St → Outcome Value} {st s : St} {r : Except Error Value} (h : sumIterO blk next bound k st = (r, s))
    (hr : ∀ m, r ≠ .error (.outOfModel m) := by intros; nofun) : sumStopO blk next bound k st = (r, s) := by
  unfold sumStopO
  rw [h]
  split
  · rename_i heq
    exact absurd (congrArg Prod.fst heq) (hr _)
  · rfl

/-- `break` で抜ける `sum` の繰り返し: 前の要素 `ys` の値を足せるなら、`x` で `break w` したとき `w` で終わる。 -/
theorem sumLoop_brk {chk : List Value → Bool} {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value}
    {g : Value → Value} {st : St} {x w : Value} (hx : blk [x] st = (.error (.brk w), st)) :
    ∀ (ys : List Value) (acc : List Value) (i n : Nat), ys.length < n →
      (∀ j (h : j < ys.length), next (i + j) st = some ys[j]) → next (i + ys.length) st = some x →
      (∀ y ∈ ys, blk [y] st = (.ok (g y), st)) → chk (acc.reverse ++ ys.map g) = true →
      sumLoop chk blk next acc i n st = (.error (.brk w), st)
  | [], acc, i, n + 1, _, _, hn, _, hc => by
    simp only [List.length_nil, Nat.add_zero] at hn
    simp only [List.map_nil, List.append_nil] at hc
    simp [sumLoop, hn, hx, hc]
  | y :: ys, acc, i, n + 1, hl, hy, hn, hb, hc => by
    have h0 : next i st = some y := hy 0 (by simp)
    have ih := sumLoop_brk hx ys (g y :: acc) (i + 1) n (by simp at hl; omega)
      (fun j h => by have := hy (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hn) (fun z hz => hb z (by simp [hz])) (by simpa using hc)
    simp [sumLoop, h0, hb y (by simp), ih, bindO]

/-- 最後まで回った繰り返しの値を足せたなら、`sumStopO` は続き `k` の結果になる。 -/
theorem sumStopO_of_blockLoop {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} {bound : Nat}
    {k : List Value → St → Outcome Value} {st s : St} {rs : List Value} (h : blockLoop blk next 0 bound st = (.ok rs, s))
    (hr : ∀ m, (k rs s).1 ≠ .error (.outOfModel m)) : sumStopO blk next bound k st = k rs s :=
  sumStopO_of_iter (sumIterO_of_blockLoop h) hr

/-- Hash の `sum`: 繰り返しが最後まで回り（続きの値がそのまま結果になることで確かめる。`break` なら続きによらない）、集めた値を
足せるなら、`hashIterO` と同じ結果になる。 -/
theorem hashSumIterO_eq {W : List Value → St → Outcome Value} {bound a : Nat} {k : List Value → St → Outcome Value} {st : St}
    (h1 : (hashIterO W bound a (fun _ s => (.ok .nil, s)) st).1 = .ok .nil)
    (h2 : (hashIterO W bound a (fun _ s => (.ok (.int 0), s)) st).1 = .ok (.int 0))
    (hr : ∀ m, (hashIterO W bound a k st).1 ≠ .error (.outOfModel m)) :
    hashSumIterO W bound a k st = hashIterO W bound a k st := by
  unfold hashSumIterO hashIterO at *
  split at h1
  · rfl
  · rename_i es _ _ hg
    simp only [hg] at h2 hr ⊢
    rcases hl : blockLoop (hashSkipW es a W) (timesNext es.length) 0 bound (hashIterSet (· + 1) a st) with ⟨e | rs, s⟩
    · simp only [hl] at h1 h2
      cases e <;> simp_all [catchBrkO]
    · simp only [hl, catchBrkO_ok] at hr
      rw [sumStopO_of_blockLoop hl hr, catchBrkO_ok]

end SpinelSem
