import SpinelSem.ArrIterGrowLemmas
import SpinelSem.EndlessRangeLemmas

/-!
# 終わりのない Range の繰り返しが終わらないこと

docs/decisions/2026-12-11-endless-range-fuel.md。終わりのない Range の `each`（`(a..).each`）、`step`（`(a..).step(d)`）と、
始まりのない Range の `reverse_each`（`(..b).reverse_each`）は、ブロックが抜けない限り値を渡し続ける。ブロックが上限より前の
どの回でも成功すれば、呼び出しは繰り返しの上限で尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でも終わらない。

- `each_endless_outOfFuel`: `(a..).each { ... }`（`a + i` を渡す。Fixnum の検査はない）
- `infStepO_outOfFuel`: `infStepO`（`(a..).step(d)`・`(..b).reverse_each`・`a.step(nil, d)` の本体。`a + i * d` を渡し、
  値が Fixnum に収まることが前提）
- `infStepO_breaks`: `infStepO` のブロックが `N` 回目までに `break v` で抜ければ `v` を返す（`inf_step_breaks` の一般の形）
- `blockSendO_endless_step`・`blockSendO_beginless_reverse_each`: 呼び出しを `infStepO` に開く
-/

namespace SpinelSem

/-- **終わらない `(a..).each { ... }`**: 上限 `bound` より前のどの回 `i` でも、不変条件 `I i` のもとでブロックが `[a + i]` を
受けて成功し `I (i + 1)` に進めるなら、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem each_endless_outOfFuel {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {x : Bool} {bound : Nat}
    {st : St} (I : Nat → St → Prop)
    (hstep : ∀ i, i < bound → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.frange (.int a) .nil x) "each" [] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := blockLoop_outOfFuel (blk := blk) (next := frangeNext a .nil x) bound I
    (fun i hi s hI => ⟨_, frangeNext_endless a x i s, hstep i hi s hI⟩) bound 0 st (by omega) h0
  refine ⟨s', ?_⟩
  show stepMoreO mode blk bound (.frange (.int a) .nil x) "each" [] st = _
  simp only [stepMoreO, h]
  rfl

/-- **終わらない `infStepO`**: 幅 `d` が 0 でなく、始まり `a`・幅 `d` と上限より前の値 `a + i * d` が Fixnum に収まり、上限より前の
どの回 `i` でもブロックが `[a + i * d]` を受けて成功し `I (i + 1)` に進めるなら、上限で尽きる（`.outOfFuel`）。 -/
theorem infStepO_outOfFuel {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {a d : Int} {st : St}
    (I : Nat → St → Prop) (hd : d ≠ 0) (hfa : fixnumOk a = true) (hfd : fixnumOk d = true)
    (hfix : ∀ i, i < bound → fixnumOk (a + i * d) = true)
    (hstep : ∀ i, i < bound → ∀ s, I i s → ∃ v s', blk [.int (a + i * d)] s = (.ok v, s') ∧ I (i + 1) s')
    (h0 : I 0 st) :
    ∃ s', infStepO blk bound recv a d st = (.error .outOfFuel, s') := by
  simp only [infStepO, hd, hfa, hfd, Bool.and_self, ↓reduceIte]
  apply catchBrkO_loop_outOfFuel
  exact blockLoop_outOfFuel bound I (fun i hi s hI => by
    refine ⟨_, rfl, ?_⟩
    have hf : fixBlk blk [.int (a + i * d)] s = blk [.int (a + i * d)] s := by
      simp [fixBlk, fixBlk.fixVal, hfix i hi]
    rw [hf]
    exact hstep i hi s hI) bound 0 st (by omega) h0

/-- **`infStepO` を `break` で抜ける**: 幅 `d` が 0 でなく、`a`・`d` と `N` 回目までの値 `a + i * d` が Fixnum に収まるとき、
ブロックが `i < N` 回目は成功して `I` を保ち、どこかで `break v` で抜ければ、`v` を返す（上限は `N` より大きいこと）。 -/
theorem infStepO_breaks {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {a d : Int} {st : St}
    (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat) (hd : d ≠ 0)
    (hfa : fixnumOk a = true) (hfd : fixnumOk d = true) (hfix : ∀ i ≤ N, fixnumOk (a + i * d) = true)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.int (a + i * d)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.int (a + i * d)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', infStepO blk bound recv a d st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  have hstep' : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', fixBlk blk [.int (a + i * d)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', fixBlk blk [.int (a + i * d)] s' = (.error e, s'') ∧ Q' e s'') := by
    intro i s' hi hI
    have hf : fixBlk blk [.int (a + i * d)] s' = blk [.int (a + i * d)] s' := by
      simp [fixBlk, fixBlk.fixVal, hfix i hi]
    rw [hf]
    rcases hstep i s' hi hI with h | ⟨v, s'', h1, hQ⟩
    · exact .inl h
    · exact .inr ⟨_, s'', h1, v, rfl, hQ⟩
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops (f := fun i : Nat => .int (a + i * d))
    (nxt := stepInfNext a d) (fun i st => rfl) I Q' N hstep' bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  simp only [infStepO, hd, hfa, hfd, Bool.and_self, ↓reduceIte, hl, catchBrkO_brk]

/-- `(a..).step(d) { ... }` は `infStepO`（受け手は Range）。 -/
theorem blockSendO_endless_step (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a d : Int) (x : Bool)
    (st : St) :
    blockSendO mode blk bound (.frange (.int a) .nil x) "step" [.int d] st =
      infStepO blk bound (.frange (.int a) .nil x) a d st := rfl

/-- `(..b).reverse_each { ... }` は `infStepO` で `b`（端を含まなければ `b - 1`）から幅 `-1`（受け手は Range）。 -/
theorem blockSendO_beginless_reverse_each (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (b : Int)
    (x : Bool) (st : St) :
    blockSendO mode blk bound (.frange .nil (.int b) x) "reverse_each" [] st =
      infStepO blk bound (.frange .nil (.int b) x) (if x then b - 1 else b) (-1) st := rfl

end SpinelSem
