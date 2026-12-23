import SpinelSem.ArrIterGrowLemmas
import SpinelSem.EndlessStepLemmas
import SpinelSem.FloatLemmas

/-!
# 終わりが Float の無限大の Range の `each`

docs/decisions/2026-12-11-inf-range-fuel.md。始まりが Integer で終わりが Float の Range の `each` は、CRuby の `range_each_func` と
同じく `r_less(v, e)` が負（端を含めば 0 以下）のあいだ `v` を渡して `v.succ` に進む（`frangeNext`）。終わりが正の無限大
（`1.0 / 0`）なら、どの Integer も端より小さいので、終わりのない Range（`(a..)`）と同じく `a + i` を渡し続ける。

- `frangeNext_posInf`: 終わりが正の無限大なら、`i` 回目は端を含むかによらず `a + i`
- `each_posInf_stops`: ブロックが `N` 回目までに例外（`break` を含む）で抜けるなら、`each` はそこで終わる（`each_endless_stops` の写し）
- `each_posInf_outOfFuel`: ブロックが上限より前のどの回でも成功すれば、上限で尽きる（`each_endless_outOfFuel` の写し）。上限によらず
  こうなるので、意味論でも終わらない
-/

namespace SpinelSem

/-- 終わりが正の無限大の Range の繰り返しは `a + i` を渡し続ける。 -/
theorem frangeNext_posInf (a : Int) {f : Float.Model} (hf : f.unpack = .infinity .positive) (x : Bool) (i : Nat) (s : St) :
    frangeNext a (.float f) x i s = some (.int (a + i)) := by
  cases x <;> simp [frangeNext, RangeEnd.toValue, numOrd, cmpIntFloat, hf, ordLt, ordLe]

/-- **`(a..INF).each { ... }`**: ブロックが `N` 回目までに例外（`break` を含む）で抜けるなら、`each` はそこで終わる（`break v` なら
値 `v`。`brkResult`）。繰り返しの上限は `N` より大きいこと。 -/
theorem each_posInf_stops {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {f : Float.Model} {x : Bool}
    {bound : Nat} {st : St} (hf : f.unpack = .infinity .positive)
    (N : Nat) (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blk [.int (a + i)] s = (.error e, s') ∧ Q e s'))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ e s', blockSendO mode blk bound (.frange (.int a) (.float f) x) "each" [] st = (brkResult e, s') ∧ Q e s' := by
  obtain ⟨e, s', h, hQ⟩ := blockLoop_endless_stops (nxt := frangeNext a (.float f) x) (f := fun i => .int (a + i))
    (frangeNext_posInf a hf x) I Q N hstep bound 0 st (by omega) (by omega) h0
  refine ⟨e, s', ?_, hQ⟩
  show stepMoreO mode blk bound (.frange (.int a) (.float f) x) "each" [] st = _
  simp only [stepMoreO, h]
  cases e <;> rfl

/-- **終わらない `(a..INF).each { ... }`**: 上限 `bound` より前のどの回 `i` でも、不変条件 `I i` のもとでブロックが `[a + i]` を
受けて成功し `I (i + 1)` に進めるなら、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem each_posInf_outOfFuel {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {f : Float.Model} {x : Bool}
    {bound : Nat} {st : St} (hf : f.unpack = .infinity .positive) (I : Nat → St → Prop)
    (hstep : ∀ i, i < bound → ∀ s, I i s → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s')
    (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.frange (.int a) (.float f) x) "each" [] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := blockLoop_outOfFuel (blk := blk) (next := frangeNext a (.float f) x) bound I
    (fun i hi s hI => ⟨_, frangeNext_posInf a hf x i s, hstep i hi s hI⟩) bound 0 st (by omega) h0
  refine ⟨s', ?_⟩
  show stepMoreO mode blk bound (.frange (.int a) (.float f) x) "each" [] st = _
  simp only [stepMoreO, h]
  rfl

end SpinelSem
