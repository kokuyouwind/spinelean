import SpinelSem.FloatEndlessStepLemmas
import SpinelSem.FloatStepLimitLemmas
import SpinelSem.FloatRangeMoreLemmas

/-!
# 終わりが Float の無限大の Range の `step`

docs/decisions/2026-12-11-inf-range-step.md。始まりが数で終わりが Float の Range の `step(s)` は、CRuby の `range_step` と同じく
`ruby_float_step`（`fstepO`）で回す。終わりが幅の向きの無限大（`(a..INF).step(d)`・`(a..-INF).step(-d)`）なら、回数は無限大で、
終わりのない `a.step(nil, d)` と同じく `i * d + a`（`fstepInfVal`）を渡し続ける。端を含まない `(a...INF)` も同じ。

- `floatStepSize_stepInfEnd_excl`: 端を含まない形でも、終わりが幅の向きの無限大なら回数は無限大
- `floatStepSize_stepInfEnd_any`: 上の2つをまとめた形（端を含むかによらない）
- `each_negInf_empty`: **`(a..-INF).each { ... }` は何も渡さずに Range を返す**
- `frangeCover_neginf`: `(-INF..b).cover?(n)` は `n <= b`
- `PosStep`・`NegStep`: 幅が正（負）の有限の値。`range_step_inf_breaks` の前提（0 でも無限大でもなく向きが決まっていて、終わりが幅の向きの無限大）を導く
- `gt_float_int`・`lt_float_int`: Float と Integer の `>`・`<` を `cmpIntFloat` で書く
- `range_step_inf_breaks`: **`(a..INF).step(s) { ... }`（`break` で止める）**。始まり `a` は Integer か Float で、倍精度にした値が有限、
  止まるまでの回数が `2^1024 - 2^970` より小さいこと
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)
open Float.Model Float.Model.UnpackedFloat

/-- 端を含まない `ruby_float_step_size` も、終わりが幅の向きの無限大なら無限大（`floatStepSize_infEnd` の `excl` が真の形）。 -/
theorem floatStepSize_stepInfEnd_excl {a u : Float.Model} (ha : a.isFinite = true) (hinf : u.isInf = false)
    (hz : isZero u = false) (hdir : StepDir u) : floatStepSize a (stepInfEnd u) u true = Float.Model.inf := by
  have hhalf : Float.Model.lt floatHalf (infOf .positive) = true := by decide +kernel
  have hhf : floatHalf.isFinite = true := by decide +kernel
  have hone : floatOne.isFinite = true := by decide +kernel
  have hef : dblEpsilon.isFinite = true := by decide +kernel
  have hep : Float.Model.lt posZero dblEpsilon = true := by decide +kernel
  have hle : Float.Model.le (infOf .positive) posZero = false := rfl
  have hlt1 : Float.Model.lt (infOf .positive) floatOne = false := by decide +kernel
  obtain ⟨su, mu, eu, hmu, hu⟩ : ∃ su mu eu hmu, u.unpack = .finite su mu eu hmu := by
    simp only [StepDir, isZero, Float.Model.isInf, Float.Model.le, Float.Model.lt] at hz hinf hdir
    rw [show posZero.unpack = .zero .positive from rfl] at hdir
    cases hU : u.unpack with
    | finite su mu eu hmu => exact ⟨_, _, _, _, rfl⟩
    | _ => rw [hU] at hz hinf hdir; simp_all [UnpackedFloat.le, UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isInf]
  have hau := abs_posFin hu
  have key : ∀ sf : UnpackedFloat.Sign, sf / su = .positive →
      floatStepSize a (infOf sf) u true = Float.Model.inf := by
    intro sf hsf
    have hn : (infOf sf - a) / u = infOf .positive := by rw [infOf_sub ha, infOf_div hu, hsf]
    have herr : (Float.Model.abs a + Float.Model.abs (infOf sf) + Float.Model.abs (infOf sf - a)) /
        Float.Model.abs u * dblEpsilon = infOf .positive := by
      rw [infOf_sub ha, infOf_abs, abs_add_infPos ha, infOf_add_self, infOf_div_posFin hau, infOf_mul_pos hef hep]
    simp only [floatStepSize, hz, hinf, Bool.false_eq_true, ↓reduceIte, hn, herr]
    simp only [hhalf, ↓reduceIte, hle, hlt1, Bool.false_eq_true, infOf_sub hhf, infOf_floor, infOf_add hone, ite_self]
    rfl
  have hlu : Float.Model.lt u posZero = (match su with | .positive => false | .negative => true) := by
    simp only [Float.Model.lt, hu]
    rw [show posZero.unpack = .zero .positive from rfl]
    cases su <;> rfl
  unfold stepInfEnd
  rcases hdir with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> rw [hlu] at h2 <;> cases su <;> try cases h2
  · exact key .positive rfl
  · exact key .negative rfl

/-- 終わりが幅の向きの無限大なら、端を含むかによらず `ruby_float_step_size` は無限大。 -/
theorem floatStepSize_stepInfEnd_any {a u : Float.Model} (ha : a.isFinite = true) (hinf : u.isInf = false)
    (hz : isZero u = false) (hdir : StepDir u) (x : Bool) : floatStepSize a (stepInfEnd u) u x = Float.Model.inf := by
  cases x
  · exact floatStepSize_stepInfEnd ha hinf hz hdir
  · exact floatStepSize_stepInfEnd_excl ha hinf hz hdir

/-- **`(a..INF).step(s) { ... }`（`break` で止める）**: 始まり `lo`（Integer か Float）を倍精度にした `b` が有限で、幅 `s` を倍精度に
した `u` が 0 でも無限大でもなく向きが決まっていて（`StepDir`）、終わりが幅の向きの Float の無限大（`stepInfEnd u`。幅が正なら
正の無限大、負なら負の無限大）のとき、ブロックが `i < N` 回目は値 `i * u + b`（`fstepInfVal`）を受けて成功して `I` を保ち、どこかで
`break v` で抜ければ、呼び出しは `v` を返す。端を含むか（`x`）によらない。止まるまでの回数 `N` は `2^1024 - 2^970` より小さく、
繰り返しの上限より小さいこと。 -/
theorem range_step_inf_breaks {mode : IntMode} {blk : List Value → St → Outcome Value} {lo : RangeEnd} {b u : Float.Model}
    {s : Value} {x : Bool} {bound : Nat} {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hlo : lo.toValue.toFloat? = some b) (hs : s.toFloat? = some u) (hb : b.isFinite = true) (hinf : u.isInf = false)
    (hz : isZero u = false) (hdir : StepDir u) (hN : N < floatIntLimit)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.float (fstepInfVal b u i)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.float (fstepInfVal b u i)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.frange lo (.float (stepInfEnd u)) x) "step" [s] st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops_le (f := fun i : Nat => .float (fstepInfVal b u i))
    (nxt := fstepNext b (stepInfEnd u) u (floatStepSize b (stepInfEnd u) u x)) I Q' N
    (fun i st hi => by
      rw [floatStepSize_stepInfEnd_any hb hinf hz hdir x]
      exact fstepNext_inf hinf hz hdir (intToFloat_lt_inf_iff.2 (by omega)))
    (fun i s' hi hI => (hstep i s' hi hI).imp id (fun ⟨v, s'', h1, hQ⟩ => ⟨_, s'', h1, v, rfl, hQ⟩))
    bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  have hf : fstepO blk bound (.frange lo (.float (stepInfEnd u)) x) lo.toValue (.float (stepInfEnd u)) s x st =
      (.ok v, s') := by
    have he : (Value.float (stepInfEnd u)).toFloat? = some (stepInfEnd u) := rfl
    simp only [fstepO, hlo, he, hs, hz, Bool.false_eq_true, ↓reduceIte, hl]
    rfl
  cases lo with
  | int n => exact hf
  | float f => exact hf
  | nil => simp [RangeEnd.toValue, Value.toFloat?] at hlo
  | str t => simp [RangeEnd.toValue, Value.toFloat?] at hlo

/-- 幅 `u` が正の有限の値（0 でない）。`Integer#to_f` した幅がふつうの正の数であること。 -/
def PosStep (u : Float.Model) : Prop := ∃ m e hm, u.unpack = .finite .positive m e hm

/-- 幅 `u` が負の有限の値（0 でない）。 -/
def NegStep (u : Float.Model) : Prop := ∃ m e hm, u.unpack = .finite .negative m e hm

theorem PosStep.facts {u : Float.Model} (h : PosStep u) :
    u.isInf = false ∧ isZero u = false ∧ StepDir u ∧ stepInfEnd u = Float.Model.inf := by
  obtain ⟨m, e, hm, hu⟩ := h
  have hlt : Float.Model.lt u posZero = false := by
    simp only [Float.Model.lt, hu]; rw [show posZero.unpack = .zero .positive from rfl]; rfl
  refine ⟨by simp [Float.Model.isInf, hu, UnpackedFloat.isInf], by simp [isZero, hu], .inl ⟨?_, hlt⟩, by simp [stepInfEnd, hlt]⟩
  simp only [Float.Model.le, hu]; rw [show posZero.unpack = .zero .positive from rfl]; rfl

theorem NegStep.facts {u : Float.Model} (h : NegStep u) :
    u.isInf = false ∧ isZero u = false ∧ StepDir u ∧ stepInfEnd u = -Float.Model.inf := by
  obtain ⟨m, e, hm, hu⟩ := h
  have hlt : Float.Model.lt u posZero = true := by
    simp only [Float.Model.lt, hu]; rw [show posZero.unpack = .zero .positive from rfl]; rfl
  refine ⟨by simp [Float.Model.isInf, hu, UnpackedFloat.isInf], by simp [isZero, hu], .inr ⟨?_, hlt⟩, by simp [stepInfEnd, hlt]⟩
  simp only [Float.Model.le, hu]; rw [show posZero.unpack = .zero .positive from rfl]; rfl

/-- **`(a..-INF).each { ... }` は何も渡さない**: 終わりが負の無限大なら、どの Integer も終わりより大きいので、最初の回で終わり、
ブロックを呼ばずに Range を返す（端を含むかによらない）。 -/
theorem each_negInf_empty {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {f : Float.Model} {x : Bool}
    {bound : Nat} {st : St} (hf : f.unpack = .infinity .negative) (hb : 0 < bound) :
    blockSendO mode blk bound (.frange (.int a) (.float f) x) "each" [] st = (.ok (.frange (.int a) (.float f) x), st) := by
  obtain ⟨n, rfl⟩ : ∃ n, bound = n + 1 := ⟨bound - 1, by omega⟩
  show stepMoreO mode blk (n + 1) (.frange (.int a) (.float f) x) "each" [] st = _
  cases x <;> simp [stepMoreO, blockLoop, frangeNext, RangeEnd.toValue, numOrd, cmpIntFloat, hf, ordLe, ordLt, catchBrkO]

/-- 始まりが負の無限大の Range の `cover?`・`include?`: `(-INF..b).cover?(n)` は `n <= b`（`...b` なら `n < b`）。 -/
theorem frangeCover_neginf (b n : Int) (x : Bool) :
    frangeCover (.float (-Float.Model.inf)) (.int b) x (.int n) = .ok (if x then decide (n < b) else decide (n ≤ b)) := by
  cases x <;> simp [frangeCover, frangeCover.frangeCoverN, RangeEnd.isNil, numOrd, RangeEnd.toValue, ordLe_some_compare, ordLt_some_compare, cmpIntFloat, floatModel_unpack_neginf,
    show ordLe (some Ordering.lt) = true from rfl]

/-- `Float > Integer` の比べ方（`cmpIntFloat` は Integer から見た向き）。 -/
theorem ordGt_swap (o : Option Ordering) : ordGt (o.map Ordering.swap) = (o == some .lt) := by
  rcases o with _ | (_ | _ | _) <;> rfl

theorem ordLt_swap (o : Option Ordering) : ordLt (o.map Ordering.swap) = (o == some .gt) := by
  rcases o with _ | (_ | _ | _) <;> rfl

/-- 意味論の `x > n`（Float の `x` と Integer の `n`）は、`n` が `x` より小さいこと（正確な比較）。 -/
theorem gt_float_int (m : IntMode) (v : Float.Model) (n : Int) :
    evalBinOp m .gt (.float v) (.int n) = .ok (.bool (cmpIntFloat n v == some .lt)) := by
  cases m <;> simp [evalBinOp, floatBinOp, cmpNum, ordGt_swap]

/-- 意味論の `x < n`（Float の `x` と Integer の `n`）は、`n` が `x` より大きいこと（正確な比較）。 -/
theorem lt_float_int (m : IntMode) (v : Float.Model) (n : Int) :
    evalBinOp m .lt (.float v) (.int n) = .ok (.bool (cmpIntFloat n v == some .gt)) := by
  cases m <;> simp [evalBinOp, floatBinOp, cmpNum, ordLt_swap]

end SpinelSem
