import SpinelSem.EndlessStepLemmas
import SpinelSem.FloatStepLemmas
import SpinelSem.FloatFiniteLemmas

/-!
# 段階103: Float の終わりのない `step`（ブロックつき）

docs/decisions/2026-12-05-endless-with-index.md。段階84 で、終わりのない `step` の始まりか幅が Float のとき、意味論は CRuby の
`num_step` と同じく終わりを幅の向きの Float の無限大にして `ruby_float_step`（`fstepO`）で回すようにした（`numStepO`）。
ここでは、ブロックが `break` で止めるまで `i * unit + beg` を順に渡すことを示す。

- `fstepInfVal`: `i` 回目に渡す値 `i * unit + beg`（`i` は倍精度にしてから掛ける。CRuby の `ruby_float_step` と同じ）
- `float_step_inf_breaks`: **ブロックつきの終わりのない `a.step(nil, s) { ... }`（Float の `a`、`break` で止める）**
- `floatModel_lt_inf_left`・`floatModel_lt_neginf_right`: 正の無限大より大きい値、負の無限大より小さい値はない（IEEE の比較）
- `ordGt_cmpFloat`・`ordLt_cmpFloat`: 意味論の Float の `>`・`<` は IEEE の `<`（仕様を `Float.Model.lt` で書くため）

回数 `floatStepSize`（終わりが無限大なら無限大）と、`i` を倍精度にした値が無限大より小さいことは、段階103 では前提にした
（`hsz`・`hidx`）。段階104 で `FloatFiniteLemmas.lean` がどちらも一般に示したので、前提を外した形を足した:

- `float_step_inf_breaks_fin`: **始まり `a` が有限で、止まるまでの回数 `N` が `2^970` より小さければ成り立つ形**（`hsz`・`hidx` を外した）
- `int_float_step_inf_breaks`: **Integer の受け手で幅が Float の終わりのない `a.step(nil, u) { ... }`**（`|a| < 2^970`）
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)

/-- 終わりのない Float の `step` が `i` 回目に渡す値（`ruby_float_step` の `i * unit + beg`）。 -/
def fstepInfVal (b u : Float.Model) (i : Nat) : Float.Model := intToFloat i * u + b

/-- 幅 `u` の向きの無限大（`numStepO` が終わりのない `step` の終わりにするもの。CRuby の `num_step`）。 -/
def stepInfEnd (u : Float.Model) : Float.Model :=
  if Float.Model.lt u posZero then -Float.Model.inf else Float.Model.inf

theorem floatModel_unpack_inf : Float.Model.inf.unpack = .infinity .positive := rfl

theorem floatModel_unpack_neginf : (-Float.Model.inf).unpack = .infinity .negative := rfl

/-- 正の無限大より大きい値はない。 -/
theorem floatModel_lt_inf_left (x : Float.Model) : Float.Model.lt Float.Model.inf x = false := by
  unfold Float.Model.lt
  rw [floatModel_unpack_inf]
  generalize x.unpack = y
  cases y with
  | notANumber => rfl
  | infinity s => cases s <;> rfl
  | zero s => rfl
  | finite s m e h => rfl

/-- 負の無限大より小さい値はない。 -/
theorem floatModel_lt_neginf_right (x : Float.Model) : Float.Model.lt x (-Float.Model.inf) = false := by
  unfold Float.Model.lt
  rw [floatModel_unpack_neginf]
  generalize x.unpack = y
  cases y with
  | notANumber => rfl
  | infinity s => cases s <;> rfl
  | zero s => cases s <;> rfl
  | finite s m e h => cases s <;> rfl

/-- IEEE の比較の向きを入れ替えると、結果の順序も入れ替わる。 -/
theorem unpacked_compare_swap (x y : UnpackedFloat) :
    UnpackedFloat.compare x y = (UnpackedFloat.compare y x).map Ordering.swap := by
  cases x with
  | notANumber => cases y <;> rfl
  | infinity s => cases y with
    | notANumber => rfl
    | infinity t => cases s <;> cases t <;> rfl
    | zero t => cases s <;> rfl
    | finite t m e h => cases s <;> cases t <;> rfl
  | zero s => cases y with
    | notANumber => rfl
    | infinity t => cases t <;> rfl
    | zero t => rfl
    | finite t m e h => cases t <;> rfl
  | finite s m e h => cases y with
    | notANumber => rfl
    | infinity t => cases t <;> cases s <;> rfl
    | zero t => cases s <;> rfl
    | finite t m' e' h' =>
      cases s <;> cases t <;> simp [UnpackedFloat.compare, Ordering.swap_then, Int.compare_swap, Nat.compare_swap]

/-- `x > y`（`ordGt (cmpFloat x y)`）は IEEE の `y < x`。 -/
theorem ordGt_cmpFloat (x y : Float.Model) : ordGt (cmpFloat x y) = Float.Model.lt y x := by
  simp only [ordGt, cmpFloat, Float.Model.compare, Float.Model.lt, UnpackedFloat.lt]
  rw [unpacked_compare_swap]
  generalize UnpackedFloat.compare y.unpack x.unpack = o
  cases o with
  | none => rfl
  | some o => cases o <;> rfl

/-- `x < y`（`ordLt (cmpFloat x y)`）は IEEE の `x < y`。 -/
theorem ordLt_cmpFloat (x y : Float.Model) : ordLt (cmpFloat x y) = Float.Model.lt x y := rfl

/-- 幅 `u` の向きが決まっている（正なら `0 <= u` で `u < 0` でない、負ならその逆。NaN は除く）。 -/
def StepDir (u : Float.Model) : Prop :=
  (Float.Model.le posZero u = true ∧ Float.Model.lt u posZero = false) ∨
    (Float.Model.le posZero u = false ∧ Float.Model.lt u posZero = true)

/-- 終わりが幅の向きの無限大なら、`ruby_float_step` の `i` 回目の値は終わりの値に直されず `i * unit + beg` のまま。 -/
theorem fstepNext_inf {b u : Float.Model} {i : Nat} {st : St} (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u) (hi : Float.Model.lt (intToFloat i) Float.Model.inf = true) :
    fstepNext b (stepInfEnd u) u Float.Model.inf i st = some (.float (fstepInfVal b u i)) := by
  simp only [fstepNext, floatStepAt, hinf, hz, hi, Bool.false_eq_true, ite_false, ite_true, Option.map_some,
    fstepInfVal]
  rcases hdir with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, stepInfEnd, h', floatModel_lt_inf_left]
  · simp [h, stepInfEnd, h', floatModel_lt_neginf_right]

/-- **ブロックつきの終わりのない Float の `a.step(nil, s) { ... }`（`break` で止める）**: 幅 `s` を倍精度にした `u` が 0 でも無限大でもなく
向きが決まっていて（`StepDir`）、回数が無限大（`hsz`）、`N` 回目までの添字を倍精度にした値が無限大より小さいとき（`hidx`）、
ブロックが `i < N` 回目は値 `i * u + a`（`fstepInfVal`）を受けて成功して `I` を保ち、どこかで `break v` で抜ければ、呼び出しは `v` を返す
（上限は `N` より大きいこと）。CRuby の `num_step` は終わりの nil を幅の向きの無限大にして `ruby_float_step` で回す（`numStepO`）。 -/
theorem float_step_inf_breaks {blk : List Value → St → Outcome Value} {a u : Float.Model} {s : Value} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hs : s.toFloat? = some u) (hinf : u.isInf = false) (hz : isZero u = false) (hdir : StepDir u)
    (hsz : floatStepSize a (stepInfEnd u) u false = Float.Model.inf)
    (hidx : ∀ i ≤ N, Float.Model.lt (intToFloat i) Float.Model.inf = true)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.float a) "step" [.nil, s] st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops_le (f := fun i : Nat => .float (fstepInfVal a u i))
    (nxt := fstepNext a (stepInfEnd u) u (floatStepSize a (stepInfEnd u) u false)) I Q' N
    (fun i st hi => by rw [hsz]; exact fstepNext_inf hinf hz hdir (hidx i hi))
    (fun i s' hi hI => (hstep i s' hi hI).imp id (fun ⟨v, s'', h1, hQ⟩ => ⟨_, s'', h1, v, rfl, hQ⟩))
    bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  have hl' : blockLoop blk (fstepNext a (stepInfEnd u) u (floatStepSize a (stepInfEnd u) u false)) 0 bound st =
      (.error (.brk v), s') := hl
  simp only [stepInfEnd] at hl'
  simp [blockSendO, stepMoreO, numStepO, fstepO, hs]
  simp [Value.toFloat?, hz, hl', catchBrkO]

/-- `stepInfEnd` を終わりにした回数は無限大（`floatStepSize_infEnd` の `stepInfEnd` の形）。 -/
theorem floatStepSize_stepInfEnd {a u : Float.Model} (ha : a.isFinite = true) (hinf : u.isInf = false)
    (hz : isZero u = false) (hdir : StepDir u) : floatStepSize a (stepInfEnd u) u false = Float.Model.inf :=
  floatStepSize_infEnd ha hz hinf hdir

/-- **ブロックつきの終わりのない Float の `a.step(nil, s) { ... }`（前提を外した形）**: `float_step_inf_breaks` の、回数が無限大なこと
（`hsz`）と添字を倍精度にした値が無限大より小さいこと（`hidx`）を、始まり `a` が有限なこと（`ha`）と、止まるまでの回数 `N` が
`2^970` より小さいこと（`hN`）に置き換えた形。 -/
theorem float_step_inf_breaks_fin {blk : List Value → St → Outcome Value} {a u : Float.Model} {s : Value} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hs : s.toFloat? = some u) (ha : a.isFinite = true) (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u) (hN : N < 2 ^ 970)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.float a) "step" [.nil, s] st = (.ok v, s') ∧ Q v s' :=
  float_step_inf_breaks I Q N hs hinf hz hdir (floatStepSize_stepInfEnd ha hinf hz hdir)
    (fun i hi => intToFloat_lt_inf (by simp only [Int.natAbs_natCast]; omega)) hstep hbound h0

/-- **Integer の受け手で幅が Float の終わりのない `a.step(nil, s) { ... }`（`break` で止める）**: CRuby の `num_step` は、幅が
Float なら受け手の Integer `a` も倍精度にして（`intToFloat a`）`ruby_float_step` で回す（`numStepO` の終わりが nil の枝）。
`float_step_inf_breaks_fin` の受け手が Integer の形。ブロックが `i` 回目に受ける値は `i * u + a.to_f`。`|a| < 2^970` のこと。 -/
theorem int_float_step_inf_breaks {blk : List Value → St → Outcome Value} {a : Int} {u : Float.Model} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (ha : a.natAbs < 2 ^ 970) (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u) (hN : N < 2 ^ 970)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.float (fstepInfVal (intToFloat a) u i)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.float (fstepInfVal (intToFloat a) u i)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.int a) "step" [.nil, .float u] st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  let b := intToFloat a
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops_le (f := fun i : Nat => .float (fstepInfVal b u i))
    (nxt := fstepNext b (stepInfEnd u) u (floatStepSize b (stepInfEnd u) u false)) I Q' N
    (fun i st hi => by
      rw [floatStepSize_stepInfEnd (intToFloat_isFinite ha) hinf hz hdir]
      exact fstepNext_inf hinf hz hdir (intToFloat_lt_inf (by simp only [Int.natAbs_natCast]; omega)))
    (fun i s' hi hI => (hstep i s' hi hI).imp id (fun ⟨v, s'', h1, hQ⟩ => ⟨_, s'', h1, v, rfl, hQ⟩))
    bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  have hl' : blockLoop blk (fstepNext b (stepInfEnd u) u (floatStepSize b (stepInfEnd u) u false)) 0 bound st =
      (.error (.brk v), s') := hl
  simp only [stepInfEnd] at hl'
  simp [blockSendO, stepMoreO, numStepO, fstepO]
  simp [Value.toFloat?, hz, b, hl', catchBrkO]

end SpinelSem
