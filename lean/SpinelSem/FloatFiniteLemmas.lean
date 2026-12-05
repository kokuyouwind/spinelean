import SpinelSem.FloatOps

/-!
# 段階104: 整数を倍精度にした値が有限であることと、終わりが無限大の `step` の回数

docs/decisions/2026-12-06-float-finite.md。段階103 の `float_step_inf_breaks` は、添字 `i` を倍精度にした値が無限大より小さいこと
（`hidx`）と、終わりのない `step` の回数が無限大になること（`hsz`）を前提にしていた。ここではどちらも一般に示す。

`Float.Model`（Lean のコアの IEEE 754 binary64 の論理モデル）には性質の補題がないので、丸め（`roundWithAccuracy`）と
詰める操作（`pack`）を直接たどる。

- `ofInt_isFinite`: **`|n| < 2^970` の整数を倍精度にした値は有限**（丸めた結果の指数を上から抑える `ofInt_bnd`。
  `2^970` は指数のあふれを避けるのに十分な、証明しやすい上限で、本当の境目 `2^1024 - 2^970` より小さい）
- `lt_inf_of_isFinite`: 有限の値は正の無限大より小さい
- `floatStepSize_infEnd`: **始まり `a` が有限で、幅 `u` が 0 でも無限大でも NaN でもないとき、終わりを幅の向きの無限大にした
  `ruby_float_step_size`（`floatStepSize`）は無限大**
- 補助: `infOf s`（符号 `s` の無限大）の四則演算、`unpack` した有限の値の指数は 971 以下（`unpack_finite_exp_le`）、
  正の有限の値を詰め直すと正の有限の値か 0（`pack_pos_finite`）
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)
open Float.Model Float.Model.UnpackedFloat

/-! ## 丸めた結果の指数の上限 -/

theorem repeat_mantissa (em : ExtendedMantissa) (k : Nat) :
    (Nat.repeat ExtendedMantissa.shiftRightOne k em).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    simp only [Nat.repeat, ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem ofMA_mantissa (m : Nat) (acc : Accuracy) : (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  cases acc with
  | exact => rfl
  | inexact o => cases o <;> rfl

theorem rounded_le (em : ExtendedMantissa) : em.roundedMantissa ≤ em.mantissa + 1 := by
  rcases em with ⟨m, r, s⟩
  cases r <;> cases s <;> simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven] <;> omega

/-- 不変条件: 仮数 `m` と指数 `e` が表す値が `2^K` より小さい（`e ≤ K`）。 -/
def MantBnd (K : Int) (m : Nat) (e : Int) : Prop := e ≤ K ∧ m < 2 ^ (K - e).toNat

theorem targetExp_le {K : Int} {m : Nat} {e : Int} (hK : 0 ≤ K) (h : MantBnd K m e) :
    Format.binary64.targetExponent (totalExponent m e) ≤ K := by
  obtain ⟨he, hm⟩ := h
  simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
  have : (m.log2 : Int) + 1 + e ≤ K + 1 := by
    by_cases h0 : m = 0
    · subst h0; rw [Nat.log2_zero]; omega
    · have := (Nat.log2_lt h0).2 hm
      omega
  omega

theorem shift_bnd {K : Int} {m : Nat} {e T : Int} {acc : Accuracy} (hT : T ≤ K) (h : MantBnd K m e) :
    MantBnd K (shiftToExponent m e acc T).1.mantissa (shiftToExponent m e acc T).2 := by
  obtain ⟨he, hm⟩ := h
  simp only [shiftToExponent]
  show _ ∧ (Nat.repeat ExtendedMantissa.shiftRightOne _ _).mantissa < _
  rw [repeat_mantissa, ofMA_mantissa]
  refine ⟨by omega, ?_⟩
  apply Nat.div_lt_of_lt_mul
  have h1 : (K - e).toNat = (K - (e + ((T - e).toNat : Int))).toNat + (T - e).toNat := by omega
  rw [h1, Nat.pow_add, Nat.mul_comm] at hm
  exact hm


theorem bnd_succ {K : Int} {m : Nat} {e : Int} (h : MantBnd K m e) (r : Nat) (hr : r ≤ m + 1) : MantBnd (K + 1) r e := by
  obtain ⟨he, hm⟩ := h
  refine ⟨by omega, ?_⟩
  rw [show (K + 1 - e).toNat = (K - e).toNat + 1 by omega, Nat.pow_succ]
  have : 1 ≤ 2 ^ (K - e).toNat := Nat.one_le_two_pow
  omega

theorem dite_zf {M : Nat} {e : Int} {s : Sign} {r : UnpackedFloat}
    (hr : (if h : M = 0 then UnpackedFloat.zero s else .finite s M e (Nat.pos_of_ne_zero h)) = r) :
    r = .zero s ∨ ∃ hm, r = .finite s M e hm := by
  by_cases h : M = 0
  · simp only [h, ↓reduceDIte] at hr; exact .inl hr.symm
  · simp only [h, ↓reduceDIte] at hr; exact .inr ⟨_, hr.symm⟩

/-- 丸めた結果は 0 か、指数が `K + 1` 以下の有限の値。 -/
theorem roundWithAccuracy_bnd {K : Int} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy} (hK : 0 ≤ K) (h : MantBnd K m e) :
    (∃ s', roundWithAccuracy Format.binary64 s m e acc = .zero s') ∨
    (∃ s' m' e' hm, roundWithAccuracy Format.binary64 s m e acc = .finite s' m' e' hm ∧ e' ≤ K + 1) := by
  have h1 := shift_bnd (acc := acc) (targetExp_le hK h) h
  have h2 := bnd_succ h1 _ (rounded_le _)
  have h3 := shift_bnd (acc := .exact) (targetExp_le (by omega) h2) h2
  generalize hr : roundWithAccuracy Format.binary64 s m e acc = r
  simp only [roundWithAccuracy, shiftToTargetExponent] at hr
  rcases dite_zf hr with hr | ⟨hm, hr⟩
  · exact .inl ⟨_, hr⟩
  · exact .inr ⟨_, _, _, _, hr, h3.1⟩

theorem round_bnd {K : Nat} {s : Sign} {n : Nat} (hn : n < 2 ^ K) :
    (∃ s', round Format.binary64 s n 0 = .zero s') ∨
    (∃ s' m' e' hm, round Format.binary64 s n 0 = .finite s' m' e' hm ∧ e' ≤ K + 1) := by
  simp only [round, decreaseExponent]
  refine roundWithAccuracy_bnd (K := K) (by omega) ⟨by omega, ?_⟩
  rw [Nat.shiftLeft_eq, show ((K : Int) - (0 - ((0 - _ : Int).toNat : Int))).toNat = K + (0 - Format.binary64.targetExponent (totalExponent n 0)).toNat by omega,
    Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos _)

theorem ofInt_bnd {K : Nat} {n : Int} (hn : n.natAbs < 2 ^ K) :
    (∃ s', UnpackedFloat.ofInt Format.binary64 n = .zero s') ∨
    (∃ s' m' e' hm, UnpackedFloat.ofInt Format.binary64 n = .finite s' m' e' hm ∧ e' ≤ K + 1) := by
  simp only [UnpackedFloat.ofInt, normalize]
  split
  · exact round_bnd (by omega)
  · exact .inl ⟨_, rfl⟩
  · exact round_bnd (by omega)


/-- 指数の欄がすべて 1 でなければ、無限大でも NaN でもない。 -/
theorem unpack_isFinite {b : BitVec Format.binary64.numBits} (h : unpackExponent b ≠ -1#_) :
    (UnpackedFloat.unpack Format.binary64 b).isFinite = true := by
  unfold UnpackedFloat.unpack
  simp only [h, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

theorem pack_zero_isFinite (s : Sign) : (Float.Model.pack (.zero s)).isFinite = true := by
  cases s <;> decide

theorem pack_finite_isFinite {s : Sign} {m : Nat} {e : Int} {hm : 0 < m} (he : e ≤ 971) :
    (Float.Model.pack (.finite s m e hm)).isFinite = true := by
  simp only [Float.Model.isFinite, Float.Model.unpack, Float.Model.pack, UInt64.toBitVec_ofBitVec]
  apply unpack_isFinite
  simp only [UnpackedFloat.pack]
  have hb : ¬ (2 ^ Format.binary64.exponentBits ≤ (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat + 1) := by
    simp [Format.exponentBias]; omega
  simp only [hb, ↓reduceIte]
  split
  · simp only [unpackExponent_packComponents]
    intro h
    have := congrArg BitVec.toNat h
    simp [Format.exponentBias] at this
    omega
  · simp only [unpackExponent_packComponents]
    decide

/-- **`|n| < 2^970` の整数を倍精度にした値は有限（無限大でも NaN でもない）。** -/
theorem ofInt_isFinite {n : Int} (hn : n.natAbs < 2 ^ 970) : (Float.Model.ofInt n).isFinite = true := by
  rcases ofInt_bnd hn with ⟨s, h⟩ | ⟨s, m, e, hm, h, he⟩
  · simp only [Float.Model.ofInt, h]; exact pack_zero_isFinite s
  · simp only [Float.Model.ofInt, h]; exact pack_finite_isFinite (by omega)

/-- 有限の値は正の無限大より小さい。 -/
theorem lt_inf_of_isFinite {x : Float.Model} (h : x.isFinite = true) : Float.Model.lt x Float.Model.inf = true := by
  simp only [Float.Model.lt, Float.Model.isFinite] at h ⊢
  rw [show Float.Model.inf.unpack = .infinity .positive from rfl]
  revert h
  cases x.unpack with
  | notANumber => intro h; cases h
  | infinity s => intro h; cases h
  | zero s => intro; rfl
  | finite s m e hm => intro; cases s <;> rfl


/-- **`|n| < 2^970` の整数を倍精度にした値（`Integer#to_f`）は有限。** -/
theorem intToFloat_isFinite {n : Int} (hn : n.natAbs < 2 ^ 970) : (intToFloat n).isFinite = true := ofInt_isFinite hn

/-- **`|n| < 2^970` の整数を倍精度にした値は正の無限大より小さい**（段階103 の `float_step_inf_breaks` の前提 `hidx` の形）。 -/
theorem intToFloat_lt_inf {n : Int} (hn : n.natAbs < 2 ^ 970) : Float.Model.lt (intToFloat n) Float.Model.inf = true :=
  lt_inf_of_isFinite (intToFloat_isFinite hn)

/-! ## 無限大の四則演算と、終わりが無限大の `step` の回数 -/

/-- 符号 `s` の無限大。 -/
abbrev infOf (s : UnpackedFloat.Sign) : Float.Model := Float.Model.pack (.infinity s)

theorem infOf_unpack (s : UnpackedFloat.Sign) : (infOf s).unpack = .infinity s := by cases s <;> rfl

theorem infOf_add {s : UnpackedFloat.Sign} {x : Float.Model} (hx : x.isFinite = true) : infOf s + x = infOf s := by
  show Float.Model.pack (UnpackedFloat.add _ (infOf s).unpack x.unpack) = _
  simp only [Float.Model.isFinite] at hx
  rw [infOf_unpack]
  revert hx; cases x.unpack <;> intro hx <;> first | (cases s <;> rfl) | (cases s <;> rename_i t _ _ _ <;> cases t <;> rfl) | cases hx

theorem add_infOf {s : UnpackedFloat.Sign} {x : Float.Model} (hx : x.isFinite = true) : x + infOf s = infOf s := by
  show Float.Model.pack (UnpackedFloat.add _ x.unpack (infOf s).unpack) = _
  simp only [Float.Model.isFinite] at hx
  rw [infOf_unpack]
  revert hx; cases x.unpack <;> intro hx <;> first | (cases s <;> rfl) | (cases s <;> rename_i t _ _ _ <;> cases t <;> rfl) | cases hx

theorem infOf_add_self (s : UnpackedFloat.Sign) : infOf s + infOf s = infOf s := by
  show Float.Model.pack (UnpackedFloat.add _ (infOf s).unpack (infOf s).unpack) = _
  rw [infOf_unpack]; cases s <;> rfl

theorem infOf_sub {s : UnpackedFloat.Sign} {x : Float.Model} (hx : x.isFinite = true) : infOf s - x = infOf s := by
  show Float.Model.pack (UnpackedFloat.sub _ (infOf s).unpack x.unpack) = _
  simp only [Float.Model.isFinite] at hx
  rw [infOf_unpack]
  revert hx; cases x.unpack <;> intro hx <;> first | (cases s <;> rfl) | (cases s <;> rename_i t _ _ _ <;> cases t <;> rfl) | cases hx

theorem infOf_abs (s : UnpackedFloat.Sign) : Float.Model.abs (infOf s) = infOf .positive := by
  show Float.Model.pack (UnpackedFloat.abs (infOf s).unpack) = _
  rw [infOf_unpack]; rfl

/-- 有限の値を倍精度に詰めると、有限か、同じ符号の無限大（指数があふれたとき）。 -/
theorem pack_finite_cases (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    (Float.Model.pack (.finite s m e hm)).isFinite = true ∨ Float.Model.pack (.finite s m e hm) = infOf s := by
  by_cases hb : 2 ^ Float.Model.Format.binary64.exponentBits ≤
      (e + ↑Float.Model.Format.binary64.exponentBias + ↑Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1
  · right
    simp only [infOf, Float.Model.pack, UnpackedFloat.pack, hb, ↓reduceIte]
  · left
    simp only [Float.Model.isFinite, Float.Model.unpack, Float.Model.pack, UInt64.toBitVec_ofBitVec]
    apply unpack_isFinite
    simp only [UnpackedFloat.pack, hb, ↓reduceIte]
    split
    · simp only [unpackExponent_packComponents]
      intro h
      have := congrArg BitVec.toNat h
      simp [Float.Model.Format.exponentBias] at this hb
      omega
    · simp only [unpackExponent_packComponents]
      decide

/-- NaN でない値の絶対値に正の無限大を足すと正の無限大。 -/
theorem abs_add_infPos {x : Float.Model} (hx : x.isFinite = true) :
    Float.Model.abs x + infOf .positive = infOf .positive := by
  simp only [Float.Model.isFinite] at hx
  have : Float.Model.abs x = Float.Model.pack x.unpack.abs := rfl
  rw [this]
  revert hx
  cases x.unpack with
  | notANumber => intro hx; cases hx
  | infinity s => intro hx; cases hx
  | zero s => intro _; exact add_infOf (x := Float.Model.pack (.zero .positive)) (by decide)
  | finite s m e hm =>
    intro _
    rcases pack_finite_cases .positive m e hm with h | h
    · exact add_infOf h
    · show Float.Model.pack (.finite .positive m e hm) + _ = _
      rw [h]; exact infOf_add_self _

theorem infOf_div {s t : UnpackedFloat.Sign} {x : Float.Model} {m : Nat} {e : Int} {hm : 0 < m}
    (hx : x.unpack = .finite t m e hm) : infOf s / x = infOf (s / t) := by
  show Float.Model.pack (UnpackedFloat.div _ (infOf s).unpack x.unpack) = _
  rw [infOf_unpack, hx]
  cases s <;> cases t <;> rfl

theorem infOf_floor (s : UnpackedFloat.Sign) : floatFloor (infOf s) = infOf s := by
  simp only [floatFloor, floatToIntWith, infOf_unpack]

theorem infOf_lt_posZero : Float.Model.lt (infOf .positive) posZero = false := rfl


theorem unpackSign_packComponents {spec : Float.Model.Format} {sign exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  obtain rfl : i = 0 := by omega
  have : ¬ (spec.mantissaBitsWithoutImplicit + spec.exponentBits < spec.mantissaBitsWithoutImplicit) := by omega
  simp [unpackSign, packComponents, BitVec.getLsbD_append, BitVec.getLsbD_eq_getElem, this, BitVec.getElem_append]

/-- 正の 0 か正の有限の値。 -/
def PosFin (y : Float.Model) : Prop :=
  y.unpack = .zero .positive ∨ ∃ m e hm, y.unpack = .finite .positive m e hm

theorem pack_pos_finite {m : Nat} {e : Int} {hm : 0 < m} (he : e ≤ 971) :
    PosFin (Float.Model.pack (.finite .positive m e hm)) := by
  have hb : ¬ (2 ^ Float.Model.Format.binary64.exponentBits ≤
      (e + ↑Float.Model.Format.binary64.exponentBias + ↑Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1) := by
    simp [Float.Model.Format.exponentBias]; omega
  simp only [PosFin, Float.Model.unpack, Float.Model.pack, UInt64.toBitVec_ofBitVec, UnpackedFloat.pack, hb, ↓reduceIte]
  split <;> (unfold UnpackedFloat.unpack; simp only [unpackSign_packComponents, unpackExponent_packComponents,
    unpackMantissa_packComponents]) <;> rw [show Sign.ofBitVec Sign.positive.toBitVec = .positive from rfl]
  · split
    · rename_i h
      have := congrArg BitVec.toNat h
      simp [Float.Model.Format.exponentBias] at this hb
      omega
    split
    · split
      · exact .inl rfl
      · refine .inr ⟨_, _, ?_, rfl⟩
        rename_i h0
        exact Nat.pos_of_ne_zero (fun h1 => h0 (BitVec.eq_of_toNat_eq (by simp [h1])))
    · exact .inr ⟨_, _, by simp, rfl⟩
  · split
    · exact absurd ‹_› (by decide)
    split
    · split
      · exact .inl rfl
      · refine .inr ⟨_, _, ?_, rfl⟩
        rename_i h0
        exact Nat.pos_of_ne_zero (fun h1 => h0 (BitVec.eq_of_toNat_eq (by simp [h1])))
    · exact .inr ⟨_, _, by simp, rfl⟩

theorem unpack_finite_exp_le {x : Float.Model} {s : UnpackedFloat.Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : x.unpack = .finite s m e hm) : e ≤ 971 := by
  simp only [Float.Model.unpack] at h
  unfold UnpackedFloat.unpack at h
  simp only at h
  split at h
  · split at h <;> cases h
  · rename_i hne
    split at h
    · split at h
      · cases h
      · injection h with _ _ he
        subst he
        rename_i h0 _ _ _
        simp [h0, Float.Model.Format.exponentBias]
    · injection h with _ _ he
      subst he
      have h1 := (unpackExponent (spec := Float.Model.Format.binary64) x.toBits.toBitVec).isLt
      have h2 : (unpackExponent (spec := Float.Model.Format.binary64) x.toBits.toBitVec).toNat ≠ 2047 :=
        fun h3 => hne (BitVec.eq_of_toNat_eq (by simp [h3]))
      simp [Float.Model.Format.exponentBias] at h1 ⊢
      omega


theorem infOf_div_posFin {s : UnpackedFloat.Sign} {x : Float.Model} (hx : PosFin x) : infOf s / x = infOf s := by
  show Float.Model.pack (UnpackedFloat.div _ (infOf s).unpack x.unpack) = _
  rw [infOf_unpack]
  rcases hx with hx | ⟨m, e, hm, hx⟩ <;> rw [hx] <;> cases s <;> rfl

theorem abs_posFin {x : Float.Model} {s : UnpackedFloat.Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hx : x.unpack = .finite s m e hm) : PosFin (Float.Model.abs x) := by
  have : Float.Model.abs x = Float.Model.pack x.unpack.abs := rfl
  rw [this, hx]
  exact pack_pos_finite (unpack_finite_exp_le hx)

theorem infOf_mul_pos {s : UnpackedFloat.Sign} {x : Float.Model} (hx : x.isFinite = true)
    (hp : Float.Model.lt posZero x = true) : infOf s * x = infOf s := by
  show Float.Model.pack (UnpackedFloat.mul _ (infOf s).unpack x.unpack) = _
  simp only [Float.Model.isFinite, Float.Model.lt] at hx hp
  rw [show posZero.unpack = .zero .positive from rfl] at hp
  rw [infOf_unpack]
  revert hx hp
  cases x.unpack with
  | notANumber => intro hx; cases hx
  | infinity t => intro hx; cases hx
  | zero t => intro _ hp; cases hp
  | finite t m e hm =>
    intro _ hp
    cases t
    · cases hp
    · cases s <;> rfl

theorem floatStepSize_infEnd {a u : Float.Model} (ha : a.isFinite = true) (hz : isZero u = false) (hinf : u.isInf = false)
    (hdir : (Float.Model.le posZero u = true ∧ Float.Model.lt u posZero = false) ∨
    (Float.Model.le posZero u = false ∧ Float.Model.lt u posZero = true)) :
    floatStepSize a (if Float.Model.lt u posZero then -Float.Model.inf else Float.Model.inf) u false = Float.Model.inf := by
  have hhalf : Float.Model.lt floatHalf (infOf .positive) = true := by decide +kernel
  have hhf : floatHalf.isFinite = true := by decide +kernel
  have hone : floatOne.isFinite = true := by decide +kernel
  have hef : dblEpsilon.isFinite = true := by decide +kernel
  have hep : Float.Model.lt posZero dblEpsilon = true := by decide +kernel
  have hlt : Float.Model.lt (infOf .positive) posZero = false := rfl
  -- u は 0 でも無限大でも NaN でもない有限の値
  obtain ⟨su, mu, eu, hmu, hu⟩ : ∃ su mu eu hmu, u.unpack = .finite su mu eu hmu := by
    simp only [isZero, Float.Model.isInf, Float.Model.le, Float.Model.lt] at hz hinf hdir
    rw [show posZero.unpack = .zero .positive from rfl] at hdir
    revert hz hinf hdir
    cases u.unpack with
    | notANumber => intro _ _ h; simp [UnpackedFloat.le, UnpackedFloat.lt, UnpackedFloat.compare] at h
    | infinity s => intro _ h; simp [UnpackedFloat.isInf] at h
    | zero s => intro h; simp at h
    | finite su mu eu hmu => intro _ _ _; exact ⟨_, _, _, _, rfl⟩
  have hau := abs_posFin hu
  have key : ∀ sf : UnpackedFloat.Sign, sf / su = .positive →
      floatStepSize a (infOf sf) u false = Float.Model.inf := by
    intro sf hsf
    have hn : (infOf sf - a) / u = infOf .positive := by rw [infOf_sub ha, infOf_div hu, hsf]
    have herr : (Float.Model.abs a + Float.Model.abs (infOf sf) + Float.Model.abs (infOf sf - a)) /
        Float.Model.abs u * dblEpsilon = infOf .positive := by
      rw [infOf_sub ha, infOf_abs, abs_add_infPos ha, infOf_add_self, infOf_div_posFin hau, infOf_mul_pos hef hep]
    simp only [floatStepSize, hz, hinf, Bool.false_eq_true, ↓reduceIte, hn, herr]
    simp only [hhalf, ↓reduceIte, hlt, infOf_add hhf, infOf_floor, infOf_add hone, ite_self, Bool.false_eq_true]
    rfl
  have hlu : Float.Model.lt u posZero = (match su with | .positive => false | .negative => true) := by
    simp only [Float.Model.lt, hu]
    rw [show posZero.unpack = .zero .positive from rfl]
    cases su <;> rfl
  rcases hdir with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> rw [hlu] at h2 <;> cases su <;> try cases h2
  · exact key .positive rfl
  · exact key .negative rfl

end SpinelSem
