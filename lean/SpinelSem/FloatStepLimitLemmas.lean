import SpinelSem.FloatEndlessStepLemmas

/-!
# 回数の多い Float の終わりのない `step` と、整数を倍精度にした値が有限になるちょうどの境目

docs/decisions/2026-12-07-float-step-limit.md。`float_step_inf_breaks_fin`・`int_float_step_inf_breaks` は、止まるまでの回数 `N` と
Integer の受け手 `a` が `2^970` より小さいことを前提にしていた（`ofInt_isFinite` の証明しやすい上限）。ここでは本当の境目
`floatIntLimit = 2^1024 - 2^970` を示し、前提をそこまで広げる。`2^1024 - 2^970` は、仮数 53 ビットのいちばん大きい有限の値
`(2^53 - 1) * 2^971` と、あふれて無限大になる `2^1024` のちょうど真ん中で、最近接偶数への丸めはこの点を偶数の側（`2^1024`）へ丸める。

- **`ofInt_isFinite_iff`**: **整数 `n` を倍精度にした値が有限なのは、`|n| < 2^1024 - 2^970` のときちょうど**（越えると符号つきの無限大、`ofInt_big`）
- **`intToFloat_lt_inf_iff`**: **整数 `n` を倍精度にした値が正の無限大より小さいのは、`n < 2^1024 - 2^970` のときちょうど**
  （負の整数は、あふれても負の無限大なので正の無限大より小さい）
- **`float_step_inf_breaks_lim`**・**`int_float_step_inf_breaks_lim`**: 終わりのない `a.step(nil, s) { ... }` の `break` で抜ける形の、
  回数 `N`（と Integer の受け手 `a`）の前提を `2^1024 - 2^970` より小さいことに広げた形（旧 `*_fin`・`int_float_step_inf_breaks` は系）
- **`float_step_inf_count`**: **ブロックが一度も抜けなければ、終わりのない Float の `step` はブロックをちょうど `2^1024 - 2^970` 回呼んで
  受け手を返す**（`i` を倍精度にした値が無限大になったところで `ruby_float_step` の `i < n` が偽になる）。CRuby の `ruby_float_step` は
  添字を `long` で数えるので、`2^63` 回で先にあふれる（未定義動作）。意味論は添字を自然数で数えるので、ここが CRuby と違う
  （`2^63` 回ブロックを呼ぶことは実際には起きないので、差分テストでは見えない）
- 補助: `round_big`（`2^970` 以上の整数の丸めの形）、`roundedBig_facts`（1回目の丸めの仮数）、`round_big_lt`・`round_big_ge`（境目の両側）
-/

namespace SpinelSem

open Float.Model (UnpackedFloat)
open Float.Model Float.Model.UnpackedFloat

/-- 丸めの最後の `if`: 仮数が 0 なら 0、そうでなければ有限の値（`dite_zf` に仮数が 0 なことを足した形）。 -/
theorem dite_zf' {M : Nat} {e : Int} {s : Sign} {r : UnpackedFloat}
    (hr : (if h : M = 0 then UnpackedFloat.zero s else .finite s M e (Nat.pos_of_ne_zero h)) = r) :
    (M = 0 ∧ r = .zero s) ∨ ∃ hm, r = .finite s M e hm := by
  by_cases h : M = 0
  · simp only [h, ↓reduceDIte] at hr; exact .inl ⟨h, hr.symm⟩
  · simp only [h, ↓reduceDIte] at hr; exact .inr ⟨_, hr.symm⟩

/-- `2^970` 以上の整数 `n` の1回目の丸めの仮数（右に `L - 52` だけずらして丸めたもの。`L` は最上位のビットの位置）。 -/
def roundedBig (n : Nat) : Nat := (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (n.log2 - 52)).roundedMantissa

/-- `2^970` 以上の整数の丸め: 結果は仮数 `roundedBig n / 2^k`・指数 `(L - 52) + k` の値（仮数が 0 なら 0）。`k` は2回目のずらしの量。 -/
theorem round_big {s : Sign} {n : Nat} (hn : 2 ^ 970 ≤ n) :
    let k := (Format.binary64.targetExponent (totalExponent (roundedBig n) ↑(n.log2 - 52)) - ↑(n.log2 - 52)).toNat
    (roundedBig n / 2 ^ k = 0 ∧ round Format.binary64 s n 0 = .zero s) ∨
    ∃ hm, round Format.binary64 s n 0 = .finite s (roundedBig n / 2 ^ k) (↑(n.log2 - 52) + ↑k) hm := by
  intro k
  have hL : 970 ≤ n.log2 := (Nat.le_log2 (by omega)).2 hn
  have hT : Format.binary64.targetExponent (totalExponent n 0) = (n.log2 : Int) - 52 := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]; simp; omega
  generalize hR : round Format.binary64 s n 0 = R
  simp only [round, decreaseExponent, hT, show (0 - ((n.log2 : Int) - 52)).toNat = 0 by omega, Nat.shiftLeft_zero] at hR
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, hT, Int.ofNat_zero, Int.sub_zero, Int.zero_add,
    show ((n.log2 : Int) - 52).toNat = n.log2 - 52 by omega] at hR
  have hM : ∀ r j, (ExtendedMantissa.ofMantissaAndAccuracy r .exact >>> j).mantissa = r / 2 ^ j := fun r j => by
    show (Nat.repeat ExtendedMantissa.shiftRightOne j (ExtendedMantissa.ofMantissaAndAccuracy r .exact)).mantissa = _
    rw [repeat_mantissa, ofMA_mantissa]
  simp only [hM] at hR
  exact dite_zf' hR
/-- 丸めた仮数は元の仮数より小さくならない。 -/
theorem rounded_ge (em : ExtendedMantissa) : em.mantissa ≤ em.roundedMantissa := by
  rcases em with ⟨m, r, s⟩
  cases r <;> cases s <;> simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]

/-- 丸めのビットが 0 なら、丸めても仮数は変わらない。 -/
theorem rounded_of_roundBit_false {em : ExtendedMantissa} (h : em.roundBit = false) :
    em.roundedMantissa = em.mantissa := by
  rcases em with ⟨m, r, s⟩
  subst h
  cases s <;> rfl

/-- 丸めのビットが 1 で仮数が奇数なら、最近接偶数への丸めは仮数を 1 増やす（ちょうど真ん中でも）。 -/
theorem rounded_of_roundBit_odd {em : ExtendedMantissa} (h : em.roundBit = true) (ho : em.mantissa % 2 = 1) :
    em.roundedMantissa = em.mantissa + 1 := by
  rcases em with ⟨m, r, s⟩
  subst h
  cases s <;> simp_all [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]

/-- 1回目の丸め: 仮数 `q = n / 2^(L-52)` は `2^52` 以上 `2^53` 未満、丸めた仮数は `q` か `q + 1`。丸めのビットは `n / 2^(L-53) % 2`。 -/
theorem roundedBig_facts {n : Nat} (hn : 2 ^ 970 ≤ n) :
    2 ^ 52 ≤ n / 2 ^ (n.log2 - 52) ∧ n / 2 ^ (n.log2 - 52) < 2 ^ 53 ∧
    n / 2 ^ (n.log2 - 52) ≤ roundedBig n ∧ roundedBig n ≤ n / 2 ^ (n.log2 - 52) + 1 ∧
    (n / 2 ^ (n.log2 - 53) % 2 = 0 → roundedBig n = n / 2 ^ (n.log2 - 52)) ∧
    (n / 2 ^ (n.log2 - 53) % 2 = 1 → n / 2 ^ (n.log2 - 52) % 2 = 1 → roundedBig n = n / 2 ^ (n.log2 - 52) + 1) := by
  have hL : 970 ≤ n.log2 := (Nat.le_log2 (by omega)).2 hn
  have hm : (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (n.log2 - 52)).mantissa = n / 2 ^ (n.log2 - 52) := by
    show (Nat.repeat ExtendedMantissa.shiftRightOne _ (ExtendedMantissa.ofMantissaAndAccuracy n .exact)).mantissa = _
    rw [repeat_mantissa, ofMA_mantissa]
  have hb : (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (n.log2 - 52)).roundBit = (n / 2 ^ (n.log2 - 53) % 2 != 0) := by
    rw [show n.log2 - 52 = n.log2 - 53 + 1 by omega]
    show (ExtendedMantissa.shiftRightOne (Nat.repeat ExtendedMantissa.shiftRightOne (n.log2 - 53) (ExtendedMantissa.ofMantissaAndAccuracy n .exact))).roundBit = _
    simp only [ExtendedMantissa.shiftRightOne, repeat_mantissa, ofMA_mantissa]
  have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hp : 2 ^ n.log2 = 2 ^ 52 * 2 ^ (n.log2 - 52) := by rw [← Nat.pow_add]; congr 1; omega
  have hp' : 2 ^ (n.log2 + 1) = 2 ^ 53 * 2 ^ (n.log2 - 52) := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega),
    ?_, ?_, ?_, ?_⟩
  · rw [← hm]; exact rounded_ge _
  · rw [← hm]; exact rounded_le _
  · intro h; unfold roundedBig; rw [rounded_of_roundBit_false (by rw [hb]; simp [h]), hm]
  · intro h ho; unfold roundedBig; rw [rounded_of_roundBit_odd (by rw [hb]; simp [h]) (by rw [hm]; exact ho), hm]

/-- 2回目のずらしの量: 丸めた仮数が `2^53` 未満なら 0、ちょうど `2^53` なら 1。 -/
theorem big_k {r T : Nat} (hT : 900 ≤ T) (hr : 0 < r) (hr' : r ≤ 2 ^ 53) :
    ((Format.binary64.targetExponent (totalExponent r ↑T) - ↑T).toNat = 0 ∧ r < 2 ^ 53) ∨
    ((Format.binary64.targetExponent (totalExponent r ↑T) - ↑T).toNat = 1 ∧ r = 2 ^ 53) := by
  simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
  by_cases h : r = 2 ^ 53
  · subst h; rw [Nat.log2_two_pow]; simp; omega
  · have := (Nat.log2_lt (by omega)).2 (show r < 2 ^ 53 by omega)
    left; refine ⟨?_, by omega⟩; simp; omega

/-- 指数が 972 以上の有限の値を倍精度に詰めると、同じ符号の無限大。 -/
theorem pack_finite_big {s : Sign} {m : Nat} {e : Int} {hm : 0 < m} (he : 972 ≤ e) :
    Float.Model.pack (.finite s m e hm) = infOf s := by
  have hb : 2 ^ Float.Model.Format.binary64.exponentBits ≤
      (e + ↑Float.Model.Format.binary64.exponentBias + ↑Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1 := by
    simp [Float.Model.Format.exponentBias]; omega
  simp only [infOf, Float.Model.pack, UnpackedFloat.pack, hb, ↓reduceIte]

/-- 整数を倍精度にした値が有限になる境目 `2^1024 - 2^970`（`(2^53 - 1) * 2^971` と `2^1024` の真ん中）。 -/
def floatIntLimit : Nat := 2 ^ 1024 - 2 ^ 970

/-- 旧い上限 `2^970` は境目より小さい（旧形が系として従う）。 -/
theorem two_pow_970_lt_floatIntLimit : 2 ^ 970 < floatIntLimit := by
  have := Nat.pow_add 2 54 970
  simp only [floatIntLimit]
  generalize 2 ^ 970 = x at this ⊢
  omega

/-- `2^970` 以上で境目より小さい整数を倍精度にした値は有限（指数が 971 以下）。 -/
theorem round_big_lt {s : Sign} {n : Nat} (hn : 2 ^ 970 ≤ n) (hlim : n < floatIntLimit) :
    (Float.Model.pack (round Format.binary64 s n 0)).isFinite = true := by
  obtain ⟨hq1, hq2, hr1, hr2, hev, -⟩ := roundedBig_facts hn
  have hL : 970 ≤ n.log2 := (Nat.le_log2 (by omega)).2 hn
  have hL' : n.log2 < 1024 := (Nat.log2_lt (by omega)).2 (by simp only [floatIntLimit] at hlim; omega)
  rcases round_big (s := s) hn with ⟨-, h⟩ | ⟨hm, h⟩
  · rw [h]; exact pack_zero_isFinite s
  · rw [h]; apply pack_finite_isFinite
    rcases big_k (r := roundedBig n) (T := n.log2 - 52) (by omega) (by omega) (by omega) with ⟨hk, -⟩ | ⟨hk, hr⟩
    · rw [hk]; omega
    · rw [hk]
      by_cases h1023 : n.log2 = 1023
      · exfalso
        have hp : n / 2 ^ (n.log2 - 52) = n / 2 ^ (n.log2 - 53) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
        simp only [floatIntLimit] at hlim
        have : n / 2 ^ (n.log2 - 53) < 2 ^ 54 - 1 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by
            rw [show n.log2 - 53 = 970 by omega]
            have := Nat.pow_add 2 54 970
            generalize 2 ^ 970 = x at *
            omega)
        generalize n / 2 ^ (n.log2 - 53) = d at *
        generalize n / 2 ^ (n.log2 - 52) = q at *
        omega
      · omega

/-- 境目以上の整数を倍精度にした値は、同じ符号の無限大（指数が 972 以上）。 -/
theorem round_big_ge {s : Sign} {n : Nat} (hlim : floatIntLimit ≤ n) :
    Float.Model.pack (round Format.binary64 s n 0) = infOf s := by
  have hlim' : 2 ^ 54 * 2 ^ 970 - 2 ^ 970 ≤ n := by
    have := Nat.pow_add 2 54 970
    simp only [floatIntLimit] at hlim
    generalize 2 ^ 970 = x at this hlim ⊢; omega
  have hn : 2 ^ 970 ≤ n := by generalize 2 ^ 970 = x at hlim' ⊢; omega
  have hL : 53 + 970 ≤ n.log2 := (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.le_of_eq (Nat.pow_add 2 53 970)) (by
    generalize 2 ^ 970 = x at hlim' ⊢; omega))
  obtain ⟨hq1, hq2, hr1, hr2, -, hodd⟩ := roundedBig_facts hn
  rcases big_k (r := roundedBig n) (T := n.log2 - 52) (by omega) (by omega) (by omega) with ⟨hk, hr⟩ | ⟨hk, hr⟩
  · -- 繰り上がらないのは、最上位のビットが 1024 以上のときだけ
    have hL' : 1024 ≤ n.log2 := by
      refine Nat.lt_of_le_of_ne hL (fun h => ?_)
      have hp : n / 2 ^ (n.log2 - 52) = n / 2 ^ (n.log2 - 53) / 2 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
      have he : n.log2 - 53 = 970 := by omega
      have hd : 2 ^ 54 - 1 ≤ n / 2 ^ (n.log2 - 53) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by
        rw [he]; omega)
      have hd' : n / 2 ^ (n.log2 - 53) < 2 ^ 54 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by
        rw [he]
        have h1 := (Nat.log2_lt (n := n) (k := 54 + 970) (by omega)).1 (by omega)
        exact Nat.lt_of_lt_of_eq h1 (Nat.pow_add 2 54 970))
      generalize n / 2 ^ (n.log2 - 53) = d at hp hd hd' hodd
      generalize n / 2 ^ (n.log2 - 52) = q at hp hodd hq1 hq2 hr1 hr2
      omega
    rcases round_big (s := s) hn with ⟨h0, -⟩ | ⟨hm, h⟩
    · rw [hk, Nat.pow_zero, Nat.div_one] at h0; omega
    · rw [h]; apply pack_finite_big; rw [hk]; omega
  · rcases round_big (s := s) hn with ⟨h0, -⟩ | ⟨hm, h⟩
    · rw [hk, hr] at h0; simp at h0
    · rw [h]; apply pack_finite_big; rw [hk]; omega

/-- 正の整数を倍精度にするのは、正の符号で `|n|` を丸めること。 -/
theorem ofInt_pos {n : Int} (h : 0 < n) :
    Float.Model.ofInt n = Float.Model.pack (round Format.binary64 .positive n.natAbs 0) := by
  simp only [Float.Model.ofInt, UnpackedFloat.ofInt, normalize]
  split
  · rename_i hc; simp [Int.compare_eq_lt] at hc; omega
  · rename_i hc; simp at hc; omega
  · congr; omega

/-- 負の整数を倍精度にするのは、負の符号で `|n|` を丸めること。 -/
theorem ofInt_neg {n : Int} (h : n < 0) :
    Float.Model.ofInt n = Float.Model.pack (round Format.binary64 .negative n.natAbs 0) := by
  simp only [Float.Model.ofInt, UnpackedFloat.ofInt, normalize]
  split
  · congr; omega
  · rename_i hc; simp at hc; omega
  · rename_i hc; simp [Int.compare_eq_gt] at hc; omega

/-- **`|n| < 2^1024 - 2^970` の整数を倍精度にした値は有限**（`ofInt_isFinite` の前提を境目まで広げた形）。 -/
theorem ofInt_isFinite_lim {n : Int} (hn : n.natAbs < floatIntLimit) : (Float.Model.ofInt n).isFinite = true := by
  by_cases h : n.natAbs < 2 ^ 970
  · exact ofInt_isFinite h
  · rcases Int.lt_or_lt_of_ne (show n ≠ 0 by intro h0; subst h0; exact h (Nat.two_pow_pos 970)) with hneg | hpos
    · rw [ofInt_neg hneg]; exact round_big_lt (by omega) hn
    · rw [ofInt_pos hpos]; exact round_big_lt (by omega) hn

/-- **`|n| ≥ 2^1024 - 2^970` の整数を倍精度にした値は、`n` の符号の無限大。** -/
theorem ofInt_big {n : Int} (hn : floatIntLimit ≤ n.natAbs) :
    Float.Model.ofInt n = infOf (if n < 0 then .negative else .positive) := by
  have : n ≠ 0 := by intro h0; subst h0; have := two_pow_970_lt_floatIntLimit; exact absurd hn (by omega)
  rcases Int.lt_or_lt_of_ne this with hneg | hpos
  · rw [ofInt_neg hneg, round_big_ge hn]; simp [hneg]
  · rw [ofInt_pos hpos, round_big_ge hn]; simp [show ¬ n < 0 by omega]

/-- **整数 `n` を倍精度にした値が有限なのは、`|n| < 2^1024 - 2^970` のときちょうど。** -/
theorem ofInt_isFinite_iff {n : Int} : (Float.Model.ofInt n).isFinite = true ↔ n.natAbs < floatIntLimit := by
  refine ⟨fun h => Nat.lt_of_not_le fun hn => ?_, ofInt_isFinite_lim⟩
  rw [ofInt_big hn] at h
  split at h <;> cases h

/-- **整数 `n` を倍精度にした値（`Integer#to_f`）が正の無限大より小さいのは、`n < 2^1024 - 2^970` のときちょうど。** -/
theorem intToFloat_lt_inf_iff {n : Int} : Float.Model.lt (intToFloat n) Float.Model.inf = true ↔ n < floatIntLimit := by
  by_cases hn : n.natAbs < floatIntLimit
  · exact ⟨fun _ => by omega, fun _ => lt_inf_of_isFinite (ofInt_isFinite_lim hn)⟩
  · simp only [intToFloat]
    rw [ofInt_big (by omega)]
    by_cases hneg : n < 0
    · simp only [hneg, ↓reduceIte]; exact ⟨fun _ => by omega, fun _ => rfl⟩
    · simp only [hneg, ↓reduceIte]; exact ⟨fun h => absurd h (by decide), fun _ => by omega⟩

/-! ## 回数の多い終わりのない `step` -/

/-- **ブロックつきの終わりのない Float の `a.step(nil, s) { ... }`（`break` で止める、回数の前提を境目まで広げた形）**:
`float_step_inf_breaks_fin` の、止まるまでの回数 `N` の前提を `2^1024 - 2^970` より小さいこと（`hN`）に広げた形。 -/
theorem float_step_inf_breaks_lim {blk : List Value → St → Outcome Value} {a u : Float.Model} {s : Value} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hs : s.toFloat? = some u) (ha : a.isFinite = true) (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u) (hN : N < floatIntLimit)
    (hstep : ∀ i s', i ≤ N → I i s' →
      (i < N ∧ ∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.error (.brk v), s'') ∧ Q v s''))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.float a) "step" [.nil, s] st = (.ok v, s') ∧ Q v s' :=
  float_step_inf_breaks I Q N hs hinf hz hdir (floatStepSize_stepInfEnd ha hinf hz hdir)
    (fun i hi => intToFloat_lt_inf_iff.2 (by omega)) hstep hbound h0

/-- **Integer の受け手で幅が Float の終わりのない `a.step(nil, s) { ... }`（`break` で止める、前提を境目まで広げた形）**:
`int_float_step_inf_breaks` の、受け手 `a` と止まるまでの回数 `N` の前提を `2^1024 - 2^970` より小さいことに広げた形。 -/
theorem int_float_step_inf_breaks_lim {blk : List Value → St → Outcome Value} {a : Int} {u : Float.Model} {bound : Nat}
    {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (ha : a.natAbs < floatIntLimit) (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u) (hN : N < floatIntLimit)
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
      rw [floatStepSize_stepInfEnd (show b.isFinite = true from ofInt_isFinite_lim ha) hinf hz hdir]
      exact fstepNext_inf hinf hz hdir (intToFloat_lt_inf_iff.2 (by omega)))
    (fun i s' hi hI => (hstep i s' hi hI).imp id (fun ⟨v, s'', h1, hQ⟩ => ⟨_, s'', h1, v, rfl, hQ⟩))
    bound 0 st (by omega) (by omega) h0
  refine ⟨v, s', ?_, hQ⟩
  have hl' : blockLoop blk (fstepNext b (stepInfEnd u) u (floatStepSize b (stepInfEnd u) u false)) 0 bound st =
      (.error (.brk v), s') := hl
  simp only [stepInfEnd] at hl'
  simp [blockSendO, stepMoreO, numStepO, fstepO]
  simp [Value.toFloat?, hz, b, hl', catchBrkO]

/-- 終わりのない Float の `step` の `i` 回目は、`i` が境目より小さければ値 `i * u + a` を渡し、境目からは終わる。 -/
theorem fstepNext_inf_lim {b u : Float.Model} {st : St} (hb : b.isFinite = true) (hinf : u.isInf = false)
    (hz : isZero u = false) (hdir : StepDir u) (i : Nat) :
    fstepNext b (stepInfEnd u) u (floatStepSize b (stepInfEnd u) u false) i st =
      ((List.range floatIntLimit).map (fun j => Value.float (fstepInfVal b u j)))[i]? := by
  rw [floatStepSize_stepInfEnd hb hinf hz hdir]
  by_cases hi : i < floatIntLimit
  · rw [fstepNext_inf hinf hz hdir (intToFloat_lt_inf_iff.2 (by omega))]
    simp [hi]
  · have hlt : Float.Model.lt (intToFloat i) Float.Model.inf = false := by
      cases h : Float.Model.lt (intToFloat i) Float.Model.inf
      · rfl
      · exact absurd (intToFloat_lt_inf_iff.1 h) (by omega)
    simp [fstepNext, floatStepAt, hinf, hz, hlt, hi]

/-- **ブロックが一度も抜けなければ、終わりのない Float の `a.step(nil, s) { ... }` はブロックをちょうど `2^1024 - 2^970` 回呼んで
受け手を返す**: 幅 `s` を倍精度にした `u` が 0 でも無限大でもなく向きが決まっていて、始まり `a` が有限なとき、ブロックが
`i < 2^1024 - 2^970` 回目は値 `i * u + a` を受けて成功して `I` を保てば、呼び出しは受け手 `a` を返し、`I (2^1024 - 2^970)` が成り立つ
（上限は回数より大きいこと）。`i` を倍精度にした値が `2^1024 - 2^970` で正の無限大になり、`ruby_float_step` の `i < n` が偽になる。 -/
theorem float_step_inf_count {blk : List Value → St → Outcome Value} {a u : Float.Model} {s : Value} {bound : Nat}
    {st : St} (I : Nat → St → Prop)
    (hs : s.toFloat? = some u) (ha : a.isFinite = true) (hinf : u.isInf = false) (hz : isZero u = false)
    (hdir : StepDir u)
    (hstep : ∀ i s', i < floatIntLimit → I i s' →
      ∃ v s'', blk [.float (fstepInfVal a u i)] s' = (.ok v, s'') ∧ I (i + 1) s'')
    (hbound : floatIntLimit < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.float a) "step" [.nil, s] st = (.ok (.float a), s') ∧ I floatIntLimit s' := by
  let ys := (List.range floatIntLimit).map (fun j => Value.float (fstepInfVal a u j))
  have hlen : ys.length = floatIntLimit := by simp [ys]
  rcases blockLoop_seq_stops (ys := ys) (fun i s => fstepNext_inf_lim ha hinf hz hdir i) (fun i s => I i s)
      (fun _ _ => False) (fun i hi s hI => .inl (by
        simpa [ys] using hstep i s (by omega) hI)) bound 0 st (by omega) (by omega) h0 with
    ⟨ws, s', hl, hI⟩ | ⟨e, s', -, hF⟩
  · refine ⟨s', ?_, by rw [hlen] at hI; exact hI⟩
    have hl' : blockLoop blk (fstepNext a (stepInfEnd u) u (floatStepSize a (stepInfEnd u) u false)) 0 bound st =
        (.ok ws, s') := hl
    simp only [stepInfEnd] at hl'
    simp [blockSendO, stepMoreO, numStepO, fstepO, hs]
    simp [Value.toFloat?, hz, hl']
  · exact hF.elim

end SpinelSem
