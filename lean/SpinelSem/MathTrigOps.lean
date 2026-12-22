import SpinelSem.FloatPowOps

namespace SpinelSem

/-!
# Math の sin・cos と frexp（docs/decisions/2026-12-15-math-module.md）

`Math.sqrt`・`exp`・`log`・`log2` の値は `MathOps.lean`（docs/decisions/2026-12-15-math-functions.md）。ここではその続きの
`sin`・`cos` と `frexp` を定める。CRuby 4.0.4 と Spinel はどちらも C の libm（この環境では glibc 2.39）を呼ぶ。

- `frexp` は IEEE 754 で値が1つに決まる。
- `sin`・`cos` は、真の値を正しく丸めた（round-to-nearest-even）値。ただし真の値が丸めの境目から 4/64 ULP より近いときは
  `none`（意味論の対象外）。glibc 2.39 の sin・cos の誤差の上限（sysdeps/ieee754/dbl-64/s_sin.c の注記で約 0.55 ULP、経路ごとの
  最大は 0.548）が 1/2 + 4/64 より小さいので、`some` の値は glibc の値と一致する（差分テスト harness/math_more_check.rb）。
  `none` になる割合は、真の値が一様に散らばるとして約 13%。

真の値は固定小数点の区間で囲む。π は Machin の公式、sin・cos は `x = k · π/2 + r` に分けた Taylor 級数。区間を広げた両端の丸めが
同じならその値、区間が境目をまたいだまま十分に狭ければ `none`、どちらでもなければ精度を上げる（Ziv の方法）。
`hypot`・`atan2` は `FloatRatOps.lean`、`tan`・`atan`・`asin`・`acos` は `MathInvTrigOps.lean`。`cbrt`・`log10`・双曲線関数などは glibc の
誤差の上限が 0.6 ULP を超えるので、余白ではなく別の決め方をする（`MathLibmOps.lean`）。
-/
open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open FloatPow

namespace MathFn

/-- 正の値の区間 `[A1 · 2^E1, A2 · 2^E2]` を `margin/64` ULP ずつ広げた両端の丸めが同じならその値（`neg` なら符号を変える）。 -/
def decidePos (margin : Nat) (neg : Bool) (A1 : Nat) (E1 : Int) (A2 : Nat) (E2 : Int) : Step :=
  let r := roundDyadic A1 E1
  let u := ulpExp r - 6
  if roundShifted A1 E1 (-(margin : Int)) u = r ∧ roundShifted A2 E2 margin u = r then .done (if neg then r.neg else r)
  else
    let c := min E1 E2
    if ((A2 * 2 ^ (E2 - c).toNat : Nat) : Int) - ((A1 * 2 ^ (E1 - c).toNat : Nat) : Int) < 2 ^ (u - 2 - c).toNat ∧ c ≤ u - 2
    then .near else .retry

/-- 真の値が区間 `[lo · 2^-P, hi · 2^-P]`（0 を含まない）にあるときの判定。0 をまたげば精度を上げる。 -/
def decideFix (margin : Nat) (P : Nat) (lo hi : Int) : Step :=
  if 0 < lo then decidePos margin false lo.toNat (-(P : Int)) hi.toNat (-(P : Int))
  else if hi < 0 then decidePos margin true (-hi).toNat (-(P : Int)) (-lo).toNat (-(P : Int))
  else .retry

/-- 精度を 128 桁から 2 倍ずつ 4096 桁まで上げる。 -/
def ziv (step : Nat → Step) : Option Float.Model :=
  go [128, 256, 512, 1024, 2048, 4096]
where
  go : List Nat → Option Float.Model
    | [] => none
    | p :: ps =>
      match step p with
      | .done r => some r
      | .near => none
      | .retry => go ps

/-! ## sin・cos -/

/-- `atan(1/n)` を尺度 `2^-P` で（`n ≥ 2`）。交代級数を `k` 項。誤差は `2 · 項の数 + 2` 単位以下。 -/
def atanInvLoop (n2 : Int) : Nat → Int → Nat → Bool → Int → Int
  | 0, _, _, _, acc => acc
  | k + 1, pw, i, neg, acc =>
    if pw = 0 then acc
    else
      let t := pw / ((2 * i + 1 : Nat) : Int)
      atanInvLoop n2 k (pw / n2) (i + 1) (!neg) (if neg then acc - t else acc + t)

def atanInv (P : Nat) (n : Nat) : Int := atanInvLoop ((n * n : Nat) : Int) (P + 2) ((2 ^ P / n : Nat) : Int) 0 false 0

/-- `π`（Machin の公式 `16 atan(1/5) - 4 atan(1/239)`）を尺度 `2^-P` で。誤差は `piErr P` 単位以下。 -/
def piFix (P : Nat) : Int := 16 * atanInv P 5 - 4 * atanInv P 239

def piErr (P : Nat) : Int := 20 * (2 * (P + 2 : Nat) + 4)

/-- `sin r`（`neg` が false）か `cos r`（`|r| < 1`、尺度 `2^-P`）の Taylor 級数。`term` は今の項、`i` は次の項の分母の段。 -/
def trigLoop (P : Nat) (R : Int) : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | k + 1, term, i, acc =>
    if term = 0 then acc
    else
      let t := -(term * R / (2 ^ P : Nat) * R / ((i * (i + 1) * 2 ^ P : Nat) : Int))
      trigLoop P R k t (i + 2) (acc + t)

/-- 級数の打ち切りと切り捨ての誤差（単位）。 -/
def trigErr (P : Nat) : Int := 4 * (P + 2 : Nat) + 8

def sinFix (P : Nat) (R : Int) : Int := trigLoop P R (P + 2) R 2 R
def cosFix (P : Nat) (R : Int) : Int := trigLoop P R (P + 2) (2 ^ P : Nat) 1 (2 ^ P : Nat)

/-- 精度 `p` で `sin x`（`cos` なら `cosine`）を囲む（`x = sm · 2^e`、0 でない有限の値）。`x = k · π/2 + r`（`|r| ≲ π/4`）に
分けて、`k mod 4` で `± sin r`・`± cos r` を選ぶ。作業の精度 `P` は `|x|` の桁の分だけ足す（`k · π/2` の誤差と、小さな `x` の
相対精度のため）。 -/
def trigAt (cosine : Bool) (sm : Int) (e : Int) (p : Nat) : Step :=
  let W : Int := (Nat.log2 sm.natAbs : Int) + 1 + e
  let P : Nat := p + W.natAbs + 16
  let X : Int := sm * 2 ^ (e + P).toNat
  let H := piFix (P + 1) / 4
  let eH := piErr (P + 1) / 4 + 1
  let k := (2 * X + H) / (2 * H)
  let R := X - k * H
  let eR := k.natAbs * eH
  let q := (k + (if cosine then 1 else 0)) % 4
  let (V, sgn) := if q % 2 = 0 then (sinFix P R, q == 0) else (cosFix P R, q == 1)
  let err := eR + trigErr P
  let (lo, hi) := if sgn then (V - err, V + err) else (-V - err, -V + err)
  decideFix 4 P lo hi

/-- C の `sin(x)`。 -/
def sinC (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .zero _ => some x
  | .finite s m e _ => ziv (trigAt false (s.apply m) e)
  | _ => some Float.Model.nan

/-- C の `cos(x)`。 -/
def cosC (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .zero _ => some (Float.Model.ofNat 1)
  | .finite s m e _ => ziv (trigAt true (s.apply m) e)
  | _ => some Float.Model.nan

/-! ## frexp -/

/-- C の `frexp(x)` の仮数（`[0.5, 1)`。0・無限大・NaN はそのまま）。 -/
def frexpMant (x : Float.Model) : Float.Model :=
  match x.unpack with
  | .finite s m e _ => ofSignedMant s (s.apply m) (e - frexpExp m e)
  | _ => x

/-- C の `frexp(x)` の指数（0・無限大・NaN は 0。glibc）。 -/
def frexpExpC (x : Float.Model) : Int :=
  match x.unpack with
  | .finite _ m e _ => frexpExp m e
  | _ => 0

end MathFn

end SpinelSem
