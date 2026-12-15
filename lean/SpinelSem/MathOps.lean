import SpinelSem.FloatPowOps

namespace SpinelSem

/-!
# Math モジュールの関数（docs/decisions/2026-12-15-math-module.md）

CRuby 4.0.4 の `Math.sqrt`・`exp`・`log`・`log2`・`sin`・`cos`・`ldexp`・`frexp`（math.c）は、引数を `rb_num_to_dbl` で
double にしてから C の libm を呼ぶ。Spinel も同じ libm を呼ぶ（lib/spinel_rt.h）。意味論は libm の関数を次のように定める。

- `sqrt`・`ldexp`・`frexp` は IEEE 754 で値が1つに決まる（正しく丸めた値、または丸めの要らない値）。
- `exp`・`log`・`log2`・`sin`・`cos` は、真の値を正しく丸めた（round-to-nearest-even）値。ただし真の値が丸めの境目から
  `margin/64` ULP より近いときは `none`（意味論の対象外）。glibc 2.39 の誤差の上限（ソースのコメント: exp 0.511（fma なしで
  0.513）、log 0.520、log2 0.550、sin・cos 約 0.55）が `1/2 + margin/64` より小さいので、`some` の値は glibc の値と一致する
  （margin は exp 1、log 2、log2・sin・cos 4。`Float#**` の `floatPowC` と同じ考え方。差分テスト harness/math_check.rb で確かめる）。
  `none` になる割合は、真の値が一様に散らばるとして `2 · margin/64`（exp 3%、log 6%、log2・sin・cos 13%）。

真の値は固定小数点の区間で囲む（`ln` と `exp` は `FloatPow` のものを使い、π は Machin の公式、sin・cos は Taylor 級数）。
区間を広げた両端の丸めが同じならその値、区間が境目をまたいだまま十分に狭ければ `none`、どちらでもなければ精度を上げる（Ziv の方法）。
`tan`・`atan`・`hypot`・`cbrt`・`log10` などは glibc の誤差の上限が 0.6 ULP を超えるか、上限の根拠が乱択の試しだけなので入れない。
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

/-- `⌈a / b⌉`（`b > 0`）。 -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-! ## sqrt -/

/-- 正の値 `m · 2^e` の平方根を正しく丸める。`m · 2^e = N · 4^-j`（`N` は 120 ビット以上）にして整数の平方根 `s` を取り、
割り切れなければ `s + 1/2` を丸める（`s` は 60 ビット以上なので、`(s, s+1)` の値はどれも同じ値に丸まる）。 -/
def sqrtPos (m : Nat) (e : Int) : Float.Model :=
  let (m, e) := if e % 2 = 0 then (m, e) else (2 * m, e - 1)
  let j := (122 - Nat.log2 m) / 2
  let N := m * 4 ^ j
  let s := Nat.sqrt N
  let h := (e - 2 * j) / 2
  if s * s = N then roundDyadic s h else roundDyadic (2 * s + 1) (h - 1)

/-- C の `sqrt(x)`（`x ≥ 0` か NaN。負の値は呼ぶ側が DomainError にする）。 -/
def sqrtC (x : Float.Model) : Float.Model :=
  match x.unpack with
  | .finite .positive m e _ => sqrtPos m e
  | .finite .negative .. => Float.Model.nan
  | .infinity .negative => Float.Model.nan
  | _ => x

/-! ## exp -/

/-- 精度 `p` で `exp(sm · 2^e)` を囲む。 -/
def expAt (sm : Int) (e : Int) (p : Nat) : Step :=
  match expEnd p true (shiftFloor sm (e + p)), expEnd p false (shiftCeil sm (e + p)) with
  | .inf, _ => .done Float.Model.inf
  | _, .zero => .done (roundDyadic 0 0)
  | .val A1 E1, .val A2 E2 => decidePos 1 false A1 E1 A2 E2
  | _, _ => .retry

/-- C の `exp(x)`。 -/
def expC (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .notANumber => some x
  | .infinity .positive => some x
  | .infinity .negative => some posZero
  | .zero _ => some (Float.Model.ofNat 1)
  | .finite s m e _ => ziv (expAt (s.apply m) e)

/-! ## log・log2 -/

/-- 精度 `p` で `ln (m · 2^e)` を囲む（`m · 2^e ≠ 1`）。 -/
def logAt (m : Nat) (e : Int) (p : Nat) : Step :=
  let (L, E) := lnFix p m e
  decideFix 2 p (L - E) (L + E)

/-- 精度 `p` で `log2 (m · 2^e) = ln x / ln 2` を囲む（`x` は 2 の累乗でない）。 -/
def log2At (m : Nat) (e : Int) (p : Nat) : Step :=
  let (L, E) := lnFix p m e
  let N := ln2Fix p
  let d := atanhErr p
  let lo := if 0 ≤ L - E then (L - E) * 2 ^ p / (N + d) else (L - E) * 2 ^ p / (N - d)
  let hi := if 0 ≤ L + E then ceilDiv ((L + E) * 2 ^ p) (N - d) else ceilDiv ((L + E) * 2 ^ p) (N + d)
  decideFix 4 p lo hi

/-- 正の有限の値が 1 か。 -/
def isOne (m : Nat) (e : Int) : Bool := absCmpOne m e == .eq

/-- C の `log(x)`（`x ≥ 0`、-0.0 か NaN。負の値は呼ぶ側が DomainError にする）。 -/
def logC (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .notANumber => some x
  | .zero _ => some Float.Model.inf.neg
  | .infinity .positive => some x
  | .finite .positive m e _ => if isOne m e then some posZero else ziv (logAt m e)
  | _ => some Float.Model.nan

/-- `m · 2^e` が 2 の累乗ならその指数。 -/
def pow2Exp? (m : Nat) (e : Int) : Option Int :=
  if m = 2 ^ Nat.log2 m then some (e + Nat.log2 m) else none

/-- C の `log2(x)`。2 の累乗はちょうどの整数。 -/
def log2C (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .notANumber => some x
  | .zero _ => some Float.Model.inf.neg
  | .infinity .positive => some x
  | .finite .positive m e _ =>
    match pow2Exp? m e with
    | some k => some (intToFloat k)
    | none => ziv (log2At m e)
  | _ => some Float.Model.nan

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
