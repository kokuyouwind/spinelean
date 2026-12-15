import SpinelSem.FloatOps

namespace SpinelSem

/-!
# Float の累乗（C の `pow`。docs/decisions/2026-12-15-float-pow.md）

CRuby の `Float#**`・`Integer#**`（Float の指数）と Spinel の `sp_float_pow` は、どちらも C の `pow(x, y)` を呼ぶ。
`pow` は正しく丸めるとは決まっていない（glibc 2.39 の `pow` は誤差 0.54 ULP 以下。実際に、真の値が丸めの境目のすぐ近くにあると
正しく丸めた値と 1 ULP ずれる）。そこで意味論は `pow` を次のように定める（`floatPowC`）。

- C99 の付録 F.9.4.4 の特別な値（0・無限大・NaN・1 など）はその決まりの値。
- ほかは、真の値 `x^y` を正しく丸めた（round-to-nearest-even）値。ただし真の値が丸めの境目から 3/64 ULP より近いときは
  `none`（意味論の対象外）。誤差 0.54 ULP 以下の `pow` は、境目から 0.04 ULP より遠い値をかならず正しく丸めるので、
  `some` の値は glibc の `pow` と一致する（差分テスト harness/float_pow_check.rb で確かめる）。

真の値は `exp(y · ln x)` を精度 `p` 桁の固定小数点の区間で囲んで求める（`lnFix`・`expEnd`）。区間を 3/64 ULP 広げた両端の
丸めが同じならその値、区間が境目をまたいだまま十分に狭ければ `none`、どちらでもなければ精度を上げる（Ziv の方法。`powZiv`）。
-/
open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

namespace FloatPow

/-- `⌊n · 2^s⌋`。 -/
def shiftFloor (n : Int) (s : Int) : Int :=
  if 0 ≤ s then n * 2 ^ s.toNat else n / (2 ^ (-s).toNat : Nat)

/-- `⌈n · 2^s⌉`。 -/
def shiftCeil (n : Int) (s : Int) : Int := -shiftFloor (-n) s

/-- `atanh(num/den)` の級数 `Σ u^(2i+1)/(2i+1)` を `k` 項、尺度 `2^-p` で足す（`pw` は `u^(2i+1)` の近似）。 -/
def atanhLoop (num2 den2 : Int) : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | k + 1, pw, i, acc => atanhLoop num2 den2 k (pw * num2 / den2) (i + 1) (acc + pw / ((2 * i + 1 : Nat) : Int))

/-- 級数の項の数（`u ≤ 1/3` なら打ち切りの誤差は 1 単位より小さい）。 -/
def terms (p : Nat) : Nat := p / 3 + 2

/-- `2 · atanh(num/den)`（`0 ≤ num < den`、`num/den ≤ 1/3`）を尺度 `2^-p` で。誤差は `atanhErr p` 単位以下
（項ごとの切り捨てが 3 単位以下、打ち切りが 1 単位以下）。 -/
def atanh2 (p : Nat) (num den : Nat) : Int :=
  2 * atanhLoop (num * num : Nat) (den * den : Nat) (terms p) ((num * 2 ^ p / den : Nat) : Int) 0 0

def atanhErr (p : Nat) : Int := 6 * (terms p : Int) + 4

/-- `ln 2 = 2 · atanh(1/3)`。 -/
def ln2Fix (p : Nat) : Int := atanh2 p 1 3

/-- `ln (m · 2^e)`（`m > 0`）を尺度 `2^-p` で: `(L, E)` で真の値は `[L - E, L + E]`。
`m = r · 2^b`（`1 ≤ r < 2`）として `ln r = 2 · atanh((r - 1)/(r + 1))`（`(r-1)/(r+1) < 1/3`）。 -/
def lnFix (p : Nat) (m : Nat) (e : Int) : Int × Int :=
  let b := Nat.log2 m
  let k : Int := e + b
  let L := atanh2 p (m - 2 ^ b) (m + 2 ^ b) + k * ln2Fix p
  (L, atanhErr p * (1 + k.natAbs))

/-- `exp` の級数 `Σ r^i/i!` を `k` 項、尺度 `2^-p` で足す（`R` は `r · 2^p`）。 -/
def expLoop (p : Nat) (R : Int) : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | k + 1, term, i, acc =>
    let t := term * R / ((i * 2 ^ p : Nat) : Int)
    expLoop p R k t (i + 1) (acc + t)

/-- `exp` の項の数（`|r| ≤ 1/2` なら打ち切りの誤差は 1 単位より小さい）。誤差は `2 · 項の数 + 2` 単位以下。 -/
def expTerms (p : Nat) : Nat := p / 2 + 4

/-- 区間の端: 正の値 `A · 2^E`、あふれて無限大に丸まる値、0 に丸まる値。 -/
inductive Bound where
  | val (A : Nat) (E : Int)
  | inf
  | zero

/-- `exp(T · 2^-p)` の下の端（`lower`）か上の端。`T · 2^-p - k · ln 2 = r`（`|r| ≲ 0.35`）に分けて `exp r · 2^k`。
`ln 2` の誤差は `|k|` 倍になって `r` の区間に入る。`e^711` はかならず無限大に、`e^-750` はかならず 0 に丸まる
（どちらも丸めの境目から 3/64 ULP より遠い）。 -/
def expEnd (p : Nat) (lower : Bool) (T : Int) : Bound :=
  if 711 * 2 ^ p < T then .inf
  else if T < -750 * 2 ^ p then .zero
  else
    let ln2 := ln2Fix p
    let k := (T + ln2 / 2) / ln2
    let slack := k.natAbs * atanhErr p
    let R := if lower then T - k * ln2 - slack else T - k * ln2 + slack
    let S := expLoop p R (expTerms p) (2 ^ p) 1 (2 ^ p)
    let err : Int := 2 * (expTerms p : Int) + 2
    .val (if lower then S - err else S + err).toNat (k - p)

/-- 有限の正の値 `A · 2^E` を binary64 に丸める（あふれれば無限大、小さすぎれば 0）。 -/
def roundDyadic (A : Nat) (E : Int) : Float.Model :=
  Float.Model.pack <|
    if A = 0 then .zero .positive
    else
      let te := E + Nat.log2 A
      if 1025 < te then .infinity .positive
      else if te < -1077 then .zero .positive
      else UnpackedFloat.round .binary64 .positive A E

/-- 丸めた値 `r` の ULP の指数（0 は最小の非正規化数、無限大は最大の有限の値の ULP）。 -/
def ulpExp (r : Float.Model) : Int :=
  match r.unpack with
  | .finite _ _ e _ => e
  | .infinity _ => 971
  | _ => -1074

/-- `A · 2^E + d · 2^D`（負なら 0）を丸める。 -/
def roundShifted (A : Nat) (E : Int) (d : Int) (D : Int) : Float.Model :=
  let c := min E D
  roundDyadic (A * 2 ^ (E - c).toNat + d * 2 ^ (D - c).toNat : Int).toNat c

/-- 精度 `p` での判定。 -/
inductive Step where
  | done (r : Float.Model)
  | near
  | retry

/-- 精度 `p` で `(m · 2^e)^(ym · 2^ye)` を囲む（`m · 2^e ≠ 1`、`ym ≠ 0`）。 -/
def powAt (p : Nat) (m : Nat) (e : Int) (ym : Int) (ye : Int) : Step :=
  let (L, E) := lnFix p m e
  let t1 := ym * (L - E)
  let t2 := ym * (L + E)
  let (tlo, thi) := if 0 < ym then (t1, t2) else (t2, t1)
  -- t の端は `tlo · 2^(ye - p)`。尺度 `2^-p` に直す
  match expEnd p true (shiftFloor tlo ye), expEnd p false (shiftCeil thi ye) with
  | .inf, _ => .done Float.Model.inf
  | _, .zero => .done (roundDyadic 0 0)
  | .val A1 E1, .val A2 E2 =>
    let r := roundDyadic A1 E1
    -- 区間を 3/64 ULP ずつ広げる
    let u := ulpExp r - 6
    if roundShifted A1 E1 (-3) u = r ∧ roundShifted A2 E2 3 u = r then .done r
    else
      -- 区間の幅が 1/256 ULP より狭いのに決まらなければ、境目の近く
      let c := min E1 E2
      if ((A2 * 2 ^ (E2 - c).toNat : Nat) : Int) - ((A1 * 2 ^ (E1 - c).toNat : Nat) : Int) < 2 ^ (u - 2 - c).toNat ∧ c ≤ u - 2
      then .near else .retry
  | _, _ => .retry

/-- 精度を 128 桁から 2 倍ずつ 4096 桁まで上げる。 -/
def powZiv (m : Nat) (e : Int) (ym : Int) (ye : Int) : Option Float.Model :=
  go [128, 256, 512, 1024, 2048, 4096]
where
  go : List Nat → Option Float.Model
    | [] => none
    | p :: ps =>
      match powAt p m e ym ye with
      | .done r => some r
      | .near => none
      | .retry => go ps

/-- 指数 `ym · 2^ye` が整数ならその値。 -/
def intValue? (ym : Int) (ye : Int) : Option Int :=
  if 0 ≤ ye then some (ym * 2 ^ ye.toNat)
  else if ym % (2 ^ (-ye).toNat : Nat) = 0 then some (ym / (2 ^ (-ye).toNat : Nat)) else none

end FloatPow

open FloatPow

/-- 有限の値 `s · m · 2^e` の絶対値と 1 の比較。 -/
def absCmpOne (m : Nat) (e : Int) : Ordering := cmpIntFinite 1 m e |>.swap

/-- 指数 `y` の分類: 奇数の整数か、整数か。 -/
def floatIsInt (y : Float.Model) : Bool :=
  match y.unpack with
  | .zero _ => true
  | .finite _ m e _ => (intValue? m e).isSome
  | _ => false

def floatIsOddInt (y : Float.Model) : Bool :=
  match y.unpack with
  | .finite _ m e _ => match intValue? m e with | some n => n % 2 = 1 | none => false
  | _ => false

def unpackedNeg : UnpackedFloat → Bool
  | .infinity .negative | .zero .negative | .finite .negative .. => true
  | _ => false

/-- C の `pow(x, y)`（C99 付録 F.9.4.4 の特別な値と、正しく丸めた `x^y`）。`none` は丸めが決まらなかったとき。 -/
def floatPowC (x y : Float.Model) : Option Float.Model :=
  let one := Float.Model.ofNat 1
  let pk := fun (u : UnpackedFloat) => some (Float.Model.pack u)
  let sgn := fun (neg : Bool) => if neg then Sign.negative else Sign.positive
  let yNeg := unpackedNeg y.unpack
  let odd := floatIsOddInt y
  match x.unpack, y.unpack with
  | _, .zero _ => some one
  | .finite .positive m e _, _ =>
    if absCmpOne m e = .eq then some one
    else match y.unpack with
      | .notANumber => some Float.Model.nan
      | .infinity s => pk (if (absCmpOne m e = .lt) = (s = .positive) then .zero .positive else .infinity .positive)
      | .finite ys ym ye _ => powZiv m e (ys.apply ym) ye
      | .zero _ => some one
  | .notANumber, _ | _, .notANumber => some Float.Model.nan
  | .zero sx, _ =>
    if yNeg then pk (.infinity (if odd then sx else .positive)) else pk (.zero (if odd then sx else .positive))
  | .infinity sx, _ =>
    let neg := sx = .negative ∧ odd
    if yNeg then pk (.zero (sgn neg)) else pk (.infinity (sgn neg))
  | .finite .negative m e _, .infinity s =>
    match absCmpOne m e with
    | .eq => some one
    | o => pk (if (o = .lt) = (s = .positive) then .zero .positive else .infinity .positive)
  | .finite .negative m e _, .finite ys ym ye _ =>
    if !floatIsInt y then some Float.Model.nan
    else if absCmpOne m e = .eq then some (if odd then Float.Model.ofInt (-1) else one)
    else (powZiv m e (ys.apply ym) ye).map fun r => if odd then r.neg else r

end SpinelSem
