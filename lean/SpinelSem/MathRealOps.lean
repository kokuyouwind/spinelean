import SpinelSem.MathOps
import SpinelSem.MathTrigOps

namespace SpinelSem

/-!
# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・lgamma の真の値

docs/decisions/2026-12-22-math-libm-rest.md。真の値を尺度 `2^-p` の整数の区間 `(lo, hi)` で囲み（`Enc`）、`nearest` が精度を上げながら
（Ziv の方法）正しく丸めた値（round-to-nearest-even）を求める。余白はとらない。glibc の計算の結果と比べるのは `MathLibmOps.lean`。
区間の幅は級数の打ち切りと切り捨ての誤差を大きめに見積もったもので、証明はしていない（BigMath・mpmath の値と差分テストで確かめる）。
-/

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open FloatPow

namespace MathReal

/-- 精度 `p` ごとの、真の値を囲む区間（尺度 `2^-p`）。 -/
abbrev Enc := Nat → Int × Int

/-- 符号つきの `n · 2^-p` を binary64 に丸める。 -/
def roundFix (p : Nat) (n : Int) : Float.Model :=
  if n < 0 then -(roundDyadic n.natAbs (-(p : Int))) else roundDyadic n.toNat (-(p : Int))

/-- 真の値を正しく丸めた値。区間が 0 をまたぐか、両端の丸めが違えば精度を上げる（`none` は 4096 桁でも決まらないとき）。 -/
def nearest (enc : Enc) : Option Float.Model :=
  [128, 256, 512, 1024, 2048, 4096].findSome? fun p =>
    let (lo, hi) := enc p
    let r := roundFix p lo
    if (0 < lo ∨ hi < 0) ∧ roundFix p hi = r then some r else none

/-- 誤差が `1/2 + margin/64` ULP 以下の実装が返しうる値の両端（区間が 1/256 ULP より狭くなるまで精度を上げる）。 -/
def within (margin : Nat) (enc : Enc) : List Float.Model :=
  ([128, 256, 512, 1024, 2048, 4096].findSome? fun p =>
    let (lo, hi) := enc p
    let u := ulpExp (roundFix p lo) - 6 + p
    if 2 ≤ u ∧ hi - lo < 2 ^ (u - 2).toNat then
      let d : Int := margin * 2 ^ u.toNat
      let a := roundFix p (lo - d)
      let b := roundFix p (hi + d)
      some (if a = b then [a] else [a, b])
    else none).getD []

/-- 有限の値 `s · m · 2^e` を尺度 `2^-p` で囲む。 -/
def fixOf (sm : Int) (e : Int) (p : Nat) : Int × Int := (shiftFloor sm (e + p), shiftCeil sm (e + p))

/-- `exp(T · 2^-p)`（`T ∈ [t.1, t.2]`）。`expEnd`（FloatPowOps.lean）と同じ分け方で、あふれの打ち切りをしない。 -/
def expI (p : Nat) (t : Int × Int) : Int × Int :=
  let ln2 := ln2Fix p
  let err : Int := 2 * (expTerms p : Int) + 2
  let part (lower : Bool) (T : Int) : Int :=
    let k := (T + ln2 / 2) / ln2
    let slack := k.natAbs * atanhErr p
    let R := if lower then T - k * ln2 - slack else T - k * ln2 + slack
    let S := expLoop p R (expTerms p) (2 ^ p) 1 (2 ^ p)
    if lower then shiftFloor (S - err) k else shiftCeil (S + err) k
  (max 0 (part true t.1), part false t.2)

/-- `ln(m · 2^e)`。 -/
def lnI (p : Nat) (m : Nat) (e : Int) : Int × Int :=
  let (L, E) := lnFix p m e
  (L - E, L + E)

/-- `ln` を正の区間 `[a, b]`（尺度 `2^-q`）で。 -/
def lnOfI (p q : Nat) (t : Int × Int) : Int × Int := ((lnI p t.1.toNat (-(q : Int))).1, (lnI p t.2.toNat (-(q : Int))).2)

/-- 引数 `sm · 2^e` を `[-cap, cap]` に切り詰めた尺度 `2^-p` の区間（切り詰めた先では丸めた値が変わらない関数だけに使う）。 -/
def clampFix (cap : Nat) (sm : Int) (e : Int) (p : Nat) : Int × Int :=
  let c : Int := cap * 2 ^ p
  let te := e + Nat.log2 sm.natAbs
  if 64 < te then (if sm < 0 then (-c, -c) else (c, c))
  else
    let (a, b) := fixOf sm e p
    (max (-c) (min c a), max (-c) (min c b))

/-! ## 指数関数の仲間 -/

def expm1I (sm : Int) (e : Int) : Enc := fun p =>
  let (a, b) := expI p (clampFix 1000 sm e p)
  (a - 2 ^ p, b - 2 ^ p)

/-- `(exp x ± exp (-x)) / 2`（`x = m · 2^e > 0`）。 -/
def hypI (plus : Bool) (m : Nat) (e : Int) : Enc := fun p =>
  let (a, b) := expI p (clampFix 1000 m e p)
  let big : Int := 2 ^ (2 * p)
  let ia := big / b
  let ib := big / a + 1
  if plus then ((a + ia) / 2, (b + ib) / 2 + 1) else ((a - ib) / 2, (b - ia) / 2 + 1)

/-- `tanh x = (E - 1) / (E + 1)`（`E = exp (2x)`、`x = m · 2^e > 0`）。 -/
def tanhI (m : Nat) (e : Int) : Enc := fun p =>
  let (a, b) := expI p (clampFix 1000 m (e + 1) p)
  let one : Int := 2 ^ p
  ((a - one) * one / (a + one), (b - one) * one / (b + one) + 1)

/-! ## 対数の仲間 -/

def log10I (m : Nat) (e : Int) : Enc := fun p =>
  let (a, b) := lnI p m e
  let (c, d) := lnI p 10 0
  let one : Int := 2 ^ p
  (if 0 ≤ a then a * one / d else a * one / c, if 0 ≤ b then b * one / c + 1 else b * one / d + 1)

/-- `1 + sm · 2^e`（正）の仮数と指数。 -/
def onePlus (sm : Int) (e : Int) : Nat × Int :=
  if 0 ≤ e then ((1 + sm * 2 ^ e.toNat).toNat, 0) else ((2 ^ (-e).toNat + sm).toNat, e)

/-- `ln(1 + x)`（`x = sm · 2^e > -1`）。 -/
def log1pI (sm : Int) (e : Int) : Enc := fun p =>
  let (m, e') := onePlus sm e
  lnI p m e'

/-- `ln(x + √(x² ± 1))`（`x = m · 2^e > 0`。`plus` でなければ `x > 1`）。平方根は尺度 `2^-q` で `⌊⌋` と `⌊⌋ + 1`。 -/
def arcHypI (plus : Bool) (m : Nat) (e : Int) : Enc := fun p =>
  let q : Nat := p + (-e).toNat
  let X : Int := shiftFloor m (e + q)
  let one : Int := 2 ^ q
  let r : Int := MathOps.isqrt (if plus then X * X + one * one else X * X - one * one).toNat
  lnOfI p q (X + r, X + r + 1)

/-- `atanh x = (ln(1 + x) - ln(1 - x)) / 2`（`0 < x = m · 2^e < 1`）。 -/
def atanhI (m : Nat) (e : Int) : Enc := fun p =>
  let (a, b) := log1pI m e p
  let (c, d) := log1pI (-m) e p
  ((a - d) / 2, (b - c) / 2 + 1)

/-! ## 立方根 -/

/-- `⌊∛n⌋` のニュートン法（∛n 以上の値から始める）。 -/
def icbrtGo : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x =>
    let y := (2 * x + n / (x * x)) / 3
    if y < x then icbrtGo f n y else x

def icbrt (n : Nat) : Nat := if n = 0 then 0 else icbrtGo 200 n (2 ^ (Nat.log2 n / 3 + 1))

/-- `∛(m · 2^e)`。割り切れれば幅 0。 -/
def cbrtI (m : Nat) (e : Int) : Enc := fun p =>
  let s := e + 3 * p
  let n := (shiftFloor m s).toNat
  let c := icbrt n
  if c * c * c = n ∧ 0 ≤ s then (c, c) else (c, c + 1)

/-! ## erf・erfc -/

/-- `Σ (-1)^n x^(2n+1) / (n! (2n+1))` を足す（`T` は `x^(2n+1) / n!`、`X2` は `x²`、どちらも尺度 `2^-P`）。 -/
def erfLoop (P : Nat) (X2 : Int) : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | k + 1, T, n, acc =>
    if T = 0 then acc
    else
      let t := T / ((2 * n + 1 : Nat) : Int)
      erfLoop P X2 k ((T * X2) >>> P / ((n + 1 : Nat) : Int)) (n + 1) (if n % 2 = 0 then acc + t else acc - t)

/-- `erf x`（`x = m · 2^e > 0`。30 で切り詰める）。級数の途中の項は `e^(x²)` まで大きくなるので、`2x²` 桁の余裕をとる。 -/
def erfI (m : Nat) (e : Int) : Enc := fun p =>
  let (x0, _) := clampFix 30 m e 8
  let xi : Nat := (x0 >>> 8).toNat + 1
  let g : Nat := 2 * xi * xi + 32 + Nat.log2 (p + 1)
  let P := p + g
  let (X, _) := clampFix 30 m e P
  let S := erfLoop P ((X * X) >>> P) (2 * P + 8 * xi * xi) X 0 0
  -- 2/√π = 2^P · 2 / √(π · 2^(2P))
  let rp : Int := MathOps.isqrt (MathFn.piFix (2 * P)).toNat
  let v := (2 * S * 2 ^ P / rp) >>> g
  (v - 4, v + 4)

def erfcI (neg : Bool) (m : Nat) (e : Int) : Enc := fun p =>
  let (a, b) := erfI m e p
  let one : Int := 2 ^ p
  if neg then (one + a, one + b) else (one - b, one - a)

/-! ## lgamma -/

/-- 正接数 `T_1, …, T_n`（Brent・Harvey の漸化式）。`B_2k = (-1)^(k-1) · 2k · T_k / (4^k (4^k - 1))`。 -/
def tangentPass (k : Nat) : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | j, prev, t :: ts =>
    let v := (j - k) * prev + (j - k + 2) * t
    v :: tangentPass k (j + 1) v ts

def tangentGo : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | k, fuel, t :: ts =>
    match fuel with
    | 0 => t :: ts
    | fuel + 1 =>
      match tangentPass k k 0 (t :: ts) with
      | [] => []
      | v :: vs => v :: tangentGo (k + 1) fuel vs

/-- `(1, 1, 2, 6, …)` を最初の列にして、`k = 2, 3, …` の段を順に重ねる。 -/
def tangents (n : Nat) : List Nat :=
  let init := (List.range n).foldl (fun (acc : List Nat × Nat) i => ((acc.2 * max 1 i) :: acc.1, acc.2 * max 1 i)) ([], 1)
  match init.1.reverse with
  | [] => []
  | t :: ts => t :: tangentGo 2 n ts

/-- Stirling の級数 `Σ B_2k / (2k (2k-1) z^(2k-1))` を足す（`w = 1/z`・`w2 = 1/z²`、尺度 `2^-p`、`pw = w^(2k-1)`）。 -/
def stirlingSum (p : Nat) (w2 : Int) : Nat → Int → List Nat → Int → Int
  | _, _, [], acc => acc
  | k, pw, t :: ts, acc =>
    let q : Nat := 4 ^ k
    let c := pw * (t : Int) / (((2 * k - 1) * q * (q - 1) : Nat) : Int)
    stirlingSum p w2 (k + 1) ((pw * w2) >>> p) ts (if k % 2 = 1 then acc + c else acc - c)

/-- `ln Γ(x)`（`x = m · 2^e > 0`）。`z = x + n` が `p/4 + 8` 以上になるまで `Γ(x + 1) = x Γ(x)` でずらし、Stirling の公式を使う。 -/
def lgammaI (m : Nat) (e : Int) : Enc := fun p =>
  let (m, e) := if 0 ≤ e then (m * 2 ^ e.toNat, (0 : Int)) else (m, e)
  let u : Nat := 2 ^ (-e).toNat
  let n : Nat := p / 4 + 8 - m / u
  let prod := (List.range n).foldl (fun acc i => acc * (m + i * u)) 1
  let z := m + n * u
  let (a, b) := lnI p z e
  let mul (x : Int) := shiftFloor ((2 * (z : Int) - u) * x) (e - 1)
  let w : Int := (2 ^ p * u / z : Nat)
  let K := p / 4 + 4
  let s := stirlingSum p ((w * w) >>> p) 1 w (tangents K) 0
  let l2pi := (lnFix p (MathFn.piFix p).toNat (1 - (p : Int))).1
  let (c, d) := if n = 0 then (0, 0) else lnI p prod (e * n)
  let zf := shiftFloor z (e + p)
  let err : Int := 8 * K + 16 + atanhErr p + MathFn.piErr p
  (mul a - zf - 1 + l2pi / 2 + s - d - err, mul b + 1 - zf + l2pi / 2 + s - c + err)

end MathReal

end SpinelSem
