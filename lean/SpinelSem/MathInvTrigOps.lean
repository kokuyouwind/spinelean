import SpinelSem.FloatRatOps
import SpinelSem.MathTrigOps

namespace SpinelSem

/-!
# Math の tan・asin・acos（docs/decisions/2026-12-21-math-tan-atan-asin-acos.md）

`Math.atan2`・`hypot`（`FloatRatOps.lean`）と同じく、真の値を正しく丸めた値とし、真の値が丸めの境目から 1/8 ULP より近いときは
意味論の対象外（`none`）にする。glibc 2.39 の誤差を BigMath（50 桁）と比べて 2 万点ずつ測った最大は tan 0.523・atan 0.506・
asin 0.504・acos 0.504 ULP で、1/2 + 1/8 より小さい（glibc が遅い経路を外したときの上限は tan 0.62 なので、余白は 1/16 ではなく 1/8）。`atan(x)` は `atan2(x, 1)` と同じ値なので `FloatRat.atan2Nz` を使う
（特別な値は `Eval.lean` の `mathInvTrig`）。

- `tan` は `MathTrigOps.lean` の sin・cos と同じく `x = k · π/2 + r` に分け、`k` が偶数なら `sin r / cos r`、奇数なら
  `-cos r / sin r` を区間の割り算で囲む。分母の区間が 0 をまたげば精度を上げる（Ziv の方法）
- `asin`・`acos`（`0 < |x| < 1`、`x = m · 2^-k`）は `asin x = atan2(m, √(4^k - m²))`・`acos x = atan2(√(4^k - m²), m)`。
  平方根は `2^q` 倍して整数の `⌊⌋` と `⌊⌋ + 1` で挟み、`atan2` の区間（`FloatRat.atan2Mag`）を両方の端で求めて合わせる
-/

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open FloatPow

namespace MathInv

/-- 区間 `[N ± err] / [D ± err]`（尺度 `2^-P`）の丸め。どちらかの区間が 0 をまたげば精度を上げる。 -/
def divAt (P : Nat) (N D err : Int) : Step :=
  let an : Int := N.natAbs
  let ad : Int := D.natAbs
  if an ≤ err ∨ ad ≤ err then .retry
  else
    let big : Int := (2 ^ P : Nat)
    let lo := (an - err) * big / (ad + err)
    let hi := (an + err) * big / (ad - err) + 1
    if lo ≤ 0 then .retry
    else MathFn.decidePos 8 ((N < 0) != (D < 0)) lo.toNat (-(P : Int)) hi.toNat (-(P : Int))

/-- 精度 `p` で `tan x` を囲む（`x = sm · 2^e`、0 でない有限の値）。分け方は `MathFn.trigAt` と同じ。 -/
def tanAt (sm : Int) (e : Int) (p : Nat) : Step :=
  let W : Int := (Nat.log2 sm.natAbs : Int) + 1 + e
  let P : Nat := p + W.natAbs + 16
  let X : Int := sm * 2 ^ (e + P).toNat
  let H := MathFn.piFix (P + 1) / 4
  let eH := MathFn.piErr (P + 1) / 4 + 1
  let k := (2 * X + H) / (2 * H)
  let R := X - k * H
  let err := k.natAbs * eH + MathFn.trigErr P
  let S := MathFn.sinFix P R
  let C := MathFn.cosFix P R
  if k % 2 = 0 then divAt P S C err else divAt P (-C) S err

/-- C の `tan(x)`。 -/
def tanC (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .zero _ => some x
  | .finite s m e _ => MathFn.ziv (tanAt (s.apply m) e)
  | _ => some Float.Model.nan

/-- `|atan2|` の区間を、分母か分子が `[s, s + 1]` のどちらの端でも囲むように合わせる。 -/
def hull (a b : FloatRat.Fx) : Int × Int := (min (a.v - a.e) (b.v - b.e), max (a.v + a.e) (b.v + b.e))

/-- `0 < m · 2^e < 1` の `asin`（`asin = true`）か `acos`（`neg` なら `-m · 2^e` の acos）を精度 `p` で囲む。 -/
def invAt (asin : Bool) (neg : Bool) (m : Nat) (e : Int) (p : Nat) : Step :=
  let k : Nat := (-e).toNat
  let q : Nat := p + 8
  let s : Nat := MathOps.isqrt ((4 ^ k - m * m) * 4 ^ q)
  let Y : Nat := m * 2 ^ q
  let (lo, hi) :=
    if asin then hull (FloatRat.atan2Mag p Y 0 s 0 false) (FloatRat.atan2Mag p Y 0 (s + 1) 0 false)
    else hull (FloatRat.atan2Mag p s 0 Y 0 neg) (FloatRat.atan2Mag p (s + 1) 0 Y 0 neg)
  FloatRat.decide8 p lo hi

/-- C の `asin(x)`（`0 < |x| < 1`。ほかは呼び出し側）。 -/
def asinLt (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .finite s m e _ =>
    match MathOps.ziv (invAt true false m e) with
    | some r => some (if s == .negative then -r else r)
    | none => none
  | _ => none

/-- C の `acos(x)`（`0 < |x| < 1`。ほかは呼び出し側）。 -/
def acosLt (x : Float.Model) : Option Float.Model :=
  match x.unpack with
  | .finite s m e _ => MathOps.ziv (invAt false (s == .negative) m e)
  | _ => none

end MathInv

end SpinelSem
