import SpinelSem.FloatPowOps

namespace SpinelSem

/-!
# Math の sqrt・exp・log・log2（docs/decisions/2026-12-15-math-functions.md）

CRuby の `Math.sqrt`・`Math.exp`・`Math.log`・`Math.log2` と Spinel は、どれも C の `sqrt`・`exp`・`log`・`log2` を呼ぶ。

- `sqrt` は IEEE 754 が正しく丸めると決めている（正確な値を round-to-nearest-even）。
- `exp`・`log`・`log2` は正しく丸めるとは決まっていない。glibc 2.39 の誤差の上限は exp 0.511 ULP・log 0.519 ULP・log2 0.547 ULP
  （sysdeps/ieee754/dbl-64 の e_exp.c・e_log.c・e_log2.c の注記）。そこで `FloatPowOps.lean` の `pow` と同じく、真の値を
  正しく丸めた値とし、真の値が丸めの境目から 1/16 ULP より近いときは意味論の対象外（`none`）にする。境目から 0.047 ULP
  より遠い値は、誤差が 0.547 ULP 以下の実装ならかならず正しく丸める。

`log10` は誤差がこれより大きいので `MathLibmOps.lean`、`sin`・`cos` などの三角関数は `MathTrigOps.lean`。
-/

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open FloatPow

namespace MathOps

/-- `⌊√n⌋` のニュートン法（`x` は √n 以上の値から始めて、減らなくなったら止める）。 -/
def isqrtGo : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtGo f n y else x

def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else isqrtGo 200 n (2 ^ (Nat.log2 n / 2 + 1))

/-- `√(m · 2^e)`（`m > 0`）を正しく丸めた値。仮数を 130 ビット以上にして `⌊√⌋` を取り、割り切れなければ
`2s + 1` の形で「0 でない端数あり」を印にして丸める（`s` は 64 ビット以上なので丸めの境目にならない）。 -/
def sqrtPos (m : Nat) (e : Int) : Float.Model :=
  let j : Nat := (130 - (Nat.log2 m : Int)).toNat
  let M := m * 4 ^ j
  let E := e - 2 * j
  let (M, E) := if E % 2 = 0 then (M, E) else (M * 2, E - 1)
  let s := isqrt M
  if s * s = M then roundDyadic s (E / 2) else roundDyadic (2 * s + 1) (E / 2 - 1)

/-- 区間の両端を丸めた値が 1/16 ULP 広げても同じなら決まる。区間が 1/256 ULP より狭いのに決まらなければ境目の近く。 -/
def decideStep (lo hi : Bound) : Step :=
  match lo, hi with
  | .inf, _ => .done Float.Model.inf
  | _, .zero => .done (roundDyadic 0 0)
  | .val A1 E1, .val A2 E2 =>
    let r := roundDyadic A1 E1
    let u := ulpExp r - 6
    if roundShifted A1 E1 (-4) u = r ∧ roundShifted A2 E2 4 u = r then .done r
    else
      let c := min E1 E2
      if ((A2 * 2 ^ (E2 - c).toNat : Nat) : Int) - ((A1 * 2 ^ (E1 - c).toNat : Nat) : Int) < 2 ^ (u - 2 - c).toNat ∧ c ≤ u - 2
      then .near else .retry
  | _, _ => .retry

/-- 精度を 128 桁から 2 倍ずつ 4096 桁まで上げる（Ziv の方法）。 -/
def ziv (f : Nat → Step) : Option Float.Model :=
  go [128, 256, 512, 1024, 2048, 4096]
where
  go : List Nat → Option Float.Model
    | [] => none
    | p :: ps =>
      match f p with
      | .done r => some r
      | .near => none
      | .retry => go ps

/-- `exp(s · m · 2^e)`。 -/
def expAt (n : Int) (e : Int) (p : Nat) : Step :=
  decideStep (expEnd p true (shiftFloor n (e + p))) (expEnd p false (shiftCeil n (e + p)))

/-- 正の値 `A · 2^-p` の区間 `[lo, hi]`（尺度 `2^-p`、`0 < lo`）の丸め。 -/
def posAt (p : Nat) (lo hi : Int) : Step :=
  decideStep (.val lo.toNat (-(p : Int))) (.val hi.toNat (-(p : Int)))

/-- `ln(m · 2^e)` の丸め（符号つき）。 -/
def lnAt (m : Nat) (e : Int) (p : Nat) : Step :=
  let (L, E) := lnFix p m e
  if 0 < L - E then posAt p (L - E) (L + E)
  else if L + E < 0 then
    match posAt p (-(L + E)) (-(L - E)) with
    | .done r => .done (-r)
    | s => s
  else .retry

/-- `log2(m · 2^e) = ln(m · 2^e) / ln 2` の丸め（符号つき）。`ln 2` の誤差は `atanhErr p` 単位以下。 -/
def log2At (m : Nat) (e : Int) (p : Nat) : Step :=
  let (L, E) := lnFix p m e
  let d := ln2Fix p
  let err := atanhErr p
  let dlo := d - err
  let dhi := d + err
  let big : Int := 2 ^ p
  if 0 < L - E then posAt p ((L - E) * big / dhi) ((L + E) * big / dlo + 1)
  else if L + E < 0 then
    match posAt p ((-(L + E)) * big / dhi) ((-(L - E)) * big / dlo + 1) with
    | .done r => .done (-r)
    | s => s
  else .retry

/-- 計算の結果: 値、定義域の外（`Math::DomainError`）、丸めが決まらない（意味論の対象外）。 -/
inductive Res where
  | val (r : Float.Model)
  | domain
  | unknown

def ofOpt : Option Float.Model → Res
  | some r => .val r
  | none => .unknown

/-- `Math.sqrt`。±0 は +0.0（CRuby の `rb_math_sqrt`）、負の値（−∞ を含む）は定義域の外。 -/
def sqrt (x : Float.Model) : Res :=
  match x.unpack with
  | .notANumber => .val Float.Model.nan
  | .infinity .positive => .val Float.Model.inf
  | .infinity .negative => .domain
  | .zero _ => .val posZero
  | .finite .negative .. => .domain
  | .finite .positive m _e _ => .val (sqrtPos m _e)

/-- `Math.exp`。 -/
def exp (x : Float.Model) : Res :=
  match x.unpack with
  | .notANumber => .val Float.Model.nan
  | .infinity .positive => .val Float.Model.inf
  | .infinity .negative => .val posZero
  | .zero _ => .val (Float.Model.ofNat 1)
  | .finite s m e _ => ofOpt (ziv (expAt (s.apply m) e))

/-- `Math.log`（1 引数）と `Math.log2`: 0 は −∞、負の値は定義域の外、1 は 0.0。 -/
def logWith (f : Nat → Int → Nat → Step) (x : Float.Model) : Res :=
  match x.unpack with
  | .notANumber => .val Float.Model.nan
  | .infinity .positive => .val Float.Model.inf
  | .infinity .negative => .domain
  | .zero _ => .val (-Float.Model.inf)
  | .finite .negative .. => .domain
  | .finite .positive m e _ =>
    if absCmpOne m e = .eq then .val posZero else ofOpt (ziv (f m e))

def log (x : Float.Model) : Res := logWith lnAt x
def log2 (x : Float.Model) : Res := logWith log2At x

end MathOps

end SpinelSem
