import SpinelSem.FloatQueryOps
import SpinelSem.MathRealOps

namespace SpinelSem

/-!
# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・gamma・lgamma

docs/decisions/2026-12-22-math-libm-rest.md。CRuby と Spinel が呼ぶ glibc 2.39 のこれらの関数は誤差が 1 ULP を超えることがあり、
真の値からの余白だけでは CRuby の値が決まらない。そこで glibc の計算の手順を binary64 の演算（`Float.Model`）で写して
glibc が返しうる値を並べ（`Libm.*C`）、そのすべてが真の値を正しく丸めた値（`MathReal.nearest`）と等しいときだけ、その値とする（`settle`）。
ほかは意味論の対象外。だから値はいつも「真の値を正しく丸めた値」で、手順の写しは「どの引数で決まるか」だけに効く。

返しうる値が複数になる理由:
- glibc 2.39 の `expm1`・`log1p`・`sinh`・`tanh` には、FMA 命令のある CPU 用とない CPU 用の2つの版がある。FMA のある版は、コンパイラが
  `a * b + c` を1回の丸めにまとめた形（`mad` など。Ubuntu 24.04 の libm.so.6 と 2000 万個の引数で一致を確かめた）
- 手順の中で呼ぶ `exp`・`log` は正しく丸めるとは限らない。誤差の上限（0.511・0.52 ULP）から決まる両側の値を試す
- `cbrt` は手順を写さず、glibc の誤差の上限（4 ULP）の中のどの値から始めても、CRuby と Spinel が重ねるニュートン法の1段が同じ値に
  なるかを見る

手順は fdlibm（Sun Microsystems）のもの。著作権の表示は次のとおり（THIRD_PARTY_NOTICES.md にも置く）:

    Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
    Developed at SunPro, a Sun Microsystems, Inc. business.
    Permission to use, copy, modify, and distribute this
    software is freely granted, provided that this notice
    is preserved.
-/

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)
open FloatPow

namespace Libm

abbrev F := Float.Model

/-- binary64 のビット列で書いた定数。 -/
def c (b : UInt64) : F := Float.Model.ofBits b

def one : F := c 0x3FF0000000000000
def two : F := c 0x4000000000000000
def half : F := c 0x3FE0000000000000
def mhalf : F := c 0xBFE0000000000000

/-- `a * b + d`・`d - a * b`・`a * b - d`。`fma` なら1回だけ丸める。 -/
def mad (fma : Bool) (a b d : F) : F := if fma then Float.Model.fma a b d else a * b + d
def nmad (fma : Bool) (a b d : F) : F := if fma then Float.Model.fma (-a) b d else d - a * b
def msub (fma : Bool) (a b d : F) : F := if fma then Float.Model.fma a b (-d) else a * b - d

/-- 上位 32 ビット（符号を除く）と、下位 32 ビット。 -/
def hiAbs (x : F) : Nat := (x.toBits >>> 32 &&& 0x7FFFFFFF).toNat
def lowWord (x : F) : Nat := (x.toBits &&& 0xFFFFFFFF).toNat
/-- 下位 32 ビットを 0 にする。 -/
def dropLow (x : F) : F := Float.Model.ofBits (x.toBits &&& 0xFFFFFFFF00000000)

def lt (a b : F) : Bool := Float.Model.lt a b

/-- 値を1つずつ試す（`exp`・`log` が返しうる値）。 -/
def each (xs : List F) (f : F → List F) : List F := xs.flatMap f

/-- `exp`（誤差 0.511 ULP 以下）・`log`（0.52 ULP 以下）が返しうる値。どちらも 1/2 + 2/64 ULP より小さい。 -/
def expC (x : F) : List F :=
  match x.unpack with
  | .zero _ => [one]
  | .finite s m e _ => MathReal.within 2 fun p => MathReal.expI p (MathReal.clampFix 1000 (s.apply m) e p)
  | _ => []
def logC (x : F) : List F :=
  match x.unpack with
  | .finite .positive m e _ =>
    if absCmpOne m e = .eq then [posZero] else MathReal.within 2 fun p => MathReal.lnI p m e
  | _ => []

def ln2Hi : F := c 0x3FE62E42FEE00000
def ln2Lo : F := c 0x3DEA39EF35793C76
def ln2 : F := c 0x3FE62E42FEFA39EF

/-! ## expm1・log1p（s_expm1.c・s_log1p.c） -/

/-- 引数を `x = k ln 2 + r - c` に分けたあとの `expm1`。 -/
def expm1Red (fma : Bool) (k : Int) (x cc : F) : F :=
  let hfx := half * x
  let hxs := x * hfx
  let r1a := mad fma hxs (c 0xBFA11111111110F4) one
  let h2 := hxs * hxs
  let r2a := mad fma hxs (c 0xBF14CE199EAADBB7) (c 0x3F5A01A019FE5585)
  let h4 := h2 * h2
  let r3a := mad fma hxs (c 0xBE8AFDB76E09C32D) (c 0x3ED0CFCA86E65239)
  let r1 := mad fma h4 r3a (mad fma h2 r2a r1a)
  let t := nmad fma r1 hfx (c 0x4008000000000000)
  let e := hxs * ((r1 - t) / nmad fma x t (c 0x4018000000000000))
  if k = 0 then x - msub fma x e hxs
  else
    let e := msub fma x (e - cc) cc - hxs
    if k = -1 then half * (x - e) - half
    else if k = 1 then
      if lt x (c 0xBFD0000000000000) then -two * (e - (x + half)) else one + two * (x - e)
    else if k ≤ -2 ∨ 56 < k then ldexpF (one - (e - x)) k - one
    else if k < 20 then ldexpF ((one - ldexpF one (-k)) - (e - x)) k
    else ldexpF ((x - (e + ldexpF one (-k))) + one) k

/-- `expm1`（有限の引数）。 -/
def expm1 (fma : Bool) (x : F) : F :=
  let neg := floatSignBit x
  let hx := hiAbs x
  if 0x4043687A ≤ hx ∧ neg then -one
  else if 0x40862E42 ≤ hx ∧ lt (c 0x40862E42FEFA39EF) x then Float.Model.inf
  else if 0x3FD62E42 < hx then
    let (hi, lo, k) : F × F × Int :=
      if hx < 0x3FF0A2B2 then
        if neg then (x + ln2Hi, -ln2Lo, -1) else (x - ln2Hi, ln2Lo, 1)
      else
        let k := (floatToIntWith .trunc (c 0x3FF71547652B82FE * x + (if neg then mhalf else half))).getD 0
        let t := intToFloat k
        (nmad fma t ln2Hi x, t * ln2Lo, k)
    let r := hi - lo
    expm1Red fma k r ((hi - r) - lo)
  else if hx < 0x3C900000 then x
  else expm1Red fma 0 x posZero

/-- `u = 2^k (1 + f)` に分けたあとの `log1p`（`hu` は `f` が小さいかどうかの印）。 -/
def log1pRed (fma : Bool) (k : Int) (hu : Nat) (f cc : F) : F :=
  let kf := intToFloat k
  let hfsq := half * f * f
  if hu = 0 then
    if isZero f then
      if k = 0 then posZero else mad fma kf ln2Hi (mad fma kf ln2Lo cc)
    else
      let r := hfsq * nmad fma (c 0x3FE5555555555555) f one
      if k = 0 then f - r else msub fma kf ln2Hi ((r - mad fma kf ln2Lo cc) - f)
  else
    let s := f / (two + f)
    let z := s * s
    let z2 := z * z
    let r2 := mad fma z (c 0x3FD2492494229359) (c 0x3FD999999997FA04)
    let z4 := z2 * z2
    let r3 := mad fma z (c 0x3FC7466496CB03DE) (c 0x3FCC71C51D8E78AF)
    let z6 := z4 * z2
    let r4 := mad fma z (c 0x3FC2F112DF3E5244) (c 0x3FC39A09D078C69F)
    let r12 := mad fma z (c 0x3FE5555555555593) (z2 * r2)
    let r := mad fma z6 r4 (mad fma z4 r3 r12)
    let sr := s * (hfsq + r)
    if k = 0 then f - (hfsq - sr)
    else msub fma kf ln2Hi ((hfsq - (sr + mad fma kf ln2Lo cc)) - f)

/-- `log1p`（有限で -1 より大きい引数）。 -/
def log1p (fma : Bool) (x : F) : F :=
  let neg := floatSignBit x
  let ax := hiAbs x
  if ax < 0x3E200000 then
    if ax < 0x3C900000 then x else nmad fma (x * x) half x
  else if (!neg ∧ ax < 0x3FDA827A) ∨ (neg ∧ ax ≤ 0x3FD2BEC3) then log1pRed fma 0 1 x posZero
  else
    let big := !neg ∧ 0x43400000 ≤ ax
    let u := if big then x else one + x
    let k : Int := (hiAbs u >>> 20 : Nat) - 1023
    let cc := if big then posZero else (if 0 < k then one - (u - x) else x - (u - one)) / u
    let hu := hiAbs u % 0x100000
    if hu < 0x6A09E then log1pRed fma k hu (ldexpF u (-k) - one) cc
    else log1pRed fma (k + 1) ((0x100000 - hu) / 4) (ldexpF u (-(k + 1)) - one) cc

/-- FMA のない版とある版。 -/
def expm1C (x : F) : List F := [expm1 false x, expm1 true x]
def log1pC (x : F) : List F := [log1p false x, log1p true x]

/-! ## log10（e_log10.c） -/

/-- 有限で正の引数。 -/
def log10C (x : F) : List F :=
  match x.unpack with
  | .finite _ m e _ =>
    let k : Int := e + Nat.log2 m
    let i : Int := if k < 0 then 1 else 0
    let y := intToFloat (k + i)
    each (logC (ldexpF x (-(k + i)))) fun l =>
      [(y * c 0x3D59FEF311F12B36 + c 0x3FDBCB7B1526E50E * l) + y * c 0x3FD34413509F6000]
  | _ => []

/-! ## 双曲線関数（e_sinh.c・e_cosh.c・s_tanh.c・s_asinh.c・e_acosh.c・e_atanh.c）。引数は有限の正の値 -/

/-- `|x|` が `22` 以上のときの `sinh`・`cosh`。 -/
def halfExpC (x : F) : List F :=
  if hiAbs x < 0x40862E42 then each (expC x) fun t => [half * t]
  else if x.toBits ≤ 0x408633CE8FB9F87D then each (expC (half * x)) fun w => [half * w * w]
  else [Float.Model.inf]

def sinhC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3E300000 then [x]
  else if ix < 0x40360000 then
    each (expm1C x) fun t =>
      if ix < 0x3FF00000 then [half * (two * t - t * t / (t + one))] else [half * (t + t / (t + one))]
  else halfExpC x

def coshC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3C800000 then [one]
  else if ix < 0x3FD62E43 then
    each (expm1C x) fun t => let w := one + t; [one + (t * t) / (w + w)]
  else if ix < 0x40360000 then each (expC x) fun t => [half * t + half / t]
  else halfExpC x

def tanhC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3C800000 then [x * (one + x)]
  else if ix < 0x3FF00000 then each (expm1C (-two * x)) fun t => [-t / (t + two)]
  else if ix < 0x40360000 then each (expm1C (two * x)) fun t => [one - two / (t + two)]
  else [one]

def asinhC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3E300000 then [x]
  else if 0x41B00000 < ix then each (logC x) fun l => [l + ln2]
  else if 0x40000000 < ix then logC (two * x + one / (Float.Model.sqrt (x * x + one) + x))
  else
    let t := x * x
    log1pC (x + t / (one + Float.Model.sqrt (one + t)))

/-- `x > 1`。 -/
def acoshC (x : F) : List F :=
  if 0x41B0000000000000 ≤ x.toBits then each (logC x) fun l => [l + ln2]
  else if 0x4000000000000000 < x.toBits then
    logC (two * x - one / (x + Float.Model.sqrt (x * x - one)))
  else
    let t := x - one
    log1pC (t + Float.Model.sqrt (two * t + t * t))

/-- `x < 1`。 -/
def atanhC (x : F) : List F :=
  if lt x (c 0x3E30000000000000) then [x]
  else
    let t := x + x
    each (log1pC (if lt x half then t + t * x / (one - x) else t / (one - x))) fun l => [half * l]

/-! ## cbrt（CRuby の `math_cbrt` と Spinel の `sp_math_cbrt`。glibc の値にニュートン法を1段重ねる） -/

/-- `r` から上下 4 つずつの Float。 -/
def neighbors (r : F) : List F :=
  let up := floatNextUp
  let dn := floatNextDown
  [r, up r, up (up r), up (up (up r)), up (up (up (up r))), dn r, dn (dn r), dn (dn (dn r)), dn (dn (dn (dn r)))]

/-- `r` は `∛x` を正しく丸めた値。 -/
def cbrtC (x r : F) : List F :=
  (neighbors r).map fun r => (two * r + (x / r / r)) / c 0x4008000000000000

/-! ## erf・erfc（s_erf.c） -/

/-- `a0 + z a1 + z² (a2 + z a3) + z⁴ (a4 + z a5) + …`（glibc の評価の順。`pw` は `z²`・`z⁴`・`z⁶`・`z⁸`）。 -/
def pairs (z : F) : List F → List F → F → F
  | _, [], acc => acc
  | pw :: ps, [a], acc => pairs z ps [] (acc + pw * a)
  | pw :: ps, a :: b :: as, acc => pairs z ps as (acc + pw * (a + z * b))
  | [], _, acc => acc

def poly (z : F) : List F → F
  | a :: b :: as =>
    let z2 := z * z
    let z4 := z2 * z2
    pairs z [z2, z4, z4 * z2, z4 * z4] as (a + z * b)
  | _ => posZero

def erx : F := c 0x3FEB0AC160000000
def efx : F := c 0x3FC06EBA8214DB69
def pp : List F := [c 0x3FC06EBA8214DB68, c 0xBFD4CD7D691CB913, c 0xBF9D2A51DBD7194F, c 0xBF77A291236668E4, c 0xBEF8EAD6120016AC]
def qq : List F := [one, c 0x3FD97779CDDADC09, c 0x3FB0A54C5536CEBA, c 0x3F74D022C4D36B0F, c 0x3F215DC9221C1A10, c 0xBED09C4342A26120]
def pa : List F := [c 0xBF6359B8BEF77538, c 0x3FDA8D00AD92B34D, c 0xBFD7D240FBB8C3F1, c 0x3FD45FCA805120E4, c 0xBFBC63983D3E28EC,
  c 0x3FA22A36599795EB, c 0xBF61BF380A96073F]
def qa : List F := [one, c 0x3FBB3E6618EEE323, c 0x3FE14AF092EB6F33, c 0x3FB2635CD99FE9A7, c 0x3FC02660E763351F, c 0x3F8BEDC26B51DD1C,
  c 0x3F888B545735151D]
def ra : List F := [c 0xBF843412600D6435, c 0xBFE63416E4BA7360, c 0xC0251E0441B0E726, c 0xC04F300AE4CBA38D, c 0xC0644CB184282266,
  c 0xC067135CEBCCABB2, c 0xC054526557E4D2F2, c 0xC023A0EFC69AC25C]
def sa : List F := [one, c 0x4033A6B9BD707687, c 0x4061350C526AE721, c 0x407B290DD58A1A71, c 0x40842B1921EC2868, c 0x407AD02157700314,
  c 0x405B28A3EE48AE2C, c 0x401A47EF8E484A93, c 0xBFAEEFF2EE749A62]
def rb : List F := [c 0xBF84341239E86F4A, c 0xBFE993BA70C285DE, c 0xC031C209555F995A, c 0xC064145D43C5ED98, c 0xC083EC881375F228,
  c 0xC09004616A2E5992, c 0xC07E384E9BDC383F]
def sb : List F := [one, c 0x403E568B261D5190, c 0x40745CAE221B9F0A, c 0x409802EB189D5118, c 0x40A8FFB7688C246A, c 0x40A3F219CEDF3BE6,
  c 0x407DA874E79FE763, c 0xC03670E242712D62]

/-- `|x| ≥ 1.25` の `exp(-z² - 0.5625) · exp((z - x)(z + x) + R/S) / x`。 -/
def erfTail (first : Bool) (x : F) : List F :=
  let s := one / (x * x)
  let q := if first then poly s ra / poly s sa else poly s rb / poly s sb
  let z := dropLow x
  each (expC (-z * z - c 0x3FE2000000000000)) fun a =>
    each (expC ((z - x) * (z + x) + q)) fun b => [a * b / x]

/-- `0.84375 ≤ x < 1.25` の `P/Q`。 -/
def erfMid (x : F) : F := let s := x - one; poly s pa / poly s qa

/-- `erf`（有限の正の引数）。 -/
def erfC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3FEB0000 then
    if ix < 0x00800000 then [c 0x3FB0000000000000 * (c 0x4030000000000000 * x + c 0x4030000000000000 * efx * x)]
    else if ix < 0x3E300000 then [x + efx * x]
    else let z := x * x; [x + x * (poly z pp / poly z qq)]
  else if ix < 0x3FF40000 then [erx + erfMid x]
  else if 0x40180000 ≤ ix then [one]
  else each (erfTail (ix < 0x4006DB6E) x) fun r => [one - r]

/-- `erfc(x)`（`neg` なら `erfc(-x)`。`x` は有限の正の値）。 -/
def erfcC (neg : Bool) (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3FEB0000 then
    let y := let z := x * x; poly z pp / poly z qq
    if ix < 0x3C700000 then [if neg then one + x else one - x]
    else if neg then let x := -x; [one - (x + x * y)]
    else if ix < 0x3FD00000 then [one - (x + x * y)]
    else [half - (x * y + (x - half))]
  else if ix < 0x3FF40000 then
    [if neg then one + (erx + erfMid x) else (one - erx) - erfMid x]
  else if ix < 0x403C0000 then
    if neg ∧ 0x40180000 ≤ ix then [two]
    else each (erfTail (ix < 0x4006DB6D) x) fun r => [if neg then two - r else r]
  else [if neg then two else posZero]

/-! ## lgamma（e_lgamma_r.c の正の引数） -/

/-- Horner 法。 -/
def horner (y : F) : List F → F
  | [] => posZero
  | [a] => a
  | a :: as => a + y * horner y as

def lgA0 : List F := [c 0x3FB3C467E37DB0C8, c 0x3FB13E001A5562A7, c 0x3F7E404FB68FEFE8, c 0x3F538A94116F3F5D,
  c 0x3F2CF2ECED10E54D, c 0x3EFA7074428CFA52]
def lgA1 : List F := [c 0x3FD4A34CC4A60FAD, c 0x3F951322AC92547B, c 0x3F67ADD8CCB7926B, c 0x3F40B6C689B99C00,
  c 0x3F1C5088987DFB07, c 0x3F07858E90A45837]
def lgT0 : List F := [c 0x3FDEF72BC8EE38A2, c 0xBFA0C9A8DF35B713, c 0x3F78FCE0E370E344, c 0xBF56FE8EBF2D1AF1,
  c 0x3F34AF6D6C0EBBF7]
def lgT1 : List F := [c 0xBFC2E4278DC6C509, c 0x3F9266E7970AF9EC, c 0xBF6E2EFFB3E914D7, c 0x3F4CDF0CEF61A8E9,
  c 0xBF347F24ECC38C38]
def lgT2 : List F := [c 0x3FB08B4294D5419B, c 0xBF851F9FBA91EC6A, c 0x3F6282D32E15C915, c 0xBF41A6109C73E0EC,
  c 0x3F35FD3EE8C2D3F4]
def lgTc : F := c 0x3FF762D86356BE3F
def lgTf : F := c 0xBFBF19B9BCC38A42
def lgTt : F := c 0xBC50C7CAA48A971F
def lgU : List F := [c 0xBFB3C467E37DB0C8, c 0x3FE4401E8B005DFF, c 0x3FF7475CD119BD6F, c 0x3FEF497644EA8450,
  c 0x3FCD4EAEF6010924, c 0x3F8B678BBF2BAB09]
def lgV : List F := [one, c 0x4003A5D7C2BD619C, c 0x40010725A42B18F5, c 0x3FE89DFBE45050AF, c 0x3FBAAE55D6537C88,
  c 0x3F6A5ABB57D0CF61]
def lgS : List F := [c 0xBFB3C467E37DB0C8, c 0x3FCB848B36E20878, c 0x3FD4D98F4F139F59, c 0x3FC2BB9CBEE5F2F7,
  c 0x3F9B481C7E939961, c 0x3F5E26B67368F239, c 0x3F00BFECDD17E945]
def lgR : List F := [one, c 0x3FF645A762C4AB74, c 0x3FE71A1893D3DCDC, c 0x3FC601EDCCFBDF27, c 0x3F9317EA742ED475,
  c 0x3F497DDACA41A95B, c 0x3EDEBAF7A5B38140]
def lgW : List F := [c 0x3FB555555555553B, c 0xBF66C16C16B02E5C, c 0x3F4A019F98CF38B6, c 0xBF4380CB8C0FE741,
  c 0x3F4B67BA4CDAD5D1, c 0xBF5AB89D0B9E43E4]
def lgW0 : F := c 0x3FDACFE390C97D69

/-- `x < 2` の3つの区間ごとの近似。 -/
def lgLow0 (y : F) : F :=
  let z := y * y
  (y * horner z lgA0 + z * horner z lgA1) - half * y
def lgLow1 (y : F) : F :=
  let z := y * y
  let w := z * y
  lgTf + (z * horner w lgT0 - (lgTt - w * (horner w lgT1 + y * horner w lgT2)))
def lgLow2 (y : F) : F := mhalf * y + y * horner y lgU / horner y lgV

/-- `lgamma`（有限の正の引数。1 と 2 は呼び出し側）。 -/
def lgammaC (x : F) : List F :=
  let ix := hiAbs x
  if ix < 0x3B900000 then each (logC x) fun l => [-l]
  else if ix ≤ 0x3FECCCCC then
    let r := if 0x3FE76944 ≤ ix then lgLow0 (one - x) else if 0x3FCDA661 ≤ ix then lgLow1 (x - (lgTc - one)) else lgLow2 x
    each (logC x) fun l => [-l + r]
  else if ix < 0x40000000 then
    [if 0x3FFBB4C3 ≤ ix then lgLow0 (two - x) else if 0x3FF3B4C4 ≤ ix then lgLow1 (x - lgTc) else lgLow2 (x - one)]
  else if ix < 0x40200000 then
    let i := ((floatToIntWith .trunc x).getD 0).toNat
    let y := x - intToFloat i
    let r := half * y + y * horner y lgS / horner y lgR
    if i < 3 then [r]
    else each (logC (([6, 5, 4, 3, 2].filter (· < i)).foldl (fun z (k : Nat) => z * (y + intToFloat k)) one)) fun l => [r + l]
  else if ix < 0x43900000 then
    let z := one / x
    let w := lgW0 + z * horner (z * z) lgW
    each (logC x) fun t => [(x - half) * (t - one) + w]
  else each (logC x) fun t => [x * (t - one)]

/-! ## 値を決める -/

/-- glibc が返しうる値がどれも、真の値を正しく丸めた値と同じなら、その値。 -/
def settle (xs : List F) (enc : MathReal.Enc) : MathOps.Res :=
  match xs with
  | [] => .unknown
  | a :: as =>
    if as.all (·.toBits == a.toBits) then
      match MathReal.nearest enc with
      | some r => if r.toBits == a.toBits then .val r else .unknown
      | none => .unknown
    else .unknown

def negRes : MathOps.Res → MathOps.Res
  | .val r => .val (-r)
  | r => r

/-- 奇関数を `|x|` の値から。 -/
def odd (s : Sign) (r : MathOps.Res) : MathOps.Res := if s == .negative then negRes r else r

/-- `Math.gamma` の有限の引数: 1〜23 の整数は CRuby の表の階乗、負の整数は定義域の外、172 以上は無限大。ほか（glibc の `tgamma` は誤差が
4 ULP ほどあり、手順は写していない）は決まらない。 -/
def gammaFinite (s : Sign) (m : Nat) (e : Int) : MathOps.Res :=
  match s, intValue? m e with
  | .negative, some _ => .domain
  | .negative, none => .unknown
  | .positive, n =>
    if cmpIntFinite 172 m e != .gt then .val Float.Model.inf
    else match n with
      | some n => if n ≤ 23 then .val (Float.Model.ofNat ((List.range (n.toNat - 1)).foldl (fun a i => a * (i + 1)) 1)) else .unknown
      | none => .unknown

/-- 0 でない有限の引数 `x = s · m · 2^e` の値。 -/
def finite (f : String) (x : F) (s : Sign) (m : Nat) (e : Int) : MathOps.Res :=
  let a := x.abs
  let sm := s.apply m
  let neg := s == .negative
  match f with
  | "sinh" => odd s (settle (sinhC a) (MathReal.hypI false m e))
  | "cosh" => settle (coshC a) (MathReal.hypI true m e)
  | "tanh" => odd s (settle (tanhC a) (MathReal.tanhI m e))
  | "asinh" => odd s (settle (asinhC a) (MathReal.arcHypI true m e))
  | "acosh" =>
    if neg then .domain else match absCmpOne m e with
      | .lt => .domain
      | .eq => .val posZero
      | .gt => settle (acoshC a) (MathReal.arcHypI false m e)
  | "atanh" => match absCmpOne m e with
    | .gt => .domain
    | .eq => .val (if neg then -Float.Model.inf else Float.Model.inf)
    | .lt => odd s (settle (atanhC a) (MathReal.atanhI m e))
  | "cbrt" =>
    match MathReal.nearest (MathReal.cbrtI m e) with
    | some r => odd s (if (cbrtC a r).all (·.toBits == r.toBits) then .val r else .unknown)
    | none => .unknown
  | "expm1" => settle (expm1C x) (MathReal.expm1I sm e)
  | "log1p" =>
    if neg then match absCmpOne m e with
      | .gt => .domain
      | .eq => .val (-Float.Model.inf)
      | .lt => settle (log1pC x) (MathReal.log1pI sm e)
    else settle (log1pC x) (MathReal.log1pI sm e)
  | "log10" =>
    if neg then .domain
    else if absCmpOne m e = .eq then .val posZero
    else settle (log10C x) (MathReal.log10I m e)
  | "erf" => odd s (settle (erfC a) (MathReal.erfI m e))
  | "erfc" => settle (erfcC neg a) (MathReal.erfcI neg m e)
  | "gamma" => gammaFinite s m e
  | "lgamma" =>
    if neg then .unknown
    else if absCmpOne m e = .eq ∨ cmpIntFinite 2 m e = .eq then .val posZero
    else settle (lgammaC x) (MathReal.lgammaI m e)
  | _ => .unknown

/-- 無限大の値（`neg` なら -∞）。 -/
def atInf (f : String) (neg : Bool) : MathOps.Res :=
  let inf := Float.Model.inf
  let sg (r : F) : F := if neg then -r else r
  match f with
  | "sinh" | "asinh" | "cbrt" => .val (sg inf)
  | "cosh" => .val inf
  | "tanh" | "erf" => .val (sg one)
  | "acosh" | "log10" | "log1p" | "gamma" | "lgamma" => if neg then .domain else .val inf
  | "atanh" => .domain
  | "expm1" => .val (if neg then -one else inf)
  | "erfc" => .val (if neg then two else posZero)
  | _ => .unknown

/-- ±0 の値。 -/
def atZero (f : String) (x : F) : MathOps.Res :=
  match f with
  | "sinh" | "tanh" | "asinh" | "atanh" | "cbrt" | "expm1" | "log1p" | "erf" => .val x
  | "cosh" | "erfc" => .val one
  | "acosh" => .domain
  | "log10" => .val (-Float.Model.inf)
  | "gamma" => .val (if floatSignBit x then -Float.Model.inf else Float.Model.inf)
  | "lgamma" => .val Float.Model.inf
  | _ => .unknown

/-- 引数1つの `Math.f(x)`。 -/
def call (f : String) (x : F) : MathOps.Res :=
  match x.unpack with
  | .notANumber => .val Float.Model.nan
  | .infinity s => atInf f (s == .negative)
  | .zero _ => atZero f x
  | .finite s m e _ => finite f x s m e

/-- `Math.lgamma(x)` の2つ目の値（`Γ(x)` の符号）。負の有限の値は値のほうが対象外なので決めない。 -/
def lgammaSign (x : F) : Option Int :=
  match x.unpack with
  | .zero .negative => some (-1)
  | .finite .negative .. => none
  | _ => some 1

/-- ここで値を決める関数。 -/
def names : List String :=
  ["sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "cbrt", "expm1", "log1p", "log10", "erf", "erfc", "gamma", "lgamma"]

end Libm

end SpinelSem
