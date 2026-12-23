import SpinelSem.MathOps
import SpinelSem.FloatQueryOps

namespace SpinelSem

/-!
# Float#rationalize と Complex#abs の hypot（docs/decisions/2026-12-16-complex-polar-float-rat.md）

- `rationalize`（引数なし）は CRuby 4.0.4 の `rb_flt_rationalize`: 値を `f · 2^n`（`f` は 53 ビットの整数。
  非正規化数も `frexp` で正規化する）に分け、区間 `[(2f-1)/2^(1-n), (2f+1)/2^(1-n)]` でいちばん簡単な分数を連分数展開で探す
  （`nurat_rationalize_internal`）。`n ≥ 0` なら整数。
- `hypot` は CRuby の `Math.hypot`（`Complex#abs` の中。C の `hypot`）。glibc 2.39 の `hypot` は正しく丸めない
  （実測 200 万組で正しい丸めからの差が 0.566 ULP まで）。そこで `MathOps` と同じく、真の値（`√(x² + y²)` は正確に求まる）を
  正しく丸めた値とし、真の値が丸めの境目から 1/8 ULP より近いときは意味論の対象外（`none`）にする。
  正確に表せる値（`hypot(3, 4) = 5.0` など）は境目から 1/2 ULP 離れているのでいつも決まる。
-/

namespace FloatRat

open FloatPow
open MathOps (isqrt)

/-- 約分した分数 `n / d`（`d > 0`）。 -/
structure Q where
  n : Int
  d : Nat

def Q.mk' (n : Int) (d : Nat) : Q :=
  let g := Nat.gcd n.natAbs d
  if g = 0 then ⟨n, 1⟩ else ⟨n / (g : Int), d / g⟩

def Q.ofInt (n : Int) : Q := ⟨n, 1⟩

def Q.sub (a b : Q) : Q := Q.mk' (a.n * b.d - b.n * a.d) (a.d * b.d)

def Q.add (a b : Q) : Q := Q.mk' (a.n * b.d + b.n * a.d) (a.d * b.d)

/-- `⌈a⌉`（床除算で書く）。 -/
def Q.ceil' (a : Q) : Int := -(Int.fdiv (-a.n) a.d)

/-- `a < c`（`c` は整数）。 -/
def Q.ltInt (c : Int) (b : Q) : Bool := decide (c * (b.d : Int) < b.n)

/-- 逆数（0 ならなし）。 -/
def Q.recip (a : Q) : Option Q :=
  if a.n = 0 then none
  else if 0 < a.n then some ⟨a.d, a.n.toNat⟩
  else some ⟨-(a.d : Int), a.n.natAbs⟩

/-- `nurat_rationalize_internal`: 閉区間の左 `a`・右 `b`（0 < a < b）でいちばん簡単な分数 `p / q`。 -/
def simplest : Nat → Q → Q → Int → Int → Int → Int → Option (Int × Int)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, a, b, p0, p1, q0, q1 =>
    let c := a.ceil'
    if Q.ltInt c b then some (c * p1 + p0, c * q1 + q0)
    else
      let k := c - 1
      let p2 := k * p1 + p0
      let q2 := k * q1 + q0
      match Q.recip (Q.sub b (Q.ofInt k)), Q.recip (Q.sub a (Q.ofInt k)) with
      | some t, some b' => simplest fuel t b' p1 p2 q1 q2
      | _, _ => none

/-- 正の有限値 `m · 2^e`（`m > 0`）の `rationalize`（引数なし）。 -/
def rationalizePos (m : Nat) (e : Int) : Option (Int × Int) :=
  -- `frexp` で 53 ビットの仮数に正規化する
  let sh : Nat := 53 - (Nat.log2 m + 1)
  let f : Nat := m * 2 ^ sh
  let n : Int := e - sh
  if 0 ≤ n then some ((f * 2 ^ n.toNat : Nat), 1)
  else
    let den : Nat := 2 ^ (1 - n).toNat
    let a := Q.mk' (2 * (f : Int) - 1) den
    let b := Q.mk' (2 * (f : Int) + 1) den
    simplest 4000 a b 0 1 1 0

/-- `x.rationalize`（引数なし）の分子・分母。有限の値だけ（0 は `0/1`）。 -/
def rationalize (x : Float.Model) : Option (Int × Int) :=
  match x.unpack with
  | .zero _ => some (0, 1)
  | .finite s m e _ =>
    match rationalizePos m e with
    | some (p, q) => some (s.apply p.toNat, q)
    | none => none
  | _ => none

/-! ### `rationalize(eps)`（docs/decisions/2026-12-17-rationalize-eps.md）

CRuby 4.0.4 の `rb_flt_rationalize_with_prec`・`nurat_rationalize` は、区間の端 `a = x - |eps|`・`b = x + |eps|` を
`nurat_rationalize_internal` に渡す。端が Rational なら `simplest` と同じ正確な計算、Float なら（x か eps が Float のとき）
同じ手順を Float の演算で進める: `c = a.ceil`（Integer）、`c < b` は Integer と Float の正確な比較、`b - k` は Float と
Integer の引き算（`(double)k`）、逆数は `1 / x`（`rb_flo_div_flo`）。 -/

/-- Float の端での `nurat_rationalize_internal` の結果。 -/
inductive FloatSimplest where
  /-- 分子・分母 `p / q`（約分する前） -/
  | ok (p q : Int)
  /-- `ceil` に NaN か無限大が来た（FloatDomainError）。値はその端 -/
  | domain (x : Float.Model)
  /-- 回数の上限で止まった（CRuby は終わらない）か、k が Fixnum でない（`rb_big2dbl` の丸めは写していない） -/
  | stuck

/-- `nurat_rationalize_internal` を Float の端 `a`・`b` で。 -/
def simplestF : Nat → Float.Model → Float.Model → Int → Int → Int → Int → FloatSimplest
  | 0, _, _, _, _, _, _ => .stuck
  | fuel + 1, a, b, p0, p1, q0, q1 =>
    match floatToIntWith .ceil a with
    | none => .domain a
    | some c =>
      if ordLt (cmpIntFloat c b) then .ok (c * p1 + p0) (c * q1 + q0)
      else
        let k := c - 1
        if !isFixnum k then .stuck else
        let kf := intToFloat k
        simplestF fuel (one / (b - kf)) (one / (a - kf)) p1 (k * p1 + p0) q1 (k * q1 + q0)

/-- `rationalize(eps)` の区間の端の種類: Rational のままか、Float になったか。 -/
inductive RatEnds where
  | exact (a b : Q)
  | float (a b : Float.Model)

/-- 区間の端から `nurat_rationalize_internal` の分子・分母を求める（端が等しい場合は呼ぶ側が先に扱う）。 -/
def simplestEnds : RatEnds → FloatSimplest
  | .exact a b =>
    match simplest 4000 a b 0 1 1 0 with
    | some (p, q) => .ok p q
    | none => .stuck
  | .float a b => simplestF 4000 a b 0 1 1 0

/-- 区間の端が等しいか（`f_eqeq_p`。Float の NaN は等しくない）。 -/
def RatEnds.same : RatEnds → Bool
  | .exact a b => a.n = b.n && a.d = b.d
  | .float a b => ordEq (cmpFloat a b)

/-- 区間 `[s, s+1] · 2^E`（`s` は 64 ビット以上）が、1/8 ULP 広げても同じ値に丸まれば、その値。 -/
def decideNear (s : Nat) (E : Int) : Option Float.Model :=
  let r := roundDyadic s E
  let u := ulpExp r - 6
  if roundShifted s E (-8) u = r ∧ roundShifted (s + 1) E 8 u = r then some r else none

/-- `√(M · 2^c)`（`M > 0`）を境目から 1/8 ULP の外で正しく丸めた値。 -/
def sqrtMargin (M : Nat) (c : Int) : Option Float.Model :=
  let j : Nat := (130 - (Nat.log2 M : Int)).toNat
  let M' := M * 4 ^ j
  let E := c - 2 * j
  let (M', E) := if E % 2 = 0 then (M', E) else (M' * 2, E - 1)
  let s := isqrt M'
  decideNear s (E / 2)

/-- `hypot(x, y)`（有限の値）。どちらかが 0 なら もう一方の絶対値。 -/
def hypot (x y : Float.Model) : Option Float.Model :=
  match x.unpack, y.unpack with
  | .finite _ ma ea _, .finite _ mb eb _ =>
    let c := min (2 * ea) (2 * eb)
    sqrtMargin (ma * ma * 2 ^ (2 * ea - c).toNat + mb * mb * 2 ^ (2 * eb - c).toNat) c
  | .zero _, .finite _ mb eb _ => some (roundDyadic mb eb)
  | .finite _ ma ea _, .zero _ => some (roundDyadic ma ea)
  | .zero _, .zero _ => some posZero
  | _, _ => none

/-! ### atan2（`Complex#arg`・`polar` の中。C の `atan2`）

glibc の `atan2` も正しく丸めるとは決まっていないので、`hypot` と同じく真の値を正しく丸め、境目から 1/16 ULP（`atanMargin`）より近いときは
意味論の対象外にする。真の値は固定小数点の級数で、精度を 128 ビットから 4096 ビットまで上げながら（Ziv の方法）囲む:
`atan(t)`（`0 ≤ t ≤ 1`）は `c = k/4` の最も近い値を選び `atan(t) = atan(c) + atan(w)`（`w = (t - c) / (1 + t c)`、`|w| ≤ 1/8`）、
`atan(2/4)`・`atan(3/4)` は `π/4 - atan(1/3)`・`π/4 - atan(1/7)`、`π` は Machin の式 `16 atan(1/5) - 4 atan(1/239)`。
級数の引数はどれも 1/3 以下。 -/

/-- 級数 `Σ (-1)^j T_j / (2j+1)`（`T_{j+1} = T_j · U2 / 2^p`）を足す。 -/
def atanLoop (p : Nat) (U2 : Int) : Nat → Int → Nat → Int → Int → Int
  | 0, _, _, _, acc => acc
  | k + 1, T, j, sgn, acc =>
    atanLoop p U2 k ((T * U2) >>> p) (j + 1) (-sgn) (acc + sgn * (T / ((2 * j + 1 : Nat) : Int)))

/-- 項の数（引数は 1/3 以下なので、1 項ごとに 3 ビット以上小さくなる）。 -/
def atanTerms (p : Nat) : Nat := p / 3 + 4

/-- 1 つの `atan` の誤差（単位は `2^-p`）。 -/
def atanErr (p : Nat) : Int := 4 * (atanTerms p : Int) + 32

/-- `atan(num/den)`（`0 ≤ num`、`num/den ≤ 1/3`）を尺度 `2^-p` で。誤差は `atanErr p` 単位以下。 -/
def atanSmall (p : Nat) (num den : Nat) : Int :=
  let u : Int := ((num <<< p) / den : Nat)
  let U2 : Int := ((num * num <<< p) / (den * den) : Nat)
  atanLoop p U2 (atanTerms p) u 0 1 0

/-- `π` を尺度 `2^-p` で。誤差は `20 · atanErr p` 単位以下。 -/
def piFix (p : Nat) : Int := 16 * atanSmall p 1 5 - 4 * atanSmall p 1 239

/-- 値と誤差（真の値は `[v - e, v + e]`）。 -/
structure Fx where
  v : Int
  e : Int

/-- `atan(a/b)`（`0 ≤ a ≤ b`、`b > 0`）。 -/
def atanFx (p : Nat) (a b : Nat) : Fx :=
  let k : Nat := min 4 ((8 * a + b) / (2 * b))
  let wn : Int := 4 * (a : Int) - k * (b : Int)
  let wd : Nat := 4 * b + k * a
  let w : Int := if wn < 0 then -(atanSmall p wn.natAbs wd) else atanSmall p wn.natAbs wd
  let pi4 : Int := piFix p / 4
  let ep := 20 * atanErr p / 4 + 2
  let ee := atanErr p
  match k with
  | 0 => ⟨w, ee⟩
  | 1 => ⟨atanSmall p 1 4 + w, 2 * ee⟩
  | 2 => ⟨pi4 - atanSmall p 1 3 + w, ep + 2 * ee⟩
  | 3 => ⟨pi4 - atanSmall p 1 7 + w, ep + 2 * ee⟩
  | _ => ⟨pi4 + w, ep + ee⟩

/-- `atan2` の見かけの結果: 有限で 0 でない `y`・`x` の `|atan2(y, x)|` を尺度 `2^-p` で。 -/
def atan2Mag (p : Nat) (my : Nat) (ey : Int) (mx : Nat) (ex : Int) (xneg : Bool) : Fx :=
  let c := min ey ex
  let ay : Nat := my * 2 ^ (ey - c).toNat
  let ax : Nat := mx * 2 ^ (ex - c).toNat
  let small := decide (ay ≤ ax)
  let θ := if small then atanFx p ay ax else atanFx p ax ay
  let pi := piFix p
  let epi := 20 * atanErr p
  -- 第1象限の角: ay ≤ ax なら θ、そうでなければ π/2 - θ
  let φ : Fx := if small then θ else ⟨pi / 2 - θ.v, epi / 2 + 2 + θ.e⟩
  if xneg then ⟨pi - φ.v, epi + φ.e⟩ else φ

/-- 区間 `[lo, hi]`（尺度 `2^-p`）が `margin/64` ULP 広げても同じ値に丸まれば、その値。 -/
def decideMargin (margin : Nat) (p : Nat) (lo hi : Int) : Step :=
  if lo ≤ 0 then .retry
  else
    let A1 := lo.toNat
    let A2 := hi.toNat
    let E : Int := -(p : Int)
    let r := roundDyadic A1 E
    let u := ulpExp r - 6
    if roundShifted A1 E (-(margin : Int)) u = r ∧ roundShifted A2 E margin u = r then .done r
    else
      if ((A2 : Int) - (A1 : Int)) < 2 ^ (u - 2 - E).toNat ∧ E ≤ u - 2 then .near else .retry

/-- `atan2`・`atan` の余白（1/64 ULP 単位で、1/16 ULP）。glibc 2.39 の誤差の上限はどちらも 0.56 ULP（e_atan2.c・s_atan.c の注記）で、
1/2 + 1/16 = 0.5625 より小さい（docs/decisions/2026-12-22-complex-pow-arg.md）。 -/
def atanMargin : Nat := 4

/-- `asin`・`acos` の余白（1/8 ULP。上限を確かめていないので広いまま）。 -/
def decide8 (p : Nat) (lo hi : Int) : Step := decideMargin 8 p lo hi

/-- `atan2(y, x)`（有限）。`y`・`x` がどちらも 0 でないときの値（0 の場合は呼び出し側）。 -/
def atan2Nz (y x : Float.Model) : Option Float.Model :=
  match y.unpack, x.unpack with
  | .finite sy my ey _, .finite sx mx ex _ =>
    let f : Nat → Step := fun p =>
      let r := atan2Mag p my ey mx ex (sx == .negative)
      decideMargin atanMargin p (r.v - r.e) (r.v + r.e)
    match MathOps.ziv f with
    | some r => some (if sy == .negative then -r else r)
    | none => none
  | _, _ => none

end FloatRat

end SpinelSem
