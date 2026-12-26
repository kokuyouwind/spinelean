namespace SpinelSem

/-!
# Float（IEEE 754 倍精度）の操作（docs/decisions/2026-11-30-float.md）

Float の値は、Lean 4 のコアにある IEEE 754 binary64 の論理モデル `Float.Model` で表す。
`Float.Model` は外部の C 関数に結びつけない普通の Lean の定義（ビット列と、unpack した形での四則演算・比較・丸め）で、
実行時の `Float`（C の double）とは別物。四則演算は round-to-nearest-even で正しく丸める。

このファイルは、`Float.Model` に無い Ruby の操作を足す:
- Integer と Float の正確な比較（`cmpIntFloat`。CRuby も Spinel も、Integer を double に変換せずに比べる）
- `Float#to_i`・`floor`・`ceil`・`round`（Integer への変換。`floatToIntWith`）
- `Float#to_s`（往復できる最短の10進表記と、Ruby の固定小数点 / 指数表記の切り替え。`floatToS`）

どれも意味論の定義の一部で、CRuby / Spinel との一致は差分テストで確かめる（証明の外の、信頼する基盤ではない）。
-/

open Float.Model (UnpackedFloat)

instance : Repr Float.Model where
  reprPrec f _ := "Float.Model.ofBits " ++ repr f.toBits

/-- Float のリテラル `m × 10^e`（`1.5` は `floatLit 15 (-1)`）。正しく丸める（CRuby・Spinel の strtod と同じ。差分テストで確認）。 -/
def floatLit (m : Nat) (e : Int) : Float.Model := Float.Model.ofScientific m e

/-- Integer を Float にする（`Integer#to_f` と、Integer と Float の混ざった四則演算）。round-to-nearest-even。 -/
def intToFloat (n : Int) : Float.Model := Float.Model.ofInt n

/-- 2 の累乗を掛ける（指数が負なら分母に回す）ための補助: 有限の値 `s · m · 2^e` と整数 `n` を正確に比べる。 -/
def cmpIntFinite (n : Int) (v : Int) (e : Int) : Ordering :=
  if 0 ≤ e then compare n (v * 2 ^ e.toNat) else compare (n * 2 ^ (-e).toNat) v

/-- Integer `n` と Float `f` の正確な比較（`f` と比べて `n` がどちらか）。NaN とは比べられない（`none`）。 -/
def cmpIntFloat (n : Int) (f : Float.Model) : Option Ordering :=
  match f.unpack with
  | .notANumber => none
  | .infinity .positive => some .lt
  | .infinity .negative => some .gt
  | .zero _ => some (compare n 0)
  | .finite s m e _ => some (cmpIntFinite n (s.apply m) e)

/-- Float 同士の IEEE の比較（NaN を含めば `none`、`0.0` と `-0.0` は等しい）。 -/
def cmpFloat (a b : Float.Model) : Option Ordering := a.compare b

/-- 比較の結果を `<`・`<=`・`>`・`>=`・`==` の真偽にする（`none`、つまり NaN を含む比較はすべて false）。 -/
def ordLt (o : Option Ordering) : Bool := o == some .lt
def ordLe (o : Option Ordering) : Bool := o == some .lt || o == some .eq
def ordGt (o : Option Ordering) : Bool := o == some .gt
def ordGe (o : Option Ordering) : Bool := o == some .gt || o == some .eq
def ordEq (o : Option Ordering) : Bool := o == some .eq

/-! ## Integer への変換 -/

/-- Integer への変換の丸め方。 -/
inductive FloatRound where
  /-- `to_i`: 0 の方向へ切り捨て -/
  | trunc
  /-- `floor`: 負の無限大の方向 -/
  | floor
  /-- `ceil`: 正の無限大の方向 -/
  | ceil
  /-- `round`: 最も近い整数、ちょうど半分なら 0 から遠い方（C の `round`） -/
  | round
  deriving Repr, DecidableEq

/-- 有限の値 `v · 2^e`（`v` は符号つきの仮数）を、丸め方 `r` で整数にする。 -/
def roundFinite (r : FloatRound) (v : Int) (e : Int) : Int :=
  if 0 ≤ e then v * 2 ^ e.toNat
  else
    let d : Int := 2 ^ (-e).toNat
    match r with
    | .floor => v.fdiv d
    | .ceil => -((-v).fdiv d)
    | .trunc => if 0 ≤ v then v.fdiv d else -((-v).fdiv d)
    -- |v| / d + 1/2 の床を、符号を戻して返す
    | .round => if 0 ≤ v then (2 * v + d).fdiv (2 * d) else -((2 * (-v) + d).fdiv (2 * d))

/-- Float を丸め方 `r` で Integer にする。NaN と無限大は `none`（Ruby は FloatDomainError）。`-0.0` は 0。 -/
def floatToIntWith (r : FloatRound) (f : Float.Model) : Option Int :=
  match f.unpack with
  | .notANumber | .infinity _ => none
  | .zero _ => some 0
  | .finite s m e _ => some (roundFinite r (s.apply m) e)

/-- FloatDomainError のメッセージ（`NaN`・`Infinity`・`-Infinity`）。 -/
def floatDomainMsg (f : Float.Model) : String :=
  match f.unpack with
  | .infinity .negative => "-Infinity"
  | .infinity .positive => "Infinity"
  | _ => "NaN"

/-! ## `Float#to_s`

正の有限の値 `x = m · 2^e` について、往復できる（`floatLit` で読み直すと同じ値になる）最短の10進の数字の並びを求める。
桁数 `k = 1, 2, …` の順に、`x` を挟む `k` 桁の2つの10進数（切り捨てと切り上げ）のうち往復できるものを探し、
両方なら `x` に近い方（等距離なら最後の桁が偶数の方）を選ぶ。往復できる `k` 桁の数があれば、`x` を挟む2つのどちらかは
往復できる（読み直して `x` になる範囲は `x` を含む区間なので）。17桁あれば必ず往復できる。
これは CRuby の `Float#to_s`（David Gay の dtoa のモード0）と Spinel（`sp_float_shortest`）が出す数字の並びと
同じになるはずのもので、一致は差分テスト（`harness/float_check.rb`）で確かめる。 -/

/-- `x / 10^j`（`x = m · 2^e`）を分子・分母の自然数の組で表す。 -/
def scaledFrac (m : Nat) (e : Int) (j : Int) : Nat × Nat :=
  (m * 2 ^ e.toNat * 10 ^ (-j).toNat, 2 ^ (-e).toNat * 10 ^ j.toNat)

/-- `10^p ≤ m · 2^e` か。 -/
def pow10Le (m : Nat) (e : Int) (p : Int) : Bool :=
  let (n, d) := scaledFrac m e p
  d ≤ n

/-- `10^p ≤ x < 10^(p+1)` となる `p`（`x = m · 2^e > 0`）。`log10 2 ≈ 0.30103` で見積もって、前後に直す。 -/
def decExp (m : Nat) (e : Int) : Int :=
  let l : Int := (Nat.log2 m : Int) + e
  let p0 : Int := (l * 30103).fdiv 100000
  -- 見積もりの誤差は 1 以内だが、念のため 2 回ずつ直す
  let p1 := if pow10Le m e (p0 + 1) then p0 + 1 else p0
  let p2 := if pow10Le m e (p1 + 1) then p1 + 1 else p1
  let p3 := if pow10Le m e p2 then p2 else p2 - 1
  if pow10Le m e p3 then p3 else p3 - 1

/-- `q · 10^j` を読み直すと（正の）`f` になるか。 -/
def roundTrips (f : Float.Model) (q : Nat) (j : Int) : Bool := floatLit q j == f

/-- 桁数 `k` から 17 までで、往復できる最短の `q · 10^j` を探す（`p` は `decExp`）。見つからなければ `none`（起こらない）。 -/
def shortestFrom (f : Float.Model) (m : Nat) (e : Int) (p : Int) : Nat → Nat → Option (Nat × Int)
  | 0, _ => none
  | n + 1, k =>
    let j : Int := p - k + 1
    let (num, den) := scaledFrac m e j
    let q := num / den
    let r := num % den
    let lo := roundTrips f q j
    let hi := roundTrips f (q + 1) j
    if lo && hi then
      if 2 * r < den then some (q, j)
      else if 2 * r > den then some (q + 1, j)
      else if q % 2 = 0 then some (q, j) else some (q + 1, j)
    else if lo then some (q, j)
    else if hi then some (q + 1, j)
    else shortestFrom f m e p n (k + 1)

/-- 10進の数字の並びの末尾の 0 を落とす（`q · 10^j` の形のまま）。 -/
def stripZeros : Nat → Nat × Int → Nat × Int
  | 0, qj => qj
  | n + 1, (q, j) => if q ≠ 0 ∧ q % 10 = 0 then stripZeros n (q / 10, j + 1) else (q, j)

/-- 正の有限の値 `m · 2^e`（`f`）の、最短の数字の並びと、小数点の位置 `decpt`（固定小数点で書いたときに小数点の前に来る桁数）。 -/
def shortestDigits (f : Float.Model) (m : Nat) (e : Int) : String × Int :=
  let p := decExp m e
  let (q, j) := stripZeros 40 ((shortestFrom f m e p 17 1).getD (m, 0))
  let ds := toString q
  (ds, ds.length + j)

/-- `n` 個の `0`。 -/
def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

/-- 数字の並び `ds` と小数点の位置 `decpt` を、Ruby の `Float#to_s` の形にする。
- `0 < decpt` で、整数部が15桁以下か小数部がある: 固定小数点（`123.45`、`100.0`）
- `-4 < decpt ≤ 0`: `0.000123`
- それ以外: 指数表記（`1.0e+16`、`1.2345e-05`。指数は2桁以上） -/
def layoutDigits (ds : String) (decpt : Int) : String :=
  let cs := ds.toList
  let dlen : Int := cs.length
  if 0 < decpt ∧ (decpt ≤ 15 ∨ decpt < dlen) then
    if decpt < dlen then
      String.ofList (cs.take decpt.toNat) ++ "." ++ String.ofList (cs.drop decpt.toNat)
    else ds ++ zeros (decpt - dlen).toNat ++ ".0"
  else if decpt ≤ 0 ∧ -4 < decpt then
    "0." ++ zeros (-decpt).toNat ++ ds
  else
    let x := decpt - 1
    let mant := String.ofList (cs.take 1) ++ "." ++ (if dlen = 1 then "0" else String.ofList (cs.drop 1))
    let ex := toString x.natAbs
    mant ++ "e" ++ (if 0 ≤ x then "+" else "-") ++ (if x.natAbs < 10 then "0" ++ ex else ex)

/-- `Float#to_s`（`puts` と式展開も使う）。 -/
def floatToS (f : Float.Model) : String :=
  match f.unpack with
  | .notANumber => "NaN"
  | .infinity .positive => "Infinity"
  | .infinity .negative => "-Infinity"
  | .zero .positive => "0.0"
  | .zero .negative => "-0.0"
  | .finite s m e _ =>
    let (ds, decpt) := shortestDigits (Float.Model.pack (.finite .positive m e (by assumption))) m e
    (match s with | .negative => "-" | .positive => "") ++ layoutDigits ds decpt

/-! ## `Float#%`（docs/decisions/2026-11-30-float-mod-round.md）

CRuby の `flodivmod`（numeric.c）と同じ手順:
1. 右辺が NaN なら NaN
2. 右辺が 0（`0.0` か `-0.0`）なら ZeroDivisionError（Ruby 4.0。`none` で表す）
3. 左辺が 0 か、右辺だけが無限大なら `mod = x`。それ以外は C の `fmod(x, y)`
4. `y * mod < 0` なら `mod + y`（ここだけ丸めが起こる）

C の `fmod` は正確（`x - n·y`、`n` は `x / y` を 0 の方向に切り捨てた整数。結果は必ず倍精度で表せる）なので、
有限の値どうしでは整数の剰余で計算する。 -/

/-- 倍精度が 0（`0.0` か `-0.0`）か。 -/
def isZero (f : Float.Model) : Bool :=
  match f.unpack with
  | .zero _ => true
  | _ => false

/-- 倍精度の `+0.0`。 -/
def posZero : Float.Model := Float.Model.pack (.zero .positive)

/-- 符号 `s` と整数の仮数 `n`・2の指数 `e` から倍精度を作る（`n = 0` なら符号 `s` の 0）。表せる値なら正確。 -/
def ofSignedMant (s : UnpackedFloat.Sign) (n : Int) (e : Int) : Float.Model :=
  Float.Model.pack (Float.Model.UnpackedFloat.normalize Float.Model.Format.binary64 n e s)

/-- 有限で 0 でない `sx · mx · 2^ex` を `my · 2^ey` で割った余り（C の `fmod`。符号は左辺に従う）。 -/
def fmodFinite (sx : UnpackedFloat.Sign) (mx : Nat) (ex : Int) (my : Nat) (ey : Int) : Float.Model :=
  let e := min ex ey
  let a := mx * 2 ^ (ex - e).toNat
  let b := my * 2 ^ (ey - e).toNat
  ofSignedMant sx (sx.apply (a % b : Nat)) e

/-- C の `fmod(x, y)`（`y` が 0・NaN でないときだけ使う）。左辺が無限大か NaN なら NaN。 -/
def cFmod (x y : Float.Model) : Float.Model :=
  match x.unpack, y.unpack with
  | .zero _, _ => x
  | .finite _ _ _ _, .infinity _ => x
  | .finite sx mx ex _, .finite _ my ey _ => fmodFinite sx mx ex my ey
  | _, _ => Float.Model.nan

/-- 符号の合わせ方。CRuby は `y * mod < 0` を倍精度の積で調べるので、積が 0 にアンダーフローすると合わせない
（`-1000000.0 % 7.1e-247` が負になる）。Spinel は符号を直接比べる（`mod != 0 && (mod < 0) != (y < 0)`）。
両者が違うのは、積がアンダーフローする場合だけ。 -/
def modNeedsAdjust (cruby : Bool) (m y : Float.Model) : Bool :=
  if cruby then Float.Model.lt (y * m) posZero
  else !isZero m && (Float.Model.lt m posZero != Float.Model.lt y posZero)

/-- `Float#%`（と `Integer % Float`・`Float % Integer`。Integer は先に倍精度にする）。
右辺が 0 なら `none`（ZeroDivisionError）。`cruby` は符号の合わせ方（`modNeedsAdjust`）。 -/
def floatMod (cruby : Bool) (x y : Float.Model) : Option Float.Model :=
  match y.unpack with
  | .notANumber => some y
  | .zero _ => none
  | _ =>
    let m := cFmod x y
    if modNeedsAdjust cruby m y then some (m + y) else some m

/-! ## `Float#round(ndigits)`

CRuby の `flo_round`（numeric.c）:
- `ndigits = 0`: 引数なしの `round` と同じ
- `ndigits < 0`: `to_i`（0 の方向）してから、Integer として 10^(-ndigits) の倍数に丸める（ちょうど半分は 0 から遠い方。
  `rb_int_round`）。正確な整数の計算なので、値は「正確な値を四捨五入した整数」と同じ
- `ndigits > 0`: 0・無限大・NaN はそのまま。`frexp` の指数 `binexp` で、桁が倍精度の精度を超えるならそのまま
  （`float_round_overflow`）、小さすぎるなら `0.0`（`float_round_underflow`）。それ以外は
  `s = 10^ndigits` として `round_half_up(x, s) / s`（下の `roundHalfUp`）。`10^ndigits` が倍精度で正確でない桁数では
  CRuby は有理数で計算する（`rb_flo_round_by_rational`）が、そこは意味論の対象外（`none`）にする -/

/-- C の `round`（倍精度のまま。ちょうど半分は 0 から遠い方。`-0.3` は `-0.0`）。 -/
def cRound (f : Float.Model) : Float.Model :=
  match f.unpack with
  | .finite s m e _ => ofSignedMant s (roundFinite .round (s.apply m) e) 0
  | _ => f

/-- `frexp` の指数: `2^(binexp-1) ≤ |x| < 2^binexp`（有限で 0 でない値 `m · 2^e`）。 -/
def frexpExp (m : Nat) (e : Int) : Int := (Nat.log2 m : Int) + 1 + e

/-- `float_round_overflow`（C の `/` は 0 の方向の割り算なので `Int.tdiv`）。`DBL_DIG + 2 = 17`。 -/
def roundOverflow (nd binexp : Int) : Bool :=
  decide (17 - (if 0 < binexp then binexp.tdiv 4 else binexp.tdiv 3 - 1) ≤ nd)

/-- `float_round_underflow`。 -/
def roundUnderflow (nd binexp : Int) : Bool :=
  decide (nd < -(if 0 < binexp then binexp.tdiv 3 + 1 else binexp.tdiv 4))

/-- `0.5` と `1.0`（倍精度で正確）。 -/
def half : Float.Model := floatLit 5 (-1)
def one : Float.Model := floatLit 1 0

/-- CRuby の `round_half_up(x, s)`: `x · s` を C の `round` で丸め、その丸めが `x · s` の積の誤差で一つずれたときに直す
（`2.675.round(2)` が `2.68` になる理由）。 -/
def roundHalfUp (x s : Float.Model) : Float.Model :=
  let f := cRound (x * s)
  if Float.Model.lt posZero x then
    if Float.Model.le ((f + half) / s) x then f + one else f
  else
    if Float.Model.le x ((f - half) / s) then f - one else f

/-- CRuby が `10^n` を倍精度で計算する桁数の上限（`ndigits > 14` は有理数で計算する。`rb_flo_round_by_rational`）。 -/
def maxScaledDigits : Int := 14

/-! ### 15 桁以上: CRuby の `rb_flo_round_by_rational`（docs/decisions/2026-12-01-do-while-round15.md）

`nurat_to_f(nurat_round_n(float_to_r(x)))`:
1. `float_to_r`: 倍精度の正確な値の有理数
2. `f_round_common` と `nurat_round_half_up`: `q = round_half_up(x · 10^nd)`（正確な整数。ちょうど半分は 0 から遠い方）、
   `q / 10^nd` を約分した有理数 `a / b`
3. `nurat_to_double` → `rb_int_fdiv_double(a, b)`: 分子・分母が Fixnum か Bignum かで計算が変わる（下の `intFdivDouble`）。
   どの経路も「正確な `a / b` を正しく丸めた値」とは限らない（Fixnum の分子が 2^53 を超えると倍精度に直す時点で丸まる。
   Bignum の割り算は分母を 64 ビットに切り詰めてから割る）ので、CRuby の計算の手順をそのまま写す。

Bignum の桁（BDIGIT）は 32 ビット（`SIZEOF_INT * 2 <= SIZEOF_LONG_LONG` の環境。x86_64 の CRuby はこれ）、
Fixnum は `-2^62 ≤ n < 2^62`、`big2dbl` は最近接偶数への丸め（`intToFloat` と同じ）として写す。 -/

/-- 自然数のビット長（0 なら 0）。 -/
def bitLen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- CRuby の Fixnum の範囲（64 ビット環境）。 -/
def isFixnum (n : Int) : Bool := decide (-(2 ^ 62) ≤ n ∧ n < 2 ^ 62)

/-- C の `ldexp(d, l)`（`d · 2^l` を倍精度に丸める。非正規化数になるときだけ丸めが起きる）。 -/
def ldexpF (d : Float.Model) (l : Int) : Float.Model :=
  match d.unpack with
  | .finite s m e _ => ofSignedMant s (s.apply m) (e + l)
  | _ => d

/-- CRuby の `big_fdiv_int(x, y)`（bignum.c）: 分母 `y` を上位 64 ビットに切り詰め（`ey` だけ右にずらす。足りなければ左に）、
分子 `x` を 128 ビット前後にそろえて（`ex`）から 0 の方向に割り、商を倍精度にして `2^(ex - ey)` 倍する。
右にずらすのは `>>` と同じ床関数の割り算（負の分子でも）、割り算は 0 の方向（`bigdivrem`）。 -/
def bigFdivInt (x y : Int) : Float.Model :=
  let ey : Int := (bitLen y.natAbs : Int) - 64
  let y' : Int := if 0 < ey then y.fdiv (2 ^ ey.toNat) else y * 2 ^ (-ey).toNat
  let ex0 : Int := (bitLen x.natAbs : Int) - 128
  let ex : Int := if 32 < ex0 then ex0 - 32 else if 0 < ex0 then 0 else ex0
  let x' : Int := if 0 < ex then x.fdiv (2 ^ ex.toNat) else x * 2 ^ (-ex).toNat
  ldexpF (intToFloat (x'.tdiv y')) (ex - ey)

/-- CRuby の `rb_int_fdiv_double(a, b)`（`b ≠ 0`、約分済み）:
- 分子が Fixnum: 分母が Fixnum で大きさが `2^53` 未満なら `(double)a / (double)b`（`fix_fdiv_double`）、それ以外は `big_fdiv_int`
- 分子が Bignum: 分母が Fixnum なら `big2dbl(a) / (double)b`（`big2dbl(a)` が無限大なら `big_fdiv_int`）、
  分母も Bignum なら `big_fdiv_int`（`rb_big_fdiv_double`） -/
def intFdivDouble (a b : Int) : Float.Model :=
  if isFixnum a then
    if isFixnum b && decide (b.natAbs < 2 ^ 53) then intToFloat a / intToFloat b else bigFdivInt a b
  else if isFixnum b then
    match (intToFloat a).unpack with
    | .infinity _ => bigFdivInt a b
    | _ => intToFloat a / intToFloat b
  else bigFdivInt a b

/-- 有理数 `n / d`（`d > 0`）を整数に丸める。ちょうど半分は 0 から遠い方（`nurat_round_half_up`）。 -/
def ratRoundHalfUp (n : Int) (d : Nat) : Int :=
  if 0 ≤ n then (2 * n + d).fdiv (2 * d) else -((2 * (-n) + d).fdiv (2 * d))

/-- `Float#round(nd)` の有理数の経路（有限で 0 でない `sign · m · 2^e`）。 -/
def floatRoundRational (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (nd : Nat) : Float.Model :=
  let num : Int := s.apply (m * 2 ^ e.toNat * 10 ^ nd : Nat)
  let q := ratRoundHalfUp num (2 ^ (-e).toNat)
  let g := Nat.gcd q.natAbs (10 ^ nd)
  intFdivDouble (q / g) (10 ^ nd / g)

/-- `Float#round(nd)`（`nd > 0`）が有理数の経路に入るか（有限で 0 でなく、桁がはみ出さず、`nd ≥ 15`）。 -/
def usesRationalRound (f : Float.Model) (nd : Int) : Bool :=
  match f.unpack with
  | .finite _ m e _ =>
    let binexp := frexpExp m e
    !roundOverflow nd binexp && !roundUnderflow nd binexp && decide (maxScaledDigits < nd)
  | _ => false

/-- `Float#round(nd)`（`nd > 0`）。`nd ≤ 14` は倍精度の `round_half_up`、15 以上は有理数の経路。 -/
def floatRoundDigits (f : Float.Model) (nd : Int) : Float.Model :=
  match f.unpack with
  | .finite s m e _ =>
    let binexp := frexpExp m e
    if roundOverflow nd binexp then f
    else if roundUnderflow nd binexp then posZero
    else if maxScaledDigits < nd then floatRoundRational s m e nd.toNat
    else
      let s := intToFloat (10 ^ nd.toNat)
      roundHalfUp f s / s
  | _ => f

/-- Spinel が 15 桁以上の丸めで使う計算（`sp_prec_decimal_op`）: 値を10進で正確に書き、`nd` 桁で切って丸め（`q`）、`q / 10^nd` に最も近い
倍精度を返す。CRuby は同じ所を倍精度の掛け算（`floor`・`ceil`）や分子と分母の割り算（`round`）で計算するので、最後の桁が違うことがある。
0 になったときの符号は残らない。 -/
def floatDecimalRound (r : FloatRound) (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (nd : Nat) : Float.Model :=
  let num : Int := s.apply (m * 2 ^ e.toNat * 10 ^ nd : Nat)
  let den : Nat := 2 ^ (-e).toNat
  let q : Int :=
    match r with
    | .floor => num.fdiv den
    | .ceil => -((-num).fdiv den)
    | .round => ratRoundHalfUp num den
    | .trunc => num.tdiv den
  if q = 0 then posZero
  else if q < 0 then -(floatLit q.natAbs (-nd))
  else floatLit q.natAbs (-nd)

/-- Spinel の、15 桁以上の `Float#round(nd)`・`floor(nd)`・`ceil(nd)`（`sp_float_prec_op`）。有限でない値は、`round` ではそのまま、`floor`・`ceil` では
桁がはみ出さない間（17 桁まで）FloatDomainError になるので `none`。 -/
def floatRoundSpinel (r : FloatRound) (f : Float.Model) (nd : Int) : Option Float.Model :=
  match f.unpack with
  | .finite s m e _ =>
    let binexp := frexpExp m e
    let small := roundUnderflow nd binexp &&
      match r with
      | .floor => Float.Model.lt posZero f
      | .ceil => Float.Model.lt f posZero
      | _ => true
    some (if roundOverflow nd binexp then f else if small then posZero else floatDecimalRound r s m e nd.toNat)
  | _ => match r with
    | .floor | .ceil => if roundOverflow nd 0 then some f else none
    | _ => some f

/-- 10^10 以上の整数 `n` を C の `%-.10g` で書いた形（10桁に最近接偶数で丸め、後ろの 0 を落とす: `1e+30`・`9.223372037e+18`）。 -/
def natG10 (n : Nat) : String :=
  let k := (toString n).length
  let u := 10 ^ (k - 10)
  let q := n / u
  let r := 2 * (n % u)
  let q := if u < r || (r == u && q % 2 == 1) then q + 1 else q
  let e := if 10 ^ 10 ≤ q then k else k - 1
  let ds := (((toString q).toList.reverse).dropWhile (· == '0')).reverse
  let frac := ds.drop 1
  String.ofList (ds.take 1 ++ (if frac.isEmpty then [] else '.' :: frac)) ++ "e+" ++ toString e

/-! ## `Float#floor(ndigits)` / `Float#ceil(ndigits)`

CRuby の `rb_float_floor` / `rb_float_ceil`（numeric.c）。`ndigits > 0` のときは `round(ndigits)` と同じ `frexp` の判定
（`float_round_overflow` ならそのまま、小さすぎるなら `0.0`。ただし floor は正の値だけ、ceil は負の値だけ）のあと、
`s = 10^ndigits` として
- floor: `mul = floor(x · s)`、`res = (mul + 1) / s` が `x` を超えるなら `mul / s`、超えなければ `res`
  （`x · s` の丸めで1つ下にずれた `mul` を上に直す。`4.35.floor(2)` が `4.34` でなく `4.35` になる理由）
- ceil: `ceil(x · s) / s`（直さない）
CRuby は `10^ndigits` を C の `pow` で求めるので、`10^ndigits` が倍精度で正確な `ndigits ≤ 22` だけを扱い、それより大きい桁数は
意味論の対象外（`none`）にする（Spinel も同じ式で計算する。`lib/sp_core.c` の `sp_float_prec_op`）。 -/

/-- C の `floor` / `ceil` / `round`（倍精度のまま。`ceil(-0.4)` は `-0.0`）。 -/
def cRoundWith (r : FloatRound) (f : Float.Model) : Float.Model :=
  match f.unpack with
  | .finite s m e _ => ofSignedMant s (roundFinite r (s.apply m) e) 0
  | _ => f

/-- `10^n` が倍精度で正確な上限（`5^22 < 2^53`）。 -/
def maxFloorDigits : Int := 22

/-- `Float#floor(nd)`（`ceil = false`）/ `Float#ceil(nd)`（`ceil = true`）の `nd > 0` の場合。
`none` は意味論の対象外（`nd` が 23 以上で、`10^nd` が倍精度で正確でない場合）。 -/
def floatFloorCeilDigits (ceil : Bool) (f : Float.Model) (nd : Int) : Option Float.Model :=
  match f.unpack with
  | .finite _ m e _ =>
    let binexp := frexpExp m e
    if roundOverflow nd binexp then some f
    else if roundUnderflow nd binexp &&
        (if ceil then Float.Model.lt f posZero else Float.Model.lt posZero f) then some posZero
    else if maxFloorDigits < nd then none
    else
      let s := intToFloat (10 ^ nd.toNat)
      if ceil then some (cRoundWith .ceil (f * s) / s)
      else
        let mul := cRoundWith .floor (f * s)
        let res := (mul + one) / s
        some (if Float.Model.lt f res then mul / s else res)
  | _ => some f

/-- Integer `n` 以下で最大の `10^k` の倍数（CRuby の `rb_int_floor`）。 -/
def intFloorPow10 (n : Int) (k : Nat) : Int := n.fdiv (10 ^ k) * 10 ^ k

/-- Integer `n` 以上で最小の `10^k` の倍数（CRuby の `rb_int_ceil`）。 -/
def intCeilPow10 (n : Int) (k : Nat) : Int := -((-n).fdiv (10 ^ k) * 10 ^ k)

/-- Integer を `10^k`（`k > 0`）の倍数に丸める（ちょうど半分は 0 から遠い方。CRuby の `rb_int_round` の `half: :up`）。 -/
def intRoundPow10 (n : Int) (k : Nat) : Int :=
  let d : Int := 10 ^ k
  if 0 ≤ n then (n + d / 2).fdiv d * d else -(((-n) + d / 2).fdiv d * d)

/-- 倍精度が `-0.0` か。 -/
def isNegZero (f : Float.Model) : Bool :=
  match f.unpack with
  | .zero .negative => true
  | _ => false

/-! ## Float の `step`（docs/decisions/2026-12-02-float-step.md）

CRuby 4.0.4 の `ruby_float_step_size`・`ruby_float_step`（numeric.c）を倍精度の演算のまま写す。回数を先に計算し、
`i` 回目の値は足し込まずに `i * unit + beg` で計算する（終わりを越えたら終わりの値にする）。 -/

/-- C の `DBL_EPSILON`（`2^-52`。10進で正確に `5^52 × 10^-52`）。 -/
def dblEpsilon : Float.Model := floatLit (5 ^ 52) (-52)

/-- 倍精度の `1.0`・`0.5`・`+Infinity`。 -/
def floatOne : Float.Model := floatLit 1 0
def floatHalf : Float.Model := floatLit 5 (-1)

/-- C の `floor`（倍精度のまま）。NaN と無限大はそのまま。有限の値の床は整数で、倍精度で正確に表せる
（`-0.5` の床は `-1.0`。`-0.0` は `+0.0` になるが、ここでは比べるだけなので違いは出ない）。 -/
def floatFloor (f : Float.Model) : Float.Model :=
  match floatToIntWith .floor f with
  | some k => intToFloat k
  | none => f

/-- C の真偽値を倍精度にする（`1.0` か `0.0`）。 -/
def boolToFloat (b : Bool) : Float.Model := if b then floatOne else posZero

/-- `ruby_float_step_size(beg, end, unit, excl)`: `beg.step(end, unit)` が渡す値の数（倍精度）。
`unit` が 0 なら無限大、無限大なら `beg` を1回渡すかどうか（1 か 0）。NaN が絡むと NaN（1回も渡さない）。 -/
def floatStepSize (beg fin unit : Float.Model) (excl : Bool) : Float.Model :=
  if isZero unit then Float.Model.inf
  else if unit.isInf then
    boolToFloat (if Float.Model.lt posZero unit then Float.Model.le beg fin else Float.Model.le fin beg)
  else
    let n := (fin - beg) / unit
    let err0 := (Float.Model.abs beg + Float.Model.abs fin + Float.Model.abs (fin - beg)) / Float.Model.abs unit * dblEpsilon
    let err := if Float.Model.lt floatHalf err0 then floatHalf else err0
    if excl then
      if Float.Model.le n posZero then posZero
      else
        let n1 := if Float.Model.lt n floatOne then posZero else floatFloor (n - err)
        let d := (n1 + floatOne) * unit + beg
        let n2 := if Float.Model.lt beg fin then (if Float.Model.lt d fin then n1 + floatOne else n1)
          else if Float.Model.lt fin beg then (if Float.Model.lt fin d then n1 + floatOne else n1) else n1
        n2 + floatOne
    else
      if Float.Model.lt n posZero then posZero
      else
        let n1 := floatFloor (n + err)
        let d := (n1 + floatOne) * unit + beg
        let n2 := if Float.Model.lt beg fin then (if Float.Model.le d fin then n1 + floatOne else n1)
          else if Float.Model.lt fin beg then (if Float.Model.le fin d then n1 + floatOne else n1) else n1
        n2 + floatOne

/-- `ruby_float_step` の `i` 回目の値（`i` が回数 `n` より小さいとき）。`unit` が無限大なら `beg` を1回だけ
（`n` が 0 でなければ）、0 ならいつも `beg`（`step` は先に ArgumentError にするので使わない）。そうでなければ `i * unit + beg`（`i` は倍精度にしてから掛ける）を、終わりを越えたら終わりの値にする。 -/
def floatStepAt (beg fin unit n : Float.Model) (i : Nat) : Option Float.Model :=
  if unit.isInf then (if i = 0 && !isZero n then some beg else none)
  else if isZero unit then some beg
  else if Float.Model.lt (intToFloat i) n then
    let d := intToFloat i * unit + beg
    some (if (if Float.Model.le posZero unit then Float.Model.lt fin d else Float.Model.lt d fin) then fin else d)
  else none


end SpinelSem
