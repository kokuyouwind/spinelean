import SpinelSem.FloatOps

namespace SpinelSem

/-!
# `format`・`String#%` の書式（docs/decisions/2026-12-03-format-print.md）

書式の文字列を読み（`parseFmt`）、整数・Float・文字列を1つずつ書式に合わせて並べる（`fmtIntBody`・`fmtFixed`・`padField`）。
値（`Value`）に依らない部分だけをここに置き、どの値をどの指示子で出すか（型の変換・例外）は `Eval.lean` の `formatE` が決める。

意味論に入れる指示子は `%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%`、フラグは `-`・`0`・`+`・空白、
幅と精度は数字で書いたものだけ。`%e`・`%g`・`%c`・`%p`・`#` フラグ・`*`・`%<name>`・`%{name}`・`1$` などは読まずに
意味論の対象外にする（`parseFmt` が `.error` を返す）。どれも定義の一部で、CRuby / Spinel との一致は差分テスト
（`harness/format_check.rb`）で確かめる。
-/

open Float.Model (UnpackedFloat)

/-- 書式の指示子1つ（`%-08.3d` など）。 -/
structure FmtSpec where
  minus : Bool := false
  zero : Bool := false
  plus : Bool := false
  space : Bool := false
  width : Option Nat := none
  prec : Option Nat := none
  conv : Char
  deriving Repr, DecidableEq

/-- 書式の文字列を分けたもの: そのまま出す文字列か、指示子。 -/
inductive FmtPiece where
  | lit : String → FmtPiece
  | spec : FmtSpec → FmtPiece
  deriving Repr, DecidableEq

/-- 意味論に入れる変換の文字。 -/
def fmtConvs : List Char := ['d', 'i', 'u', 'x', 'X', 'o', 'b', 'f', 's']

/-- 数字の並びを読んで、その値と残りを返す（`acc` はそこまでの値。読んだ桁がなければ `none`）。 -/
def readNat : List Char → Option Nat → Option Nat × List Char
  | c :: cs, acc =>
    if c.isDigit then readNat cs (some ((acc.getD 0) * 10 + (c.toNat - '0'.toNat))) else (acc, c :: cs)
  | [], acc => (acc, [])

/-- フラグを読む。 -/
def readFlags : List Char → FmtSpec → FmtSpec × List Char
  | '-' :: cs, sp => readFlags cs { sp with minus := true }
  | '0' :: cs, sp => readFlags cs { sp with zero := true }
  | '+' :: cs, sp => readFlags cs { sp with plus := true }
  | ' ' :: cs, sp => readFlags cs { sp with space := true }
  | cs, sp => (sp, cs)

/-- `%` の後ろ（フラグ・幅・精度・変換の文字）を読む。 -/
def readSpec (cs : List Char) : Except String (FmtSpec × List Char) :=
  let (sp, cs) := readFlags cs { conv := ' ' }
  let (w, cs) := readNat cs none
  let (p, cs) : Option Nat × List Char :=
    match cs with
    | '.' :: ds => let (p, ds) := readNat ds none; (some (p.getD 0), ds)
    | _ => (none, cs)
  match cs with
  | c :: rest =>
    if c ∈ fmtConvs then .ok ({ sp with width := w, prec := p, conv := c }, rest)
    else .error s!"format directive %{c} (or this flag) is not in the semantics"
  | [] => .error "incomplete format specifier"

/-- 書式の文字列を読む。`acc` はまだ出していないそのままの文字（逆順）。 -/
def parseFmtAux : Nat → List Char → List Char → Except String (List FmtPiece)
  | 0, _, _ => .error "format string too long"
  | _ + 1, [], acc => .ok (if acc.isEmpty then [] else [.lit (String.ofList acc.reverse)])
  | n + 1, '%' :: '%' :: cs, acc => parseFmtAux n cs ('%' :: acc)
  | n + 1, '%' :: cs, acc =>
    match readSpec cs with
    | .ok (sp, rest) =>
      match parseFmtAux n rest [] with
      | .ok ps => .ok ((if acc.isEmpty then [] else [.lit (String.ofList acc.reverse)]) ++ .spec sp :: ps)
      | .error e => .error e
    | .error e => .error e
  | n + 1, c :: cs, acc => parseFmtAux n cs (c :: acc)

/-- 書式の文字列を読む（文字の数だけの fuel で足りる）。 -/
def parseFmt (s : String) : Except String (List FmtPiece) :=
  parseFmtAux (s.length + 1) s.toList []

/-- 空白 `n` 個。 -/
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- 符号 `sign` と本体 `body` を幅に合わせて並べる。`-` なら左に寄せて右に空白、`zeroPad` なら符号の後ろに 0、
どちらでもなければ左に空白。 -/
def padField (minus zeroPad : Bool) (w : Option Nat) (sign body : String) : String :=
  let len := sign.length + body.length
  match w with
  | some w =>
    if w ≤ len then sign ++ body
    else if minus then sign ++ body ++ spaces (w - len)
    else if zeroPad then sign ++ zeros (w - len) ++ body
    else spaces (w - len) ++ sign ++ body
  | none => sign ++ body

/-- 自然数を `base` 進の数字にする（小文字）。 -/
def natDigits (base n : Nat) : String := String.ofList (Nat.toDigits base n)

/-- 符号の文字: 負なら `-`、そうでなければ `+` フラグで `+`、空白フラグで空白。 -/
def signStr (sp : FmtSpec) (neg : Bool) : String :=
  if neg then "-" else if sp.plus then "+" else if sp.space then " " else ""

/-- 整数の指示子（`d`・`i`・`u`・`x`・`X`・`o`・`b`）で整数 `n` を出す。負の数を `+`・空白のフラグなしで
`x`・`o`・`b` に出す形（CRuby は `..f01` のような2の補数の表記）は意味論の対象外（`none`）。
精度は桁数の最小（精度 0 の 0 は数字なし）で、精度があれば `0` フラグは使わない。 -/
def fmtBase (sp : FmtSpec) : Nat := match sp.conv with | 'x' | 'X' => 16 | 'o' => 8 | 'b' => 2 | _ => 10

/-- 整数の指示子で出す、符号を除いた数字の並び（`a` は絶対値）。精度は桁数の最小。 -/
def fmtIntDigits (sp : FmtSpec) (a : Nat) : String :=
  let ds := natDigits (fmtBase sp) a
  let ds := if sp.conv = 'X' then ds.toUpper else ds
  -- 精度 0 で 0 を出すと数字を書かない（C の printf と同じ。`%.0d` の 0 は空、`%+.0d` は `+` だけ）
  match sp.prec with
  | some p => if p = 0 ∧ a = 0 then "" else zeros (p - ds.length) ++ ds
  | none => ds

def fmtInt (sp : FmtSpec) (n : Int) : Option String :=
  if n < 0 ∧ fmtBase sp ≠ 10 ∧ ¬ sp.plus ∧ ¬ sp.space then none
  else some (padField sp.minus (sp.zero && sp.prec.isNone) sp.width (signStr sp (n < 0)) (fmtIntDigits sp n.natAbs))

/-- 自然数 `q` を小数点以下 `p` 桁の固定小数点で書く（`q / 10^p`）。`p = 0` なら小数点を書かない。 -/
def fixedDigits (q : Nat) (p : Nat) : String :=
  let s := toString q
  let s := zeros (p + 1 - s.length) ++ s
  if p = 0 then s else String.ofList (s.toList.take (s.length - p)) ++ "." ++ String.ofList (s.toList.drop (s.length - p))

/-- `m · 2^e · 10^p` を、ちょうど半分なら偶数の方に丸めた自然数（値そのものを正確に丸める。C の printf と同じ）。 -/
def roundScaled (m : Nat) (e : Int) (p : Nat) : Nat :=
  if 0 ≤ e then m * 2 ^ e.toNat * 10 ^ p
  else
    let num := m * 10 ^ p
    let den := 2 ^ (-e).toNat
    let q := num / den
    let r := num % den
    if 2 * r > den ∨ (2 * r = den ∧ q % 2 = 1) then q + 1 else q

/-! ### `%f` の丸め（CRuby の `BSD__dtoa` のモード3）

CRuby の `sprintf` は `%f` の数字を自前の `BSD__dtoa`（David Gay の dtoa を元にしたもの）で作る。桁が 14 以下なら、まず倍精度の
計算で数字を作り（「近道」）、最後の余りが 1/2 から誤差の幅 `eps` より離れていれば、それで決める。幅の中なら
「ちょうど半分」とみなして偶数に寄せる（最後の数字が奇数なら切り上げ、偶数なら正確な計算に回して切り上げない）。
そのため `format("%.2f", 2.675)` は、値そのもの（2.67499999999999982…）を丸めた 2.67 ではなく 2.68 になる。
近道に入らないとき（桁が 15 以上・0 以下・非正規化数）は、値そのものを正確に丸める（ちょうど半分なら偶数）。
Spinel も同じ手順を写している（`sp_float_round_ruby`）。ここでは近道の倍精度の計算を `Float.Model` でそのまま書く。 -/

/-- 倍精度の `10^k`（`k ≤ 22` なら正確）。dtoa の `tens`。 -/
def tenF (k : Nat) : Float.Model := floatLit 1 (k : Int)

/-- dtoa の `bigtens`（`1e16`・`1e32`・`1e64`・`1e128`・`1e256`）。 -/
def bigTenF (i : Nat) : Float.Model := floatLit 1 (16 * 2 ^ i : Nat)

/-- 倍精度の 0 の方への切り捨て（C の `(long)d`。近道では `0 ≤ d < 10^15` の値にだけ使う）。 -/
def fTrunc (d : Float.Model) : Int := (floatToIntWith .trunc d).getD 0

def fltLt (a b : Float.Model) : Bool := Float.Model.lt a b
def fltEq (a b : Float.Model) : Bool := Float.Model.beq a b

/-- 正の正規化数 `x` の10進の指数の見積もり `k`（`floor(log10 x)`）と、それを後で確かめるか（dtoa の `k`・`k_check`）。 -/
def dtoaK (x : Float.Model) : Int × Bool :=
  let bits : Nat := x.toBits.toNat
  let bexp : Nat := (bits / 2 ^ 52) % 2048
  let d2 := Float.Model.ofBits (UInt64.ofNat (bits % 2 ^ 52 + 1023 * 2 ^ 52))
  let i : Int := (bexp : Int) - 1023
  let dsl := (d2 - floatLit 15 (-1)) * floatLit 289529654602168 (-15) + floatLit 1760912590558 (-13) +
    Float.Model.ofInt i * floatLit 301029995663981 (-15)
  let k0 := fTrunc dsl
  let k := if fltLt dsl (Float.Model.ofInt 0) && !fltEq dsl (Float.Model.ofInt k0) then k0 - 1 else k0
  if 0 ≤ k ∧ k ≤ 22 then ((if fltLt x (tenF k.toNat) then k - 1 else k), false) else (k, true)

/-- 近道の結果: 数字が決まった（`q` は値 `× 10^p` を丸めた整数）か、正確な計算に回す（`half` なら「ちょうど半分」とみなして切り上げない）。 -/
inductive QuickRes where
  | done : Nat → QuickRes
  | failed : Bool → QuickRes
  deriving Repr, DecidableEq

/-- `ieps` と倍精度の割る数 `ds` に、`j` のビットに応じて `bigtens` を掛けていく（dtoa のループ）。 -/
def scaleBig : Nat → Nat → Nat → Float.Model → Nat × Float.Model
  | 0, _, ieps, ds => (ieps, ds)
  | n + 1, i, ieps, ds =>
    if (i / 2 ^ (4 - n)) % 2 = 1 then scaleBig n i (ieps + 1) (ds * bigTenF (4 - n)) else scaleBig n i ieps ds

/-- 数字を1つずつ作る（`t` 番目。`acc` はそこまでの数字の並び、`ilim0` は作る数字の数の初めの値で、結果の桁を合わせるのに使う）。 -/
def quickDigits (ilim0 : Nat) : Nat → Nat → Nat → Float.Model → Float.Model → Nat → QuickRes
  | 0, _, _, _, _, _ => .failed false
  | fuel + 1, t, ilim, eps, d, acc =>
    let L := fTrunc d
    let d := d - Float.Model.ofInt L
    let acc := acc * 10 + L.toNat
    -- 余りが 0 になったら、そこで終わる（dtoa の `if (!(d -= L)) ilim = i`）
    let ilim := if fltEq d (Float.Model.ofInt 0) then t else ilim
    if t = ilim then
      let half := floatLit 5 (-1)
      if fltLt (half + eps) d then .done ((acc + 1) * 10 ^ (ilim0 - t))
      else if fltLt d (half - eps) then .done (acc * 10 ^ (ilim0 - t))
      else if L % 2 = 1 then .done ((acc + 1) * 10 ^ (ilim0 - t))
      else .failed true
    else quickDigits ilim0 fuel (t + 1) ilim eps (d * tenF 1) acc

/-- 近道（dtoa の「Try to get by with floating-point arithmetic」）。`x` は正の正規化数、`p` は小数点以下の桁数。 -/
def dtoaQuick (x : Float.Model) (p : Nat) : QuickRes :=
  let (k, kcheck) := dtoaK x
  let ilim : Int := p + k + 1
  if ilim ≤ 0 ∨ 14 < ilim then .failed false
  else
    let (ieps, d) : Nat × Float.Model :=
      if 0 < k then
        let j := k.toNat / 16
        let (d, ieps, j) := if j / 16 % 2 = 1 then (x / bigTenF 4, 3, j % 16) else (x, 2, j)
        let (ieps, ds) := scaleBig 5 j ieps (tenF (k.toNat % 16))
        (ieps, d / ds)
      else if k < 0 then
        let j1 := (-k).toNat
        let (ieps, m) := scaleBig 5 (j1 / 16) 2 (tenF (j1 % 16))
        (ieps, x * m)
      else (2, x)
    let adj := kcheck && fltLt d (Float.Model.ofInt 1)
    if adj ∧ ilim - 1 ≤ 0 then .failed false
    else
      let (ilim, d, ieps) := if adj then (ilim - 1, d * tenF 1, ieps + 1) else (ilim, d, ieps)
      let e := Float.Model.ofInt ieps * d + Float.Model.ofInt 7
      let e := Float.Model.ofBits (e.toBits - UInt64.ofNat (52 * 2 ^ 52))
      let eps := e * tenF (ilim.toNat - 1)
      quickDigits ilim.toNat ilim.toNat 1 ilim.toNat eps d 0

/-- 値 `m · 2^e`（正）の `× 10^p` の床。 -/
def floorScaled (m : Nat) (e : Int) (p : Nat) : Nat :=
  if 0 ≤ e then m * 2 ^ e.toNat * 10 ^ p else m * 10 ^ p / 2 ^ (-e).toNat

/-- 正の有限の値 `x = m · 2^e` を `%.pf` で出すときの、`x × 10^p` を丸めた整数（CRuby の `BSD__dtoa` のモード3）。 -/
def rubyFixedQ (x : Float.Model) (m : Nat) (e : Int) (p : Nat) : Nat :=
  -- 非正規化数は近道に入らない（Spinel も正確に丸める。p が大きいと CRuby は近道に入りうるので、`fmtFixed` が対象外にする）
  if (x.toBits.toNat / 2 ^ 52) % 2048 = 0 then roundScaled m e p
  else
    match dtoaQuick x p with
    | .done q => q
    | .failed true => floorScaled m e p
    | .failed false => roundScaled m e p

/-- `%f` で Float を出す（精度の既定は 6）。無限大と NaN は意味論の対象外（`none`）。`-0.0` は `-` をつける。
非正規化数を 300 桁以上で出すもの（CRuby が近道に入りうる）も対象外。 -/
def fmtFixed (sp : FmtSpec) (f : Float.Model) : Option String :=
  let p := sp.prec.getD 6
  let r : Option (Bool × Nat) :=
    match f.unpack with
    | .notANumber | .infinity _ => none
    | .zero s => some (s == .negative, 0)
    | .finite s m e _ =>
      if (f.toBits.toNat / 2 ^ 52) % 2048 = 0 ∧ 300 ≤ p then none
      else some (s == .negative, rubyFixedQ (Float.Model.abs f) m e p)
  r.map fun (neg, q) => padField sp.minus sp.zero sp.width (signStr sp neg) (fixedDigits q p)

/-- `%f` で整数を出す（精度の既定は 6）。Float にしないので、どんなに大きくても桁は正確。 -/
def fmtFixedInt (sp : FmtSpec) (n : Int) : String :=
  let p := sp.prec.getD 6
  padField sp.minus sp.zero sp.width (signStr sp (n < 0)) (fixedDigits (n.natAbs * 10 ^ p) p)

/-- `%s` で文字列を出す。精度は文字数の最大。`0`・`+`・空白のフラグは使わない。 -/
def fmtStr (sp : FmtSpec) (s : String) : String :=
  let s := match sp.prec with
    | some p => String.ofList (s.toList.take p)
    | none => s
  padField sp.minus false sp.width "" s

end SpinelSem
