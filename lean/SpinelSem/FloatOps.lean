namespace SpinelSem

/-!
# Float（IEEE 754 倍精度）の操作（BalasRuby 段階6。docs/decisions/2026-11-30-float.md）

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

end SpinelSem
