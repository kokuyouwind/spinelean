/-!
# Integer のビット演算（2の補数の無限の列としての Int）

docs/decisions/2026-12-11-int-bits.md。CRuby の `Integer#&`・`|`・`^`・`<<`・`>>`・`[]`・`bit_length` は、負の数を
上の桁に 1 が無限に続く2の補数として扱う。core の Lean には `Int` の `&&&`・`|||`・`^^^` がないので、
`Int.ofNat m`（0 以上）と `Int.negSucc m`（`-(m+1)`、ビットを反転すると m）の組み合わせごとに `Nat` の演算に写して定める。
評価器（`Eval.lean` の `intSendMore`）が使う。式は実行でき、`decide +kernel` でも計算できる（`Nat` のビット演算は
カーネルが速く計算する）。
-/

namespace SpinelSem

/-- `m & ~n`（m にあって n にないビット）。`m &&& n` は m の部分なので引き算で書ける。 -/
def natAndNot (m n : Nat) : Nat := m - (m &&& n)

/-- `a & b`。負の数 `-(m+1)` はビットを反転すると m なので、`~m & ~n = ~(m | n)` などで Nat に写す。 -/
def intAnd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (natAndNot m n)
  | .negSucc m, .ofNat n => .ofNat (natAndNot n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- `a | b`。 -/
def intOr : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (natAndNot n m)
  | .negSucc m, .ofNat n => .negSucc (natAndNot m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- `a ^ b`。 -/
def intXor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- `n << k`（k が負なら右へ `-k`）。右は床除算（`Int.shiftRight`）、左は `n * 2^k`。 -/
def intShift (n k : Int) : Int := if 0 ≤ k then n <<< k.toNat else n >>> (-k).toNat

/-- `n[i]`: i 桁目のビット（0 か 1）。負の i は 0。 -/
def intBit (n i : Int) : Int := if i < 0 then 0 else (n >>> i.toNat) % 2

/-- 0 以上の m を表すのに要るビットの数（0 は 0）。 -/
def natBitLength (m : Nat) : Nat := if m = 0 then 0 else m.log2 + 1

/-- `n.bit_length`: 符号のビットを除いたビットの数。負の数 `-(m+1)` は反転した m の長さ。 -/
def intBitLength : Int → Nat
  | .ofNat m => natBitLength m
  | .negSucc m => natBitLength m

end SpinelSem
