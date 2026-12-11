import SpinelSem.FloatOps

/-!
# Float の隣の値（`next_float`・`prev_float`）

docs/decisions/2026-12-11-float-queries.md。CRuby の `flo_next_float`・`flo_prev_float` は C の `nextafter(x, ±HUGE_VAL)`。
IEEE 754 binary64 のビット列は、符号を除けば値の順に並んでいるので、正の値はビット列に 1 を足し、負の値は 1 を引けば
正の無限大の方向の隣になる（0 は ±0 とも最小の非正規化数、正の無限大と NaN はそのまま）。
`prev_float` は符号を反転した値の `next_float` の符号を反転したもの。
評価器（`Eval.lean` の `floatSendMore`）が使う。
-/

namespace SpinelSem

/-- 正の無限大のビット列。 -/
def posInfBits : UInt64 := 0x7FF0000000000000

/-- 符号のビットだけが立ったビット列（負の値はこれ以上）。 -/
def signBit : UInt64 := 0x8000000000000000

/-- `x.next_float`（`nextafter(x, +∞)`）。 -/
def floatNextUp (x : Float.Model) : Float.Model :=
  if x.isNaN then x
  else if isZero x then Float.Model.ofBits 1
  else if x.toBits = posInfBits then x
  else if x.toBits < signBit then Float.Model.ofBits (x.toBits + 1)
  else Float.Model.ofBits (x.toBits - 1)

/-- `x.prev_float`（`nextafter(x, -∞)`）。 -/
def floatNextDown (x : Float.Model) : Float.Model := -(floatNextUp (-x))

end SpinelSem
