import SpinelSem.StrEditOps

/-!
# ブロックをとる String のメソッドの部品

docs/decisions/2026-12-12-string-blocks.md。CRuby 4.0.4 の string.c（`rb_str_enumerate_lines`・`str_gsub`・`rb_str_sub_bang`）の
振る舞いを、文字の並び（`List Char`）の上の関数に写した。評価器（`Eval.lean` の `blockSendO`・`strBlockO`）が使う。
-/

namespace SpinelSem

/-- `each_line(sep)`・`lines(sep)`（sep は空でない文字の並び）: sep が重ならずに現れるところの後ろで分ける（sep は前の行に残す）。
最後の部分が空なら行にしない。 -/
def charsLinesSep (sep cs : List Char) : List (List Char) :=
  let ps := splitOn sep cs
  let full := ps.dropLast.map (· ++ sep)
  match ps.getLast? with
  | some [] | none => full
  | some p => full ++ [p]

/-- `gsub(t) { ... }` で、t が現れるところで分けた部分。t が空なら、各文字の前後に空の t が現れるとみて、
`""`・各文字・`""` に分ける。部分の数は t が現れる回数（ブロックを呼ぶ回数）より1つ多い。 -/
def gsubPieces (t cs : List Char) : List (List Char) :=
  if t = [] then [] :: (cs.map (fun c => [c]) ++ [[]]) else splitOn t cs

/-- 部分 `p₀, p₁, …` の間に置き換え `r₀, r₁, …` を順に入れてつなぐ（`p₀ r₀ p₁ r₁ … pₙ`）。 -/
def interleave : List (List Char) → List (List Char) → List Char
  | [], _ => []
  | [p], _ => p
  | p :: ps, r :: rs => p ++ r ++ interleave ps rs
  | p :: ps, [] => p ++ interleave ps []

end SpinelSem
