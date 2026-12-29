-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/seat_rows.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SeatRows

open SpinelSem

/-- `def seats(n)` -/
def «seats» : MethodDef where
  name := "seats"
  params := ["n"]
  body := (.send .nil "%conv" [(.str "%array_new"), (.var "n")])

/-- `def report(n)` -/
def «report» : MethodDef where
  name := "report"
  params := ["n"]
  body := (.rescue (.seq (.assign "row" (.call "seats" [(.var "n")])) (.puts [(.interp [(.send (.var "row") "size" []), (.str " seats: "), (.send (.var "row") "inspect" [])])])) [{ classes := ["ArgumentError", "TypeError", "RangeError"], var := some (.var "e") }] [(.seq (.send .nil "%range_rescue" [(.var "e")]) (.puts [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])]))])

/-- `tests/programs/seat_rows.rb` のプログラム全体。 -/
def program : Program := [
  .defn «seats»,
  .defn «report»,
  .expr (.call "report" [(.int 3)]),
  .expr (.call "report" [(.int 0)]),
  .expr (.call "report" [(.int (-1))]),
  .expr (.call "report" [(.str "12")]),
  .expr (.call "report" [(.float 29 (-1))]),
  .expr (.call "report" [.nil]),
  .expr (.call "report" [(.send (.int 2) "**" [(.int 62)])]),
  .expr (.call "report" [(.int 9223372036854775808)])]

end SpinelSem.FromRuby.SeatRows

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SeatRows.Code

open SpinelSem

/-- `def seats(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «seats» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%array_new", ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «seats_eq» (call : Callee) : denote call SeatRows.«seats».body = «seats» call := by
  simp only [SeatRows.«seats», «seats», denote_unfold] <;> rfl

/-- `def report(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «report» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← assign "row" (← call "seats" [← var "n"])
    puts [← interp [← dispatch call (← var "row") "size" [], ← strLit " seats: ", ← dispatch call (← var "row") "inspect" []]]
  ) [{ classes := ["ArgumentError", "TypeError", "RangeError"], var := some (.var "e") }] [
    (do
      let _ ← dispatch call .nil "%range_rescue" [← var "e"]
      puts [← interp [← dispatch call .nil "%conv" [← strLit "%class", ← var "e"], ← strLit ": ", ← dispatch call (← var "e") "message" []]]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «report_eq» (call : Callee) : denote call SeatRows.«report».body = «report» call := by
  simp only [SeatRows.«report», «report», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SeatRows.Code
