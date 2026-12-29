-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/number_lines.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.NumberLines

open SpinelSem

/-- `def second_line(head, body)` -/
def «second_line» : MethodDef where
  name := "second_line"
  params := ["head", "body"]
  body := (.seq (.assign "lines" (.arr [(.var "head"), (.var "body")])) (.seq (.assign "numbering" (.send (.var "lines") "map!" [])) (.seq (.sendBlock (.var "numbering") "with_index" [(.int 10)] ["line", "i"] ["line", "i"] (.interp [(.var "i"), (.str ": "), (.var "line")])) (.send (.var "lines") "[]" [(.int 1)]))))

/-- `def before_numbering(head, body)` -/
def «before_numbering» : MethodDef where
  name := "before_numbering"
  params := ["head", "body"]
  body := (.seq (.assign "lines" (.arr [(.var "head"), (.var "body")])) (.seq (.assign "numbering" (.send (.var "lines") "map!" [])) (.seq (.assign "before" (.send (.var "lines") "[]" [(.int 1)])) (.seq (.sendBlock (.var "numbering") "with_index" [(.int 10)] ["line", "i"] ["line", "i"] (.interp [(.var "i"), (.str ": "), (.var "line")])) (.var "before")))))

/-- `tests/programs/number_lines.rb` のプログラム全体。 -/
def program : Program := [
  .defn «second_line»,
  .defn «before_numbering»,
  .expr (.puts [(.call "second_line" [(.str "def add(a, b)"), (.str "  a + b")])]),
  .expr (.puts [(.call "before_numbering" [(.str "def add(a, b)"), (.str "  a + b")])])]

end SpinelSem.FromRuby.NumberLines

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.NumberLines.Code

open SpinelSem

/-- `def second_line(head, body)` を翻訳した Lean のコード（引数はローカル変数 `head`, `body`）。 -/
def «second_line» (call : Callee) : RubyM Value := do
  let _ ← assign "lines" (← arrLit [← var "head", ← var "body"])
  let _ ← assign "numbering" (← dispatch call (← var "lines") "map!" [])
  let _ ← sendBlock call (← var "numbering") "with_index" [← lit 10] (blockM ["line", "i"] ["line", "i"] (do
    interp [← var "i", ← strLit ": ", ← var "line"]
  ))
  dispatch call (← var "lines") "[]" [← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «second_line_eq» (call : Callee) : denote call NumberLines.«second_line».body = «second_line» call := by
  simp only [NumberLines.«second_line», «second_line», denote_unfold] <;> rfl

/-- `def before_numbering(head, body)` を翻訳した Lean のコード（引数はローカル変数 `head`, `body`）。 -/
def «before_numbering» (call : Callee) : RubyM Value := do
  let _ ← assign "lines" (← arrLit [← var "head", ← var "body"])
  let _ ← assign "numbering" (← dispatch call (← var "lines") "map!" [])
  let _ ← assign "before" (← dispatch call (← var "lines") "[]" [← lit 1])
  let _ ← sendBlock call (← var "numbering") "with_index" [← lit 10] (blockM ["line", "i"] ["line", "i"] (do
    interp [← var "i", ← strLit ": ", ← var "line"]
  ))
  var "before"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «before_numbering_eq» (call : Callee) : denote call NumberLines.«before_numbering».body = «before_numbering» call := by
  simp only [NumberLines.«before_numbering», «before_numbering», denote_unfold] <;> rfl

end SpinelSem.FromRuby.NumberLines.Code
