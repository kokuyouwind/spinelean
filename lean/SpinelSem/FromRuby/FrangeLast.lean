-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/frange_last.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FrangeLast

open SpinelSem

/-- `def tail(f, n)` -/
def «tail» : MethodDef where
  name := "tail"
  params := ["f", "n"]
  body := (.send (.range (.int 1) (.var "f") false) "last" [(.var "n")])

/-- `def tail_ex(f, n)` -/
def «tail_ex» : MethodDef where
  name := "tail_ex"
  params := ["f", "n"]
  body := (.send (.range (.int 0) (.var "f") true) "last" [(.var "n")])

/-- `tests/programs/frange_last.rb` のプログラム全体。 -/
def program : Program := [
  .defn «tail»,
  .defn «tail_ex»,
  .expr (.pOut [(.call "tail" [(.float 25 (-1)), (.int 1)])]),
  .expr (.pOut [(.call "tail" [(.float 25 (-1)), (.int 2)])]),
  .expr (.pOut [(.call "tail" [(.float 25 (-1)), (.int 5)])]),
  .expr (.pOut [(.call "tail" [(.float 40 (-1)), (.int 3)])]),
  .expr (.pOut [(.call "tail" [(.float 5 (-1)), (.int 2)])]),
  .expr (.pOut [(.call "tail_ex" [(.float 30 (-1)), (.int 2)])]),
  .expr (.pOut [(.call "tail_ex" [(.float 35 (-1)), (.int 0)])]),
  .expr (.assign "x" (.send (.range (.int (-2)) (.float 15 (-1)) false) "last" [(.int 3)])),
  .expr (.pOut [(.var "x")]),
  .expr (.rescue (.call "tail" [(.float 25 (-1)), (.int (-1))]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.interp [(.str "error: "), (.send (.var "e") "message" [])])])])]

end SpinelSem.FromRuby.FrangeLast

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FrangeLast.Code

open SpinelSem

/-- `def tail(f, n)` を翻訳した Lean のコード（引数はローカル変数 `f`, `n`）。 -/
def «tail» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "f")) "last" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tail_eq» (call : Callee) : denote call FrangeLast.«tail».body = «tail» call := by
  simp only [FrangeLast.«tail», «tail», denote_unfold] <;> rfl

/-- `def tail_ex(f, n)` を翻訳した Lean のコード（引数はローカル変数 `f`, `n`）。 -/
def «tail_ex» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM true (← lit 0) (← var "f")) "last" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tail_ex_eq» (call : Callee) : denote call FrangeLast.«tail_ex».body = «tail_ex» call := by
  simp only [FrangeLast.«tail_ex», «tail_ex», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FrangeLast.Code
