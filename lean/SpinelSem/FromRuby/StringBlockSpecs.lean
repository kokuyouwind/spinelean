-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_block_specs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringBlockSpecs

open SpinelSem

/-- `def byte_sum(s)` -/
def «byte_sum» : MethodDef where
  name := "byte_sum"
  params := ["s"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "s") "each_byte" [] ["b"] ["b"] (.assign "t" (.binop .add (.var "t") (.var "b")))) (.var "t")))

/-- `def line_count(s)` -/
def «line_count» : MethodDef where
  name := "line_count"
  params := ["s"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "s") "each_line" [] ["l"] ["l"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `def bracket(s, t)` -/
def «bracket» : MethodDef where
  name := "bracket"
  params := ["s", "t"]
  body := (.sendBlock (.var "s") "gsub" [(.var "t")] ["m"] ["m"] (.binop .add (.binop .add (.str "[") (.var "m")) (.str "]")))

/-- `tests/programs/string_block_specs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «byte_sum»,
  .defn «line_count»,
  .defn «bracket»,
  .expr (.pOut [(.call "byte_sum" [(.str "abc")])]),
  .expr (.pOut [(.binop .eq (.binop .mod (.call "byte_sum" [(.str "hello")]) (.int 65536)) (.send (.str "hello") "sum" []))]),
  .expr (.pOut [(.call "line_count" [(.str "a\nb\n\nc")])]),
  .expr (.pOut [(.call "line_count" [(.str "")])]),
  .expr (.pOut [(.call "bracket" [(.str "hello"), (.str "l")])]),
  .expr (.pOut [(.binop .eq (.call "bracket" [(.str "hello"), (.str "l")]) (.send (.str "hello") "gsub" [(.str "l"), (.str "[l]")]))]),
  .expr (.pOut [(.call "bracket" [(.str "ab"), (.str "")])])]

end SpinelSem.FromRuby.StringBlockSpecs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringBlockSpecs.Code

open SpinelSem

/-- `def byte_sum(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «byte_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "s") "each_byte" [] (blockM ["b"] ["b"] (do
    assign "t" (← binop .add (← var "t") (← var "b"))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «byte_sum_eq» (call : Callee) : denote call StringBlockSpecs.«byte_sum».body = «byte_sum» call := by
  simp only [StringBlockSpecs.«byte_sum», «byte_sum», denote_unfold] <;> rfl

/-- `def line_count(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «line_count» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "s") "each_line" [] (blockM ["l"] ["l"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «line_count_eq» (call : Callee) : denote call StringBlockSpecs.«line_count».body = «line_count» call := by
  simp only [StringBlockSpecs.«line_count», «line_count», denote_unfold] <;> rfl

/-- `def bracket(s, t)` を翻訳した Lean のコード（引数はローカル変数 `s`, `t`）。 -/
def «bracket» (call : Callee) : RubyM Value := do
  sendBlock call (← var "s") "gsub" [← var "t"] (blockM ["m"] ["m"] (do
    binop .add (← binop .add (← strLit "[") (← var "m")) (← strLit "]")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bracket_eq» (call : Callee) : denote call StringBlockSpecs.«bracket».body = «bracket» call := by
  simp only [StringBlockSpecs.«bracket», «bracket», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringBlockSpecs.Code
