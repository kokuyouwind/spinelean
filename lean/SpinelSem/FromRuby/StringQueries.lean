-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_queries.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringQueries

open SpinelSem

/-- `def clean(line)` -/
def «clean» : MethodDef where
  name := "clean"
  params := ["line"]
  body := (.seq (.assign "t" (.send (.var "line") "strip" [])) (.ite (.send (.var "t") "start_with?" [(.str "#")]) .nil (.var "t")))

/-- `def pad_num(s, w)` -/
def «pad_num» : MethodDef where
  name := "pad_num"
  params := ["s", "w"]
  body := (.send (.var "s") "rjust" [(.var "w"), (.str "0")])

/-- `def label(sym)` -/
def «label» : MethodDef where
  name := "label"
  params := ["sym"]
  body := (.send (.send (.var "sym") "name" []) "capitalize" [])

/-- `tests/programs/string_queries.rb` のプログラム全体。 -/
def program : Program := [
  .defn «clean»,
  .defn «pad_num»,
  .defn «label»,
  .expr (.pOut [(.call "clean" [(.str "  hello world \x0d\n")])]),
  .expr (.pOut [(.call "clean" [(.str "\t# comment")])]),
  .expr (.pOut [(.call "pad_num" [(.str "42"), (.int 5)])]),
  .expr (.pOut [(.call "pad_num" [(.str "12345"), (.int 3)])]),
  .expr (.pOut [(.call "label" [(.sym "user_name")])])]

end SpinelSem.FromRuby.StringQueries

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringQueries.Code

open SpinelSem

/-- `def clean(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «clean» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "line") "strip" [])
  if (← dispatch call (← var "t") "start_with?" [← strLit "#"]).truthy then
    pure .nil
  else
    var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clean_eq» (call : Callee) : denote call StringQueries.«clean».body = «clean» call := by
  simp only [StringQueries.«clean», «clean», denote_unfold] <;> rfl

/-- `def pad_num(s, w)` を翻訳した Lean のコード（引数はローカル変数 `s`, `w`）。 -/
def «pad_num» (call : Callee) : RubyM Value := do
  dispatch call (← var "s") "rjust" [← var "w", ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pad_num_eq» (call : Callee) : denote call StringQueries.«pad_num».body = «pad_num» call := by
  simp only [StringQueries.«pad_num», «pad_num», denote_unfold] <;> rfl

/-- `def label(sym)` を翻訳した Lean のコード（引数はローカル変数 `sym`）。 -/
def «label» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "sym") "name" []) "capitalize" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «label_eq» (call : Callee) : denote call StringQueries.«label».body = «label» call := by
  simp only [StringQueries.«label», «label», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringQueries.Code
