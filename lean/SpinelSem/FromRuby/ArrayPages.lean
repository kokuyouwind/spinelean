-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_pages.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayPages

open SpinelSem

/-- `def page(items, pg, k)` -/
def «page» : MethodDef where
  name := "page"
  params := ["items", "pg", "k"]
  body := (.send (.var "items") "[]" [(.binop .mul (.var "pg") (.var "k")), (.var "k")])

/-- `def merge_lists(a, b)` -/
def «merge_lists» : MethodDef where
  name := "merge_lists"
  params := ["a", "b"]
  body := (.send (.var "a") "|" [(.var "b")])

/-- `def ruler(n)` -/
def «ruler» : MethodDef where
  name := "ruler"
  params := ["n"]
  body := (.binop .mul (.arr [(.str "-")]) (.var "n"))

/-- `tests/programs/array_pages.rb` のプログラム全体。 -/
def program : Program := [
  .defn «page»,
  .defn «merge_lists»,
  .defn «ruler»,
  .expr (.assign "items" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.pOut [(.call "page" [(.var "items"), (.int 0), (.int 3)])]),
  .expr (.pOut [(.call "page" [(.var "items"), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "page" [(.var "items"), (.int 3), (.int 3)])]),
  .expr (.pOut [(.call "merge_lists" [(.arr [(.int 1), (.int 2), (.int 3)]), (.arr [(.int 2), (.int 5)])])]),
  .expr (.pOut [(.send (.call "ruler" [(.int 3)]) "join" [])]),
  .expr (.pOut [(.send (.send (.var "items") "difference" [(.arr [(.int 1), (.int 9)])]) "uniq" [])]),
  .expr (.pOut [(.send (.arr [(.arr [(.int 1), (.int 2)]), (.arr [(.int 3), (.int 4)]), (.arr [(.int 5), (.int 6)])]) "transpose" [])]),
  .expr (.pOut [(.send (.send (.arr [(.int 1), (.int 2)]) "product" [(.arr [(.int 3), (.int 4)])]) "flatten" [])]),
  .expr (.pOut [(.send (.var "items") "fetch" [(.int (-1))]), (.send (.var "items") "values_at" [(.int 0), (.int 2), (.int 20)])]),
  .expr (.assign "q" (.send (.var "items") "drop" [(.int 0)])),
  .expr (.pOut [(.send (.var "q") "slice!" [(.int 1), (.int 3)]), (.var "q")]),
  .expr (.pOut [(.send (.var "q") "delete_at" [(.int 0)]), (.send (.var "q") "compact!" []), (.send (.var "q") "sort!" []), (.send (.var "q") "uniq!" [])]),
  .expr (.pOut [(.send (.var "items") "rindex" [(.int 1)]), (.send (.var "items") "at" [(.int (-2))]), (.send (.var "items") "drop" [(.int 5)])])]

end SpinelSem.FromRuby.ArrayPages

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayPages.Code

open SpinelSem

/-- `def page(items, pg, k)` を翻訳した Lean のコード（引数はローカル変数 `items`, `pg`, `k`）。 -/
def «page» (call : Callee) : RubyM Value := do
  dispatch call (← var "items") "[]" [← binop .mul (← var "pg") (← var "k"), ← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «page_eq» (call : Callee) : denote call ArrayPages.«page».body = «page» call := by
  simp only [ArrayPages.«page», «page», denote_unfold] <;> rfl

/-- `def merge_lists(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «merge_lists» (call : Callee) : RubyM Value := do
  dispatch call (← var "a") "|" [← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «merge_lists_eq» (call : Callee) : denote call ArrayPages.«merge_lists».body = «merge_lists» call := by
  simp only [ArrayPages.«merge_lists», «merge_lists», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def ruler(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «ruler» (call : Callee) : RubyM Value := do
  binop .mul (← arrLit [← strLit "-"]) (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ruler_eq» (call : Callee) : denote call ArrayPages.«ruler».body = «ruler» call := by
  simp only [ArrayPages.«ruler», «ruler», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayPages.Code
