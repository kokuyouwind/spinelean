-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_first_last.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayFirstLast

open SpinelSem

/-- `def split_at(xs, n)` -/
def «split_at» : MethodDef where
  name := "split_at"
  params := ["xs", "n"]
  body := (.arr [(.send (.var "xs") "first" [(.var "n")]), (.send (.var "xs") "last" [(.binop .sub (.send (.var "xs") "size" []) (.var "n"))])])

/-- `def ends(xs, k)` -/
def «ends» : MethodDef where
  name := "ends"
  params := ["xs", "k"]
  body := (.arr [(.send (.var "xs") "first" [(.var "k")]), (.send (.var "xs") "last" [(.var "k")])])

/-- `tests/programs/array_first_last.rb` のプログラム全体。 -/
def program : Program := [
  .defn «split_at»,
  .defn «ends»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "split_at" [(.var "a"), (.int 2)])]),
  .expr (.pOut [(.call "split_at" [(.var "a"), (.int 0)])]),
  .expr (.pOut [(.call "split_at" [(.var "a"), (.int 5)])]),
  .expr (.pOut [(.call "split_at" [(.arr []), (.int 0)])]),
  .expr (.pOut [(.call "ends" [(.var "a"), (.int 2)])]),
  .expr (.pOut [(.call "ends" [(.var "a"), (.int 9)])]),
  .expr (.pOut [(.call "ends" [(.arr [(.str "x")]), (.int 0)])]),
  .expr (.pOut [(.var "a")]),
  .expr (.rescue (.call "split_at" [(.var "a"), (.int 6)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ArrayFirstLast

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayFirstLast.Code

open SpinelSem

/-- `def split_at(xs, n)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `n`）。 -/
def «split_at» (call : Callee) : RubyM Value := do
  arrLit [← dispatch call (← var "xs") "first" [← var "n"], ← dispatch call (← var "xs") "last" [← binop .sub (← dispatch call (← var "xs") "size" []) (← var "n")]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «split_at_eq» (call : Callee) : denote call ArrayFirstLast.«split_at».body = «split_at» call := by
  simp only [ArrayFirstLast.«split_at», «split_at», denote_unfold] <;> rfl

/-- `def ends(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «ends» (call : Callee) : RubyM Value := do
  arrLit [← dispatch call (← var "xs") "first" [← var "k"], ← dispatch call (← var "xs") "last" [← var "k"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ends_eq» (call : Callee) : denote call ArrayFirstLast.«ends».body = «ends» call := by
  simp only [ArrayFirstLast.«ends», «ends», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayFirstLast.Code
