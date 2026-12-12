-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_block_pages.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayBlockPages

open SpinelSem

/-- `def bump(scores)` -/
def «bump» : MethodDef where
  name := "bump"
  params := ["scores"]
  body := (.sendBlock (.var "scores") "map!" [] ["x"] ["x"] (.binop .add (.binop .mul (.var "x") (.int 2)) (.int 1)))

/-- `def keep_even(xs)` -/
def «keep_even» : MethodDef where
  name := "keep_even"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "select!" [] ["x"] ["x"] (.send (.var "x") "even?" []))

/-- `def pairs_within(xs, t)` -/
def «pairs_within» : MethodDef where
  name := "pairs_within"
  params := ["xs", "t"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "combination" [(.int 2)] ["c"] ["c"] (.ite (.binop .le (.binop .add (.send (.var "c") "[]" [(.int 0)]) (.send (.var "c") "[]" [(.int 1)])) (.var "t")) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n")))

/-- `tests/programs/array_block_pages.rb` のプログラム全体。 -/
def program : Program := [
  .defn «bump»,
  .defn «keep_even»,
  .defn «pairs_within»,
  .expr (.assign "a" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.pOut [(.call "bump" [(.var "a")]), (.var "a")]),
  .expr (.assign "b" (.arr [(.int 2), (.int 4), (.int 6)])),
  .expr (.pOut [(.call "keep_even" [(.var "b")]), (.call "keep_even" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)])])]),
  .expr (.assign "c" (.arr [(.int 5), (.int 2), (.int 8), (.int 1), (.int 9)])),
  .expr (.pOut [(.sendBlock (.var "c") "reject!" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 6))), (.var "c")]),
  .expr (.pOut [(.sendBlock (.var "c") "delete_if" [] ["x"] ["x"] (.binop .eq (.var "x") (.int 2))), (.sendBlock (.var "c") "keep_if" [] ["x"] ["x"] (.binop .lt (.var "x") (.int 5)))]),
  .expr (.assign "d" (.arr [(.int 10), (.int 20), (.int 30)])),
  .expr (.sendBlock (.var "d") "each_index" [] ["i"] ["i"] (.printOut [(.var "i"), (.str ":"), (.send (.var "d") "[]" [(.var "i")]), (.str " ")])),
  .expr (.puts []),
  .expr (.assign "e" (.arr [(.int 3), (.int 1), (.int 2)])),
  .expr (.pOut [(.sendBlock (.var "e") "sort_by!" [] ["x"] ["x"] (.neg (.var "x"))), (.var "e")]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 2), (.int 3), (.int 2), (.int 1)]) "rindex" [] ["x"] ["x"] (.binop .eq (.var "x") (.int 2)))]),
  .expr (.assign "f" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.sendBlock (.var "f") "uniq!" [] ["x"] ["x"] (.binop .mod (.var "x") (.int 3))), (.var "f")]),
  .expr (.pOut [(.sendBlock (.arr [(.int 4), (.int 7), (.int 2)]) "min" [] ["x", "y"] ["x", "y"] (.send (.var "x") "<=>" [(.var "y")])), (.sendBlock (.arr [(.int 4), (.int 7), (.int 2)]) "max" [] ["x", "y"] ["x", "y"] (.send (.binop .mod (.var "x") (.int 4)) "<=>" [(.binop .mod (.var "y") (.int 4))]))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 1), (.int 3), (.int 5), (.int 7), (.int 9)]) "bsearch" [] ["x"] ["x"] (.binop .ge (.var "x") (.int 4))), (.sendBlock (.arr [(.int 1), (.int 3), (.int 5), (.int 7), (.int 9)]) "bsearch_index" [] ["x"] ["x"] (.send (.int 7) "<=>" [(.var "x")]))]),
  .expr (.pOut [(.call "pairs_within" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.int 5)])]),
  .expr (.assign "g" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.sendBlock (.var "g") "select!" [] ["x"] ["x"] (.seq (.ite (.binop .eq (.var "x") (.int 4)) (.brk (.int 0)) .nil) (.send (.var "x") "odd?" []))), (.var "g")]),
  .expr (.sendBlock (.arr [(.int 1), (.int 2), (.int 3)]) "permutation" [(.int 2)] ["q"] ["q"] (.printOut [(.send (.var "q") "join" []), (.str " ")])),
  .expr (.puts [])]

end SpinelSem.FromRuby.ArrayBlockPages

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayBlockPages.Code

open SpinelSem

/-- `def bump(scores)` を翻訳した Lean のコード（引数はローカル変数 `scores`）。 -/
def «bump» (call : Callee) : RubyM Value := do
  sendBlock call (← var "scores") "map!" [] (blockM ["x"] ["x"] (do
    binop .add (← binop .mul (← var "x") (← lit 2)) (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bump_eq» (call : Callee) : denote call ArrayBlockPages.«bump».body = «bump» call := by
  simp only [ArrayBlockPages.«bump», «bump», denote_unfold] <;> rfl

/-- `def keep_even(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «keep_even» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "select!" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "x") "even?" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «keep_even_eq» (call : Callee) : denote call ArrayBlockPages.«keep_even».body = «keep_even» call := by
  simp only [ArrayBlockPages.«keep_even», «keep_even», denote_unfold] <;> rfl

/-- `def pairs_within(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «pairs_within» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "xs") "combination" [← lit 2] (blockM ["c"] ["c"] (do
    if (← binop .le (← binop .add (← dispatch call (← var "c") "[]" [← lit 0]) (← dispatch call (← var "c") "[]" [← lit 1])) (← var "t")).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pairs_within_eq» (call : Callee) : denote call ArrayBlockPages.«pairs_within».body = «pairs_within» call := by
  simp only [ArrayBlockPages.«pairs_within», «pairs_within», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayBlockPages.Code
