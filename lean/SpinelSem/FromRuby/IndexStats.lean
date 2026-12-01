-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/index_stats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.IndexStats

open SpinelSem

/-- `def even_pos_sum(xs)` -/
def «even_pos_sum» : MethodDef where
  name := "even_pos_sum"
  params := ["xs"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.var "xs") "each_with_index" [] ["x", "i"] ["x", "i"] (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.assign "s" (.binop .add (.var "s") (.var "x"))) .nil)) (.var "s")))

/-- `def weighted_sum(xs)` -/
def «weighted_sum» : MethodDef where
  name := "weighted_sum"
  params := ["xs"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.var "xs") "each_with_index" [] ["x", "i"] ["x", "i"] (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i"))))) (.var "t")))

/-- `def index_at_least(xs, t)` -/
def «index_at_least» : MethodDef where
  name := "index_at_least"
  params := ["xs", "t"]
  body := (.seq (.sendBlock (.var "xs") "each_with_index" [] ["x", "i"] ["x", "i"] (.ite (.binop .ge (.var "x") (.var "t")) (.ret (.var "i")) .nil)) .nil)

/-- `def last_index(xs)` -/
def «last_index» : MethodDef where
  name := "last_index"
  params := ["xs"]
  body := (.seq (.assign "h" (.hash [.nil])) (.seq (.sendBlock (.var "xs") "each_with_index" [] ["x", "i"] ["x", "i"] (.send (.var "h") "[]=" [(.var "x"), (.var "i")])) (.var "h")))

/-- `tests/programs/index_stats.rb` のプログラム全体。 -/
def program : Program := [
  .defn «even_pos_sum»,
  .defn «weighted_sum»,
  .defn «index_at_least»,
  .defn «last_index»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.puts [(.call "even_pos_sum" [(.var "xs")])]),
  .expr (.puts [(.call "weighted_sum" [(.var "xs")])]),
  .expr (.puts [(.call "index_at_least" [(.var "xs"), (.int 5)])]),
  .expr (.puts [(.binop .eq (.call "index_at_least" [(.var "xs"), (.int 10)]) .nil)]),
  .expr (.puts [(.call "last_index" [(.var "xs")])]),
  .expr (.puts [(.hash [.nil, (.str "one"), (.int 1), (.str "two"), (.send (.arr [(.float 1 (-1)), (.float 2 (-1)), (.float 3 (-1))]) "sum" []), (.str "none"), .nil])])]

end SpinelSem.FromRuby.IndexStats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.IndexStats.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def even_pos_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «even_pos_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then
      assign "s" (← binop .add (← var "s") (← var "x"))
    else
      pure .nil
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «even_pos_sum_eq» (call : Callee) : denote call IndexStats.«even_pos_sum».body = «even_pos_sum» call := by
  simp only [IndexStats.«even_pos_sum», «even_pos_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def weighted_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «weighted_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «weighted_sum_eq» (call : Callee) : denote call IndexStats.«weighted_sum».body = «weighted_sum» call := by
  simp only [IndexStats.«weighted_sum», «weighted_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_at_least(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «index_at_least» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    if (← binop .ge (← var "x") (← var "t")).truthy then
      returnM (← var "i")
    else
      pure .nil
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_at_least_eq» (call : Callee) : denote call IndexStats.«index_at_least».body = «index_at_least» call := by
  simp only [IndexStats.«index_at_least», «index_at_least», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def last_index(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «last_index» (call : Callee) : RubyM Value := do
  let _ ← assign "h" (← hashLit [.nil])
  let _ ← sendBlock call (← var "xs") "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    dispatch call (← var "h") "[]=" [← var "x", ← var "i"]
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_index_eq» (call : Callee) : denote call IndexStats.«last_index».body = «last_index» call := by
  simp only [IndexStats.«last_index», «last_index», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.IndexStats.Code
