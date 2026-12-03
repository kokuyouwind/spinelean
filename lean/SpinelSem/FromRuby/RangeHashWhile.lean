-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_hash_while.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeHashWhile

open SpinelSem

/-- `def below_prefix_r(lo, hi, t)` -/
def «below_prefix_r» : MethodDef where
  name := "below_prefix_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "take_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.var "t")))

/-- `def from_r(lo, hi, t)` -/
def «from_r» : MethodDef where
  name := "from_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "drop_while" [] ["x"] ["x"] (.binop .lt (.var "x") (.var "t")))

/-- `def val_over_prefix(h, t)` -/
def «val_over_prefix» : MethodDef where
  name := "val_over_prefix"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "take_while" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `def after_val_over(h, t)` -/
def «after_val_over» : MethodDef where
  name := "after_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "drop_while" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `def index_of_r(lo, hi, n)` -/
def «index_of_r» : MethodDef where
  name := "index_of_r"
  params := ["lo", "hi", "n"]
  body := (.send (.range (.var "lo") (.var "hi") false) "find_index" [(.var "n")])

/-- `tests/programs/range_hash_while.rb` のプログラム全体。 -/
def program : Program := [
  .defn «below_prefix_r»,
  .defn «from_r»,
  .defn «val_over_prefix»,
  .defn «after_val_over»,
  .defn «index_of_r»,
  .expr (.pOut [(.call "below_prefix_r" [(.int 1), (.int 10), (.int 4)])]),
  .expr (.pOut [(.call "below_prefix_r" [(.int 1), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "below_prefix_r" [(.int 5), (.int 9), (.int 2)])]),
  .expr (.pOut [(.call "below_prefix_r" [(.int 5), (.int 1), (.int 9)])]),
  .expr (.pOut [(.call "from_r" [(.int 1), (.int 10), (.int 7)])]),
  .expr (.pOut [(.call "from_r" [(.int 1), (.int 3), (.int 9)])]),
  .expr (.pOut [(.call "from_r" [(.int 5), (.int 9), (.int 2)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 30), (.int 3), (.int 2), (.int 4), (.int 40)])),
  .expr (.pOut [(.call "val_over_prefix" [(.var "h"), (.int 5)])]),
  .expr (.pOut [(.call "val_over_prefix" [(.var "h"), (.int 50)])]),
  .expr (.pOut [(.call "val_over_prefix" [(.hash [.nil]), (.int 0)])]),
  .expr (.pOut [(.call "after_val_over" [(.var "h"), (.int 5)])]),
  .expr (.pOut [(.call "after_val_over" [(.var "h"), (.int 1)])]),
  .expr (.pOut [(.call "after_val_over" [(.var "h"), (.int 50)])]),
  .expr (.pOut [(.call "index_of_r" [(.int 3), (.int 9), (.int 5)])]),
  .expr (.pOut [(.call "index_of_r" [(.int 3), (.int 9), (.int 10)])]),
  .expr (.pOut [(.call "index_of_r" [(.int 3), (.int 9), (.int 3)])]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 6) true) "take_while" [] ["x"] ["x"] (.send (.var "x") "odd?" []))]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 6) true) "drop_while" [] ["x"] ["x"] (.send (.var "x") "odd?" []))]),
  .expr (.pOut [(.send (.range (.int 1) (.int 4) false) "find_index" [(.float 20 (-1))])]),
  .expr (.pOut [(.send (.range (.int 1) (.int 4) false) "find_index" [.nil])])]

end SpinelSem.FromRuby.RangeHashWhile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeHashWhile.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def below_prefix_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «below_prefix_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "take_while" [] (blockM ["x"] ["x"] (do
    binop .lt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «below_prefix_r_eq» (call : Callee) : denote call RangeHashWhile.«below_prefix_r».body = «below_prefix_r» call := by
  simp only [RangeHashWhile.«below_prefix_r», «below_prefix_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def from_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «from_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "drop_while" [] (blockM ["x"] ["x"] (do
    binop .lt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «from_r_eq» (call : Callee) : denote call RangeHashWhile.«from_r».body = «from_r» call := by
  simp only [RangeHashWhile.«from_r», «from_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def val_over_prefix(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «val_over_prefix» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "take_while" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «val_over_prefix_eq» (call : Callee) : denote call RangeHashWhile.«val_over_prefix».body = «val_over_prefix» call := by
  simp only [RangeHashWhile.«val_over_prefix», «val_over_prefix», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def after_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «after_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "drop_while" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «after_val_over_eq» (call : Callee) : denote call RangeHashWhile.«after_val_over».body = «after_val_over» call := by
  simp only [RangeHashWhile.«after_val_over», «after_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_of_r(lo, hi, n)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `n`）。 -/
def «index_of_r» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "lo") (← var "hi")) "find_index" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_of_r_eq» (call : Callee) : denote call RangeHashWhile.«index_of_r».body = «index_of_r» call := by
  simp only [RangeHashWhile.«index_of_r», «index_of_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.RangeHashWhile.Code
