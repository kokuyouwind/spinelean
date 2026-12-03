-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_hash_find.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeHashFind

open SpinelSem

/-- `def first_over_r(lo, hi, t)` -/
def «first_over_r» : MethodDef where
  name := "first_over_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "find" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def any_over_r(lo, hi, t)` -/
def «any_over_r» : MethodDef where
  name := "any_over_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "any?" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def first_val_over(h, t)` -/
def «first_val_over» : MethodDef where
  name := "first_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "find" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `def any_val_over(h, t)` -/
def «any_val_over» : MethodDef where
  name := "any_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "any?" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `tests/programs/range_hash_find.rb` のプログラム全体。 -/
def program : Program := [
  .defn «first_over_r»,
  .defn «any_over_r»,
  .defn «first_val_over»,
  .defn «any_val_over»,
  .expr (.pOut [(.call "first_over_r" [(.int 1), (.int 10), (.int 7)])]),
  .expr (.pOut [(.call "first_over_r" [(.int 1), (.int 5), (.int 7)])]),
  .expr (.pOut [(.call "any_over_r" [(.int 1), (.int 10), (.int 7)])]),
  .expr (.pOut [(.call "any_over_r" [(.int 1), (.int 5), (.int 7)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 30), (.int 3), (.int 20)])),
  .expr (.pOut [(.call "first_val_over" [(.var "h"), (.int 15)])]),
  .expr (.pOut [(.call "first_val_over" [(.var "h"), (.int 40)])]),
  .expr (.pOut [(.call "any_val_over" [(.var "h"), (.int 25)])]),
  .expr (.pOut [(.call "any_val_over" [(.var "h"), (.int 40)])])]

end SpinelSem.FromRuby.RangeHashFind

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeHashFind.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def first_over_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «first_over_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "find" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_over_r_eq» (call : Callee) : denote call RangeHashFind.«first_over_r».body = «first_over_r» call := by
  simp only [RangeHashFind.«first_over_r», «first_over_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def any_over_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «any_over_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "any?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_over_r_eq» (call : Callee) : denote call RangeHashFind.«any_over_r».body = «any_over_r» call := by
  simp only [RangeHashFind.«any_over_r», «any_over_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def first_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «first_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "find" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_val_over_eq» (call : Callee) : denote call RangeHashFind.«first_val_over».body = «first_val_over» call := by
  simp only [RangeHashFind.«first_val_over», «first_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def any_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «any_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "any?" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_val_over_eq» (call : Callee) : denote call RangeHashFind.«any_val_over».body = «any_val_over» call := by
  simp only [RangeHashFind.«any_val_over», «any_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.RangeHashFind.Code
