-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/all_none_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AllNoneIndex

open SpinelSem

/-- `def all_over(xs, t)` -/
def «all_over» : MethodDef where
  name := "all_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "all?" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def none_over(xs, t)` -/
def «none_over» : MethodDef where
  name := "none_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "none?" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def index_over(xs, t)` -/
def «index_over» : MethodDef where
  name := "index_over"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "find_index" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def all_over_r(lo, hi, t)` -/
def «all_over_r» : MethodDef where
  name := "all_over_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "all?" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def index_over_r(lo, hi, t)` -/
def «index_over_r» : MethodDef where
  name := "index_over_r"
  params := ["lo", "hi", "t"]
  body := (.sendBlock (.range (.var "lo") (.var "hi") false) "find_index" [] ["x"] ["x"] (.binop .gt (.var "x") (.var "t")))

/-- `def all_val_over(h, t)` -/
def «all_val_over» : MethodDef where
  name := "all_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "all?" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `def none_val_over(h, t)` -/
def «none_val_over» : MethodDef where
  name := "none_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "none?" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `def index_val_over(h, t)` -/
def «index_val_over» : MethodDef where
  name := "index_val_over"
  params := ["h", "t"]
  body := (.sendBlock (.var "h") "find_index" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.var "t")))

/-- `tests/programs/all_none_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «all_over»,
  .defn «none_over»,
  .defn «index_over»,
  .defn «all_over_r»,
  .defn «index_over_r»,
  .defn «all_val_over»,
  .defn «none_val_over»,
  .defn «index_val_over»,
  .expr (.pOut [(.call "all_over" [(.arr [(.int 3), (.int 8), (.int 6)]), (.int 2)])]),
  .expr (.pOut [(.call "all_over" [(.arr [(.int 3), (.int 1), (.int 6)]), (.int 2)])]),
  .expr (.pOut [(.call "all_over" [(.arr []), (.int 2)])]),
  .expr (.pOut [(.call "none_over" [(.arr [(.int 1), (.int 2)]), (.int 5)])]),
  .expr (.pOut [(.call "none_over" [(.arr [(.int 1), (.int 7)]), (.int 5)])]),
  .expr (.pOut [(.call "index_over" [(.arr [(.int 3), (.int 8), (.int 1), (.int 9)]), (.int 5)])]),
  .expr (.pOut [(.call "index_over" [(.arr [(.int 1), (.int 2)]), (.int 5)])]),
  .expr (.pOut [(.call "all_over_r" [(.int 3), (.int 10), (.int 2)])]),
  .expr (.pOut [(.call "all_over_r" [(.int 1), (.int 10), (.int 2)])]),
  .expr (.pOut [(.call "all_over_r" [(.int 5), (.int 1), (.int 9)])]),
  .expr (.pOut [(.call "index_over_r" [(.int 1), (.int 10), (.int 7)])]),
  .expr (.pOut [(.call "index_over_r" [(.int 1), (.int 5), (.int 7)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 30), (.int 3), (.int 20)])),
  .expr (.pOut [(.call "all_val_over" [(.var "h"), (.int 5)])]),
  .expr (.pOut [(.call "all_val_over" [(.var "h"), (.int 15)])]),
  .expr (.pOut [(.call "none_val_over" [(.var "h"), (.int 40)])]),
  .expr (.pOut [(.call "none_val_over" [(.var "h"), (.int 25)])]),
  .expr (.pOut [(.call "index_val_over" [(.var "h"), (.int 15)])]),
  .expr (.pOut [(.call "index_val_over" [(.var "h"), (.int 40)])])]

end SpinelSem.FromRuby.AllNoneIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AllNoneIndex.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def all_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «all_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "all?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_over_eq» (call : Callee) : denote call AllNoneIndex.«all_over».body = «all_over» call := by
  simp only [AllNoneIndex.«all_over», «all_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def none_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «none_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "none?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «none_over_eq» (call : Callee) : denote call AllNoneIndex.«none_over».body = «none_over» call := by
  simp only [AllNoneIndex.«none_over», «none_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_over(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «index_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "find_index" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_over_eq» (call : Callee) : denote call AllNoneIndex.«index_over».body = «index_over» call := by
  simp only [AllNoneIndex.«index_over», «index_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def all_over_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «all_over_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "all?" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_over_r_eq» (call : Callee) : denote call AllNoneIndex.«all_over_r».body = «all_over_r» call := by
  simp only [AllNoneIndex.«all_over_r», «all_over_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_over_r(lo, hi, t)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `t`）。 -/
def «index_over_r» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "find_index" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_over_r_eq» (call : Callee) : denote call AllNoneIndex.«index_over_r».body = «index_over_r» call := by
  simp only [AllNoneIndex.«index_over_r», «index_over_r», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def all_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «all_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "all?" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_val_over_eq» (call : Callee) : denote call AllNoneIndex.«all_val_over».body = «all_val_over» call := by
  simp only [AllNoneIndex.«all_val_over», «all_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def none_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «none_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "none?" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «none_val_over_eq» (call : Callee) : denote call AllNoneIndex.«none_val_over».body = «none_val_over» call := by
  simp only [AllNoneIndex.«none_val_over», «none_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_val_over(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «index_val_over» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "find_index" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .gt (← var "v") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_val_over_eq» (call : Callee) : denote call AllNoneIndex.«index_val_over».body = «index_val_over» call := by
  simp only [AllNoneIndex.«index_val_over», «index_val_over», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.AllNoneIndex.Code
