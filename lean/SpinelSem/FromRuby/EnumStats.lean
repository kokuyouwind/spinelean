-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_stats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumStats

open SpinelSem

/-- `def sum_squares(xs)` -/
def «sum_squares» : MethodDef where
  name := "sum_squares"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "sum" [] ["x"] ["x"] (.binop .mul (.var "x") (.var "x")))

/-- `def at_least(xs, t)` -/
def «at_least» : MethodDef where
  name := "at_least"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "select" [] ["x"] ["x"] (.binop .ge (.var "x") (.var "t")))

/-- `def below(xs, t)` -/
def «below» : MethodDef where
  name := "below"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "reject" [] ["x"] ["x"] (.binop .ge (.var "x") (.var "t")))

/-- `def total_at_least(h, t)` -/
def «total_at_least» : MethodDef where
  name := "total_at_least"
  params := ["h", "t"]
  body := (.sendBlock (.sendBlock (.var "h") "select" [] ["k", "v"] ["k", "v"] (.binop .ge (.var "v") (.var "t"))) "sum" [] ["k", "v"] ["k", "v"] (.var "v"))

/-- `def triangle(n)` -/
def «triangle» : MethodDef where
  name := "triangle"
  params := ["n"]
  body := (.send (.range (.int 1) (.var "n") false) "sum" [])

/-- `tests/programs/enum_stats.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sum_squares»,
  .defn «at_least»,
  .defn «below»,
  .defn «total_at_least»,
  .defn «triangle»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.puts [(.call "sum_squares" [(.var "xs")])]),
  .expr (.assign "big" (.call "at_least" [(.var "xs"), (.int 4)])),
  .expr (.puts [(.send (.var "big") "size" [])]),
  .expr (.puts [(.send (.var "big") "sum" [])]),
  .expr (.puts [(.send (.call "below" [(.var "xs"), (.int 4)]) "sum" [])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.puts [(.call "total_at_least" [(.var "h"), (.int 15)])]),
  .expr (.puts [(.send (.sendBlock (.var "h") "map" [] ["k", "v"] ["k", "v"] (.binop .mul (.var "k") (.var "v"))) "sum" [])]),
  .expr (.puts [(.call "triangle" [(.int 100)])]),
  .expr (.puts [(.call "triangle" [(.int 0)])])]

end SpinelSem.FromRuby.EnumStats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumStats.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def sum_squares(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «sum_squares» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "sum" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← var "x")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_squares_eq» (call : Callee) : denote call EnumStats.«sum_squares».body = «sum_squares» call := by
  simp only [EnumStats.«sum_squares», «sum_squares», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def at_least(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «at_least» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "select" [] (blockM ["x"] ["x"] (do
    binop .ge (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «at_least_eq» (call : Callee) : denote call EnumStats.«at_least».body = «at_least» call := by
  simp only [EnumStats.«at_least», «at_least», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def below(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «below» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "reject" [] (blockM ["x"] ["x"] (do
    binop .ge (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «below_eq» (call : Callee) : denote call EnumStats.«below».body = «below» call := by
  simp only [EnumStats.«below», «below», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def total_at_least(h, t)` を翻訳した Lean のコード（引数はローカル変数 `h`, `t`）。 -/
def «total_at_least» (call : Callee) : RubyM Value := do
  sendBlock call (← sendBlock call (← var "h") "select" [] (blockM ["k", "v"] ["k", "v"] (do
    binop .ge (← var "v") (← var "t")
  ))) "sum" [] (blockM ["k", "v"] ["k", "v"] (do
    var "v"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_at_least_eq» (call : Callee) : denote call EnumStats.«total_at_least».body = «total_at_least» call := by
  simp only [EnumStats.«total_at_least», «total_at_least», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def triangle(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «triangle» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← lit 1) (← var "n")) "sum" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «triangle_eq» (call : Callee) : denote call EnumStats.«triangle».body = «triangle» call := by
  simp only [EnumStats.«triangle», «triangle», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumStats.Code
