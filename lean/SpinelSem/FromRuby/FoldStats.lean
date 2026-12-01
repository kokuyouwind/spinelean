-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/fold_stats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FoldStats

open SpinelSem

/-- `def count_at_least(xs, t)` -/
def «count_at_least» : MethodDef where
  name := "count_at_least"
  params := ["xs", "t"]
  body := (.sendBlock (.var "xs") "count" [] ["x"] ["x"] (.binop .ge (.var "x") (.var "t")))

/-- `def spread(xs)` -/
def «spread» : MethodDef where
  name := "spread"
  params := ["xs"]
  body := (.ite (.binop .eq (.send (.var "xs") "size" []) (.int 0)) (.int 0) (.binop .sub (.send (.var "xs") "max" []) (.send (.var "xs") "min" [])))

/-- `def median(xs)` -/
def «median» : MethodDef where
  name := "median"
  params := ["xs"]
  body := (.seq (.assign "s" (.send (.var "xs") "sort" [])) (.send (.var "s") "[]" [(.binop .div (.send (.var "s") "size" []) (.int 2))]))

/-- `def fact(n)` -/
def «fact» : MethodDef where
  name := "fact"
  params := ["n"]
  body := (.sendBlock (.range (.int 1) (.var "n") false) "inject" [(.int 1)] ["a", "x"] ["a", "x"] (.binop .mul (.var "a") (.var "x")))

/-- `def my_max(xs)` -/
def «my_max» : MethodDef where
  name := "my_max"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "inject" [] ["a", "x"] ["a", "x"] (.ite (.binop .gt (.var "a") (.var "x")) (.var "a") (.var "x")))

/-- `tests/programs/fold_stats.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_at_least»,
  .defn «spread»,
  .defn «median»,
  .defn «fact»,
  .defn «my_max»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.puts [(.call "count_at_least" [(.var "xs"), (.int 4)])]),
  .expr (.puts [(.call "spread" [(.var "xs")])]),
  .expr (.puts [(.call "median" [(.var "xs")])]),
  .expr (.puts [(.call "fact" [(.int 10)])]),
  .expr (.puts [(.call "fact" [(.int 0)])]),
  .expr (.puts [(.call "my_max" [(.var "xs")])]),
  .expr (.puts [(.binop .eq (.call "my_max" [(.var "xs")]) (.send (.var "xs") "max" []))]),
  .expr (.puts [(.call "spread" [(.arr [])])])]

end SpinelSem.FromRuby.FoldStats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FoldStats.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def count_at_least(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «count_at_least» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "count" [] (blockM ["x"] ["x"] (do
    binop .ge (← var "x") (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_at_least_eq» (call : Callee) : denote call FoldStats.«count_at_least».body = «count_at_least» call := by
  simp only [FoldStats.«count_at_least», «count_at_least», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def spread(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «spread» (call : Callee) : RubyM Value := do
  if (← binop .eq (← dispatch call (← var "xs") "size" []) (← lit 0)).truthy then
    lit 0
  else
    binop .sub (← dispatch call (← var "xs") "max" []) (← dispatch call (← var "xs") "min" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «spread_eq» (call : Callee) : denote call FoldStats.«spread».body = «spread» call := by
  simp only [FoldStats.«spread», «spread», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def median(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «median» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← var "xs") "sort" [])
  dispatch call (← var "s") "[]" [← binop .div (← dispatch call (← var "s") "size" []) (← lit 2)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «median_eq» (call : Callee) : denote call FoldStats.«median».body = «median» call := by
  simp only [FoldStats.«median», «median», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def fact(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «fact» (call : Callee) : RubyM Value := do
  sendBlock call (← rangeM false (← lit 1) (← var "n")) "inject" [← lit 1] (blockM ["a", "x"] ["a", "x"] (do
    binop .mul (← var "a") (← var "x")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fact_eq» (call : Callee) : denote call FoldStats.«fact».body = «fact» call := by
  simp only [FoldStats.«fact», «fact», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def my_max(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «my_max» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "inject" [] (blockM ["a", "x"] ["a", "x"] (do
    if (← binop .gt (← var "a") (← var "x")).truthy then
      var "a"
    else
      var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «my_max_eq» (call : Callee) : denote call FoldStats.«my_max».body = «my_max» call := by
  simp only [FoldStats.«my_max», «my_max», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.FoldStats.Code
