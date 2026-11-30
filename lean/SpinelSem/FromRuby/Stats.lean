-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/stats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Stats

open SpinelSem

/-- `def average(xs)` -/
def «average» : MethodDef where
  name := "average"
  params := ["xs"]
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.assign "sum" (.binop .add (.var "sum") (.var "x")))) (.binop .div (.send (.var "sum") "to_f" []) (.send (.var "xs") "size" []))))

/-- `def variance(xs)` -/
def «variance» : MethodDef where
  name := "variance"
  params := ["xs"]
  body := (.seq (.assign "m" (.call "average" [(.var "xs")])) (.seq (.assign "acc" (.float 0 (-1))) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x", "d"] (.seq (.assign "d" (.binop .sub (.var "x") (.var "m"))) (.assign "acc" (.binop .add (.var "acc") (.binop .mul (.var "d") (.var "d")))))) (.binop .div (.var "acc") (.send (.var "xs") "size" [])))))

/-- `tests/programs/stats.rb` のプログラム全体。 -/
def program : Program := [
  .defn «average»,
  .defn «variance»,
  .expr (.puts [(.call "average" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)])])]),
  .expr (.puts [(.call "average" [(.arr [(.int 10), (.int 20), (.int 25)])])]),
  .expr (.puts [(.call "variance" [(.arr [(.int 2), (.int 4), (.int 4), (.int 4), (.int 5), (.int 5), (.int 7), (.int 9)])])]),
  .expr (.puts [(.call "variance" [(.arr [(.int 10), (.int 20), (.int 25)])])]),
  .expr (.puts [(.call "average" [(.arr [])])])]

end SpinelSem.FromRuby.Stats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Stats.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def average(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «average» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    assign "sum" (← binop .add (← var "sum") (← var "x"))
  ))
  binop .div (← dispatch call (← var "sum") "to_f" []) (← dispatch call (← var "xs") "size" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «average_eq» (call : Callee) : denote call Stats.«average».body = «average» call := by
  simp only [Stats.«average», «average», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def variance(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «variance» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← call "average" [← var "xs"])
  let _ ← assign "acc" (← floatLitM 0 (-1))
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x", "d"] (do
    let _ ← assign "d" (← binop .sub (← var "x") (← var "m"))
    assign "acc" (← binop .add (← var "acc") (← binop .mul (← var "d") (← var "d")))
  ))
  binop .div (← var "acc") (← dispatch call (← var "xs") "size" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «variance_eq» (call : Callee) : denote call Stats.«variance».body = «variance» call := by
  simp only [Stats.«variance», «variance», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Stats.Code
