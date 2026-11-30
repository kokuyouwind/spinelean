-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/palindrome.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Palindrome

open SpinelSem

/-- `def reverse(s)` -/
def «reverse» : MethodDef where
  name := "reverse"
  params := ["s"]
  body := (.seq (.assign "r" (.str "")) (.seq (.assign "i" (.binop .sub (.send (.var "s") "length" []) (.int 1))) (.seq (.whileLoop (.binop .ge (.var "i") (.int 0)) (.seq (.assign "r" (.binop .add (.var "r") (.send (.var "s") "[]" [(.var "i")]))) (.assign "i" (.binop .sub (.var "i") (.int 1))))) (.var "r"))))

/-- `def palindrome?(s)` -/
def «palindrome?» : MethodDef where
  name := "palindrome?"
  params := ["s"]
  body := (.binop .eq (.var "s") (.call "reverse" [(.var "s")]))

/-- `tests/programs/palindrome.rb` のプログラム全体。 -/
def program : Program := [
  .defn «reverse»,
  .defn «palindrome?»,
  .expr (.puts [(.call "reverse" [(.str "BalasRuby")])]),
  .expr (.puts [(.call "reverse" [(.str "")])]),
  .expr (.puts [(.call "palindrome?" [(.str "level")])]),
  .expr (.puts [(.call "palindrome?" [(.str "spinel")])])]

end SpinelSem.FromRuby.Palindrome

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Palindrome.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def reverse(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «reverse» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← strLit "")
  let _ ← assign "i" (← binop .sub (← dispatch call (← var "s") "length" []) (← lit 1))
  let _ ← whileM (do binop .ge (← var "i") (← lit 0)) (do
    let _ ← assign "r" (← binop .add (← var "r") (← dispatch call (← var "s") "[]" [← var "i"]))
    assign "i" (← binop .sub (← var "i") (← lit 1))
  )
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «reverse_eq» (call : Callee) : denote call Palindrome.«reverse».body = «reverse» call := by
  simp only [Palindrome.«reverse», «reverse», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def palindrome?(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «palindrome?» (call : Callee) : RubyM Value := do
  binop .eq (← var "s") (← call "reverse" [← var "s"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «palindrome?_eq» (call : Callee) : denote call Palindrome.«palindrome?».body = «palindrome?» call := by
  simp only [Palindrome.«palindrome?», «palindrome?», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Palindrome.Code
