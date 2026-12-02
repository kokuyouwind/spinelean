-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_prim_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumPrimNext

open SpinelSem

/-- `def char_count(s)` -/
def «char_count» : MethodDef where
  name := "char_count"
  params := ["s"]
  body := (.seq (.assign "e" (.send (.var "s") "each_char" [])) (.seq (.assign "n" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.send (.var "e") "next" []) (.assign "n" (.binop .add (.var "n") (.int 1))))) (.var "n"))))

/-- `def down_sum(hi, lo)` -/
def «down_sum» : MethodDef where
  name := "down_sum"
  params := ["hi", "lo"]
  body := (.seq (.assign "e" (.send (.var "hi") "downto" [(.var "lo")])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.assign "t" (.binop .add (.var "t") (.send (.var "e") "next" [])))) (.var "t"))))

/-- `tests/programs/enum_prim_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «char_count»,
  .defn «down_sum»,
  .expr (.pOut [(.call "char_count" [(.str "hello")])]),
  .expr (.pOut [(.call "char_count" [(.str "")])]),
  .expr (.pOut [(.call "down_sum" [(.int 5), (.int 1)])]),
  .expr (.pOut [(.call "down_sum" [(.int 2), (.int 4)])]),
  .expr (.pOut [(.call "down_sum" [(.int 3), (.int (-3))])])]

end SpinelSem.FromRuby.EnumPrimNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumPrimNext.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def char_count(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «char_count» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "s") "each_char" [])
  let _ ← assign "n" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← dispatch call (← var "e") "next" []
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «char_count_eq» (call : Callee) : denote call EnumPrimNext.«char_count».body = «char_count» call := by
  simp only [EnumPrimNext.«char_count», «char_count», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def down_sum(hi, lo)` を翻訳した Lean のコード（引数はローカル変数 `hi`, `lo`）。 -/
def «down_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "hi") "downto" [← var "lo"])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    assign "t" (← binop .add (← var "t") (← dispatch call (← var "e") "next" []))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «down_sum_eq» (call : Callee) : denote call EnumPrimNext.«down_sum».body = «down_sum» call := by
  simp only [EnumPrimNext.«down_sum», «down_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumPrimNext.Code
