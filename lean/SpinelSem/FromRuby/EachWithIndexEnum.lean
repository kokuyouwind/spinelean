-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/each_with_index_enum.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EachWithIndexEnum

open SpinelSem

/-- `def idx_sum(xs)` -/
def «idx_sum» : MethodDef where
  name := "idx_sum"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each_with_index" [])) (.seq (.assign "t" (.int 0)) (.seq (.callBlock "%loop" [] [] ["pair"] (.seq (.assign "pair" (.send (.var "e") "next" [])) (.assign "t" (.binop .add (.var "t") (.binop .mul (.send (.var "pair") "[]" [(.int 0)]) (.send (.var "pair") "[]" [(.int 1)])))))) (.var "t"))))

/-- `def range_pairs(a, b)` -/
def «range_pairs» : MethodDef where
  name := "range_pairs"
  params := ["a", "b"]
  body := (.seq (.assign "e" (.send (.range (.var "a") (.var "b") false) "each_with_index" [])) (.seq (.assign "r" (.arr [])) (.seq (.callBlock "%loop" [] [] ["pair"] (.seq (.assign "pair" (.send (.var "e") "next" [])) (.send (.var "r") "<<" [(.binop .add (.send (.var "pair") "[]" [(.int 0)]) (.send (.var "pair") "[]" [(.int 1)]))]))) (.var "r"))))

/-- `def position(xs, n)` -/
def «position» : MethodDef where
  name := "position"
  params := ["xs", "n"]
  body := (.send (.var "xs") "find_index" [(.var "n")])

/-- `tests/programs/each_with_index_enum.rb` のプログラム全体。 -/
def program : Program := [
  .defn «idx_sum»,
  .defn «range_pairs»,
  .defn «position»,
  .expr (.pOut [(.call "idx_sum" [(.arr [(.int 3), (.int 1), (.int 4)])])]),
  .expr (.pOut [(.call "idx_sum" [(.arr [])])]),
  .expr (.pOut [(.call "idx_sum" [(.arr [(.int 5), (.int (-2)), (.int 7)])])]),
  .expr (.pOut [(.call "range_pairs" [(.int 5), (.int 8)])]),
  .expr (.pOut [(.call "range_pairs" [(.int 3), (.int 1)])]),
  .expr (.pOut [(.call "position" [(.arr [(.int 10), (.int 20), (.int 30), (.int 20)]), (.int 20)])]),
  .expr (.pOut [(.call "position" [(.arr [(.int 10), (.int 20), (.int 30)]), (.int 5)])])]

end SpinelSem.FromRuby.EachWithIndexEnum

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EachWithIndexEnum.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def idx_sum(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «idx_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each_with_index" [])
  let _ ← assign "t" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] ["pair"] (do
    let _ ← assign "pair" (← dispatch call (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch call (← var "pair") "[]" [← lit 0]) (← dispatch call (← var "pair") "[]" [← lit 1])))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «idx_sum_eq» (call : Callee) : denote call EachWithIndexEnum.«idx_sum».body = «idx_sum» call := by
  simp only [EachWithIndexEnum.«idx_sum», «idx_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def range_pairs(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «range_pairs» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← rangeM false (← var "a") (← var "b")) "each_with_index" [])
  let _ ← assign "r" (← arrLit [])
  let _ ← callBlockM call "%loop" [] (blockM [] ["pair"] (do
    let _ ← assign "pair" (← dispatch call (← var "e") "next" [])
    dispatch call (← var "r") "<<" [← binop .add (← dispatch call (← var "pair") "[]" [← lit 0]) (← dispatch call (← var "pair") "[]" [← lit 1])]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_pairs_eq» (call : Callee) : denote call EachWithIndexEnum.«range_pairs».body = «range_pairs» call := by
  simp only [EachWithIndexEnum.«range_pairs», «range_pairs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def position(xs, n)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `n`）。 -/
def «position» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "find_index" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «position_eq» (call : Callee) : denote call EachWithIndexEnum.«position».body = «position» call := by
  simp only [EachWithIndexEnum.«position», «position», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EachWithIndexEnum.Code
