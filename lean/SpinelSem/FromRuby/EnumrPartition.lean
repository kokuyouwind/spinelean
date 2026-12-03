-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumr_partition.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumrPartition

open SpinelSem

/-- `def split_ascents(xs)` -/
def «split_ascents» : MethodDef where
  name := "split_ascents"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "%slice_when_e" [(.procLit false ["a", "b"] [] (.binop .le (.var "b") (.var "a")))]) "partition" [] ["r"] ["r"] (.binop .ge (.send (.var "r") "size" []) (.int 2)))

/-- `def positive_prefix(xs)` -/
def «positive_prefix» : MethodDef where
  name := "positive_prefix"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "each" []) "take_while" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 0)))

/-- `def before_multiple_of_3(lo, hi)` -/
def «before_multiple_of_3» : MethodDef where
  name := "before_multiple_of_3"
  params := ["lo", "hi"]
  body := (.sendBlock (.send (.range (.var "lo") (.var "hi") false) "each" []) "take_while" [] ["x"] ["x"] (.binop .ne (.binop .mod (.var "x") (.int 3)) (.int 0)))

/-- `tests/programs/enumr_partition.rb` のプログラム全体。 -/
def program : Program := [
  .defn «split_ascents»,
  .defn «positive_prefix»,
  .defn «before_multiple_of_3»,
  .expr (.pOut [(.call "split_ascents" [(.arr [(.int 3), (.int 1), (.int 2), (.int 5), (.int 4), (.int 6), (.int 0)])])]),
  .expr (.pOut [(.call "split_ascents" [(.arr [])])]),
  .expr (.pOut [(.call "positive_prefix" [(.arr [(.int 3), (.int 1), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "positive_prefix" [(.arr [(.int 4), (.int 2)])])]),
  .expr (.pOut [(.call "positive_prefix" [(.arr [])])]),
  .expr (.pOut [(.call "before_multiple_of_3" [(.int 4), (.int 20)])]),
  .expr (.pOut [(.call "before_multiple_of_3" [(.int 1), (.int 2)])]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 1), (.int 2), (.int 3), (.int 3)]) "%chunk_while_e" [(.procLit false ["a", "b"] [] (.binop .eq (.var "a") (.var "b")))]) "partition" [] ["r"] ["r"] (.binop .eq (.send (.var "r") "size" []) (.int 1)))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) "each" []) "partition" [] ["x"] ["x"] (.send (.var "x") "even?" []))]),
  .expr (.pOut [(.sendBlock (.send (.arr [(.int 5), (.int 6), (.int 7)]) "each_slice" [(.int 2)]) "take_while" [] ["s"] ["s"] (.binop .eq (.send (.var "s") "size" []) (.int 2)))])]

end SpinelSem.FromRuby.EnumrPartition

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumrPartition.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def split_ascents(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «split_ascents» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "%slice_when_e" [← procM false ["a", "b"] [] (.binop .le (.var "b") (.var "a"))]) "partition" [] (blockM ["r"] ["r"] (do
    binop .ge (← dispatch call (← var "r") "size" []) (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «split_ascents_eq» (call : Callee) : denote call EnumrPartition.«split_ascents».body = «split_ascents» call := by
  simp only [EnumrPartition.«split_ascents», «split_ascents», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def positive_prefix(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «positive_prefix» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "each" []) "take_while" [] (blockM ["x"] ["x"] (do
    binop .gt (← var "x") (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «positive_prefix_eq» (call : Callee) : denote call EnumrPartition.«positive_prefix».body = «positive_prefix» call := by
  simp only [EnumrPartition.«positive_prefix», «positive_prefix», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def before_multiple_of_3(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «before_multiple_of_3» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← rangeM false (← var "lo") (← var "hi")) "each" []) "take_while" [] (blockM ["x"] ["x"] (do
    binop .ne (← binop .mod (← var "x") (← lit 3)) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «before_multiple_of_3_eq» (call : Callee) : denote call EnumrPartition.«before_multiple_of_3».body = «before_multiple_of_3» call := by
  simp only [EnumrPartition.«before_multiple_of_3», «before_multiple_of_3», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.EnumrPartition.Code
