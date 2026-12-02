-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/block_tools.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.BlockTools

open SpinelSem

/-- `def sum_upto(a, b)` -/
def «sum_upto» : MethodDef where
  name := "sum_upto"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.var "a") "upto" [(.var "b")] ["i"] ["i"] (.assign "s" (.binop .add (.var "s") (.var "i")))) (.var "s")))

/-- `def sum_downto(a, b)` -/
def «sum_downto» : MethodDef where
  name := "sum_downto"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.sendBlock (.var "a") "downto" [(.var "b")] ["i"] ["i"] (.assign "s" (.binop .add (.var "s") (.var "i")))) (.var "s")))

/-- `def count_char(str, ch)` -/
def «count_char» : MethodDef where
  name := "count_char"
  params := ["str", "ch"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "str") "each_char" [] ["c"] ["c"] (.ite (.binop .eq (.var "c") (.var "ch")) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n")))

/-- `def count_slices(xs, k)` -/
def «count_slices» : MethodDef where
  name := "count_slices"
  params := ["xs", "k"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "each_slice" [(.var "k")] ["sl"] ["sl"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n")))

/-- `def chunk_sums(xs, k)` -/
def «chunk_sums» : MethodDef where
  name := "chunk_sums"
  params := ["xs", "k"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.var "xs") "each_slice" [(.var "k")] ["sl"] ["sl"] (.send (.var "out") "<<" [(.send (.var "sl") "sum" [])])) (.var "out")))

/-- `tests/programs/block_tools.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sum_upto»,
  .defn «sum_downto»,
  .defn «count_char»,
  .defn «count_slices»,
  .defn «chunk_sums»,
  .expr (.puts [(.call "sum_upto" [(.int 1), (.int 100)])]),
  .expr (.puts [(.call "sum_upto" [(.int 5), (.int 4)])]),
  .expr (.puts [(.call "sum_downto" [(.int 10), (.int 1)])]),
  .expr (.puts [(.call "count_char" [(.str "hello world"), (.str "o")])]),
  .expr (.puts [(.call "count_slices" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)]), (.int 2)])]),
  .expr (.pOut [(.call "chunk_sums" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3)])]),
  .expr (.sendBlock (.int 3) "downto" [(.int 1)] ["i"] ["i"] (.puts [(.interp [(.var "i"), (.str "...")])])),
  .expr (.sendBlock (.str "abc") "each_char" [] ["c"] ["c", "print_me"] (.seq (.assign "print_me" (.send (.var "c") "upcase" [])) (.puts [(.var "print_me")])))]

end SpinelSem.FromRuby.BlockTools

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.BlockTools.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def sum_upto(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «sum_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← var "a") "upto" [← var "b"] (blockM ["i"] ["i"] (do
    assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_upto_eq» (call : Callee) : denote call BlockTools.«sum_upto».body = «sum_upto» call := by
  simp only [BlockTools.«sum_upto», «sum_upto», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def sum_downto(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «sum_downto» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← sendBlock call (← var "a") "downto" [← var "b"] (blockM ["i"] ["i"] (do
    assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_downto_eq» (call : Callee) : denote call BlockTools.«sum_downto».body = «sum_downto» call := by
  simp only [BlockTools.«sum_downto», «sum_downto», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_char(str, ch)` を翻訳した Lean のコード（引数はローカル変数 `str`, `ch`）。 -/
def «count_char» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "str") "each_char" [] (blockM ["c"] ["c"] (do
    if (← binop .eq (← var "c") (← var "ch")).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_char_eq» (call : Callee) : denote call BlockTools.«count_char».body = «count_char» call := by
  simp only [BlockTools.«count_char», «count_char», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def count_slices(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «count_slices» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each_slice" [← var "k"] (blockM ["sl"] ["sl"] (do
    assign "n" (← binop .add (← var "n") (← lit 1))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_slices_eq» (call : Callee) : denote call BlockTools.«count_slices».body = «count_slices» call := by
  simp only [BlockTools.«count_slices», «count_slices», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def chunk_sums(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «chunk_sums» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← sendBlock call (← var "xs") "each_slice" [← var "k"] (blockM ["sl"] ["sl"] (do
    dispatch call (← var "out") "<<" [← dispatch call (← var "sl") "sum" []]
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «chunk_sums_eq» (call : Callee) : denote call BlockTools.«chunk_sums».body = «chunk_sums» call := by
  simp only [BlockTools.«chunk_sums», «chunk_sums», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.BlockTools.Code
