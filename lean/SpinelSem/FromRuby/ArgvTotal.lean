-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/argv_total.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArgvTotal

open SpinelSem

/-- `def total(xs)` -/
def «total» : MethodDef where
  name := "total"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "sum" [] ["x"] ["x"] (.send (.var "x") "to_i" []))

/-- `tests/programs/argv_total.rb` のプログラム全体。`args` は、起動のときに渡した引数の列（`ARGV`）。 -/
def programWith (args : List String) : Program := [
  .defn «total»,
  .expr (.seq (.constSet "ARGV" (.arr (args.map .str))) (.puts [(.call "total" [(.const "ARGV")])])),
  .expr (.puts [(.send (.const "ARGV") "size" [])])]

/-- `tests/programs/argv_total.rb` を引数なしで起動したときのプログラム全体。 -/
def program : Program := programWith []

end SpinelSem.FromRuby.ArgvTotal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArgvTotal.Code

open SpinelSem

/-- `def total(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «total» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "sum" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "x") "to_i" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_eq» (call : Callee) : denote call ArgvTotal.«total».body = «total» call := by
  simp only [ArgvTotal.«total», «total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArgvTotal.Code
