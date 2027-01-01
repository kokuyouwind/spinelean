-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/str_sym_compare.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StrSymCompare

open SpinelSem

/-- `def older(a, b)` -/
def «older» : MethodDef where
  name := "older"
  params := ["a", "b"]
  body := (.ite (.binop .lt (.var "a") (.var "b")) (.var "a") (.var "b"))

/-- `tests/programs/str_sym_compare.rb` のプログラム全体。 -/
def program : Program := [
  .defn «older»,
  .expr (.puts [(.call "older" [(.send .nil "%conv" [(.str "%str_lit"), (.str "banana")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "apple")])])]),
  .expr (.puts [(.binop .lt (.str "abc") (.str "abd"))]),
  .expr (.puts [(.binop .le (.str "abc") (.str "abc"))]),
  .expr (.puts [(.binop .gt (.str "b") (.str "abc"))]),
  .expr (.puts [(.binop .ge (.str "ab") (.str "abc"))]),
  .expr (.puts [(.binop .lt (.str "") (.str "a"))]),
  .expr (.assign "w" (.send (.str "kiwi") "%str_new" [])),
  .expr (.puts [(.binop .lt (.var "w") (.str "lime"))]),
  .expr (.puts [(.binop .gt (.str "fig") (.var "w"))]),
  .expr (.send (.var "w") "<<" [(.str "s")]),
  .expr (.puts [(.binop .ge (.var "w") (.str "kiwis"))]),
  .expr (.rescue (.puts [(.binop .lt (.str "a") (.int 1))]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.puts [(.binop .lt (.sym "apple") (.sym "banana"))]),
  .expr (.puts [(.binop .ge (.sym "b") (.sym "a"))]),
  .expr (.assign "syms" (.arr [(.sym "pear"), (.sym "apple"), (.sym "fig"), (.sym "apple")])),
  .expr (.pOut [(.send (.var "syms") "sort" [])]),
  .expr (.pOut [(.send (.var "syms") "min" [])]),
  .expr (.pOut [(.send (.var "syms") "max" [])]),
  .expr (.pOut [(.var "syms")]),
  .expr (.pOut [(.send (.arr []) "sort" [])]),
  .expr (.pOut [(.send (.send (.hash [.nil, (.sym "c"), (.int 1), (.sym "a"), (.int 2), (.sym "b"), (.int 3)]) "keys" []) "sort" [])]),
  .expr (.pOut [(.sendBlock (.range (.str "a") (.str "e") false) "count" [] ["c"] ["c"] (.binop .lt (.var "c") (.str "c")))]),
  .expr (.pOut [(.send (.range (.str "a") (.str "e") false) "count" [(.str "b")])]),
  .expr (.pOut [(.send (.range (.str "a") (.str "e") false) "count" [(.sym "b")])]),
  .expr (.pOut [(.send (.range (.str "a") (.str "c") true) "count" [(.str "c")])])]

end SpinelSem.FromRuby.StrSymCompare

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StrSymCompare.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def older(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «older» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "a") (← var "b")).truthy then
    var "a"
  else
    var "b"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «older_eq» (call : Callee) : denote call StrSymCompare.«older».body = «older» call := by
  simp only [StrSymCompare.«older», «older», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StrSymCompare.Code
