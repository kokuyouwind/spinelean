-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/vote_tally.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.VoteTally

open SpinelSem


/-- `tests/programs/vote_tally.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "votes" (.arr [(.str "ruby"), (.str "lean"), (.str "ruby"), (.str "tla"), (.str "ruby"), (.str "lean")])),
  .expr (.assign "counts" (.send (.var "votes") "tally" [])),
  .expr (.pOut [(.var "counts")]),
  .expr (.assign "ranked" (.sendBlock (.var "counts") "sort_by" [] ["name", "n"] ["name", "n"] (.neg (.var "n")))),
  .expr (.pOut [(.var "ranked")]),
  .expr (.pOut [(.sendBlock (.var "counts") "max_by" [] ["name", "n"] ["name", "n"] (.var "n"))]),
  .expr (.pOut [(.sendBlock (.var "votes") "group_by" [] ["v"] ["v"] (.send (.var "v") "length" []))]),
  .expr (.pOut [(.send (.var "votes") "uniq" [])]),
  .expr (.pOut [(.send (.var "votes") "find_index" [(.str "tla")])]),
  .expr (.pOut [(.sendBlock (.var "counts") "any?" [] ["name", "n"] ["name", "n"] (.binop .gt (.var "n") (.int 2)))]),
  .expr (.assign "pairs" (.int 0)),
  .expr (.sendBlock (.var "votes") "each_cons" [(.int 2)] ["w"] ["w"] (.ite (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.send (.var "w") "[]" [(.int 1)])) (.assign "pairs" (.binop .add (.var "pairs") (.int 1))) .nil)),
  .expr (.pOut [(.var "pairs")]),
  .expr (.pOut [(.sendBlock (.range (.int 1) (.int 6) false) "partition" [] ["i"] ["i"] (.send (.var "i") "odd?" []))])]

end SpinelSem.FromRuby.VoteTally

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.VoteTally.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


end SpinelSem.FromRuby.VoteTally.Code
