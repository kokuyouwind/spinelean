-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/score_pairs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ScorePairs

open SpinelSem


/-- `tests/programs/score_pairs.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "names" (.arr [(.str "ann"), (.str "bob"), (.str "cid")])),
  .expr (.assign "scores" (.arr [(.int 72), (.int 95), (.int 64)])),
  .expr (.assign "pairs" (.send (.var "names") "zip" [(.var "scores")])),
  .expr (.sendBlock (.var "pairs") "each" [] ["%d0"] ["n", "s", "%d0"] (.seq (.masgn [(.var "n"), (.var "s")] [(.var "%d0")]) (.puts [(.interp [(.var "n"), (.str ": "), (.var "s")])]))),
  .expr (.masgn [(.var "lo"), (.var "hi")] [(.send (.var "scores") "minmax" [])]),
  .expr (.puts [(.interp [(.str "range: "), (.var "lo"), (.str ".."), (.var "hi")])]),
  .expr (.pOut [(.sendBlock (.var "pairs") "minmax_by" [] ["%d0"] ["_", "s", "%d0"] (.seq (.masgn [(.var "_"), (.var "s")] [(.var "%d0")]) (.var "s")))]),
  .expr (.pOut [(.sendBlock (.hash [.nil, (.str "a"), (.int 3), (.str "b"), (.int 4)]) "each_with_object" [(.arr [])] ["%d0", "memo"] ["k", "v", "memo", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.send (.var "memo") "<<" [(.binop .mul (.var "k") (.var "v"))])))]),
  .expr (.sendBlock (.float 0 (-1)) "step" [(.float 3 (-1)), (.float 1 (-1))] ["x"] ["x"] (.pOut [(.var "x")]))]

end SpinelSem.FromRuby.ScorePairs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ScorePairs.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


end SpinelSem.FromRuby.ScorePairs.Code
