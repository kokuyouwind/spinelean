import SpinelSem.Syntax
-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_one_param_block.rb（Prism → harness/ast.rb → spinel-sem lean-src）

namespace SpinelSem.FromRuby.HashOneParamBlock

open SpinelSem


/-- `tests/programs/hash_one_param_block.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "h" (.hash [.nil, (.sym "a"), (.int 1), (.sym "b"), (.int 2), (.sym "c"), (.int 3)])),
  .expr (.sendBlock (.var "h") "each" [] ["pair"] ["pair"] (.pOut [(.var "pair")])),
  .expr (.sendBlock (.var "h") "each_pair" [] ["pair"] ["pair"] (.pOut [(.send (.var "pair") "[]" [(.int 1)])])),
  .expr (.pOut [(.sendBlock (.var "h") "each" [] ["pair"] ["pair"] (.var "pair"))]),
  .expr (.pOut [(.sendBlock (.var "h") "map" [] ["pair"] ["pair"] (.send (.var "pair") "[]" [(.int 0)]))]),
  .expr (.pOut [(.sendBlock (.var "h") "map" [] ["pair"] ["pair"] (.send (.var "pair") "size" []))]),
  .expr (.pOut [(.sendBlock (.var "h") "count" [] ["pair"] ["pair"] (.binop .gt (.send (.var "pair") "[]" [(.int 1)]) (.int 1)))]),
  .expr (.pOut [(.sendBlock (.var "h") "select" [] ["k"] ["k"] (.binop .eq (.var "k") (.sym "b")))]),
  .expr (.pOut [(.sendBlock (.var "h") "filter" [] ["k"] ["k"] (.binop .ne (.var "k") (.sym "b")))]),
  .expr (.pOut [(.sendBlock (.var "h") "reject" [] ["k"] ["k"] (.binop .eq (.var "k") (.sym "a")))]),
  .expr (.sendBlock (.var "h") "each" [] ["pair"] ["pair"] (.send (.var "pair") "[]=" [(.int 1), (.int 9)])),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.sendBlock (.var "h") "each" [] ["pair"] ["pair"] (.ite (.binop .eq (.send (.var "pair") "[]" [(.int 1)]) (.int 2)) (.brk (.var "pair")) .nil))]),
  .expr (.pOut [(.sendBlock (.var "h") "map" [] ["pair"] ["pair"] (.seq (.ite (.binop .eq (.send (.var "pair") "[]" [(.int 0)]) (.sym "a")) (.next (.int 0)) .nil) (.var "pair")))]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "g") "select!" [] ["k"] ["k"] (.send (.var "k") "odd?" []))]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.sendBlock (.var "g") "keep_if" [] ["k"] ["k"] (.binop .gt (.var "k") (.int 1)))]),
  .expr (.pOut [(.sendBlock (.var "g") "reject!" [] ["k"] ["k"] (.binop .gt (.var "k") (.int 5)))]),
  .expr (.pOut [(.sendBlock (.var "g") "delete_if" [] ["k"] ["k"] (.binop .eq (.var "k") (.int 3)))]),
  .expr (.pOut [(.var "g")]),
  .expr (.assign "e" (.hash [.nil])),
  .expr (.pOut [(.sendBlock (.var "e") "map" [] ["pair"] ["pair"] (.var "pair"))]),
  .expr (.pOut [(.sendBlock (.var "e") "count" [] ["pair"] ["pair"] (.bool true))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 5), (.int 6)]) "each_with_index" [] ["x"] ["x"] (.pOut [(.var "x")]))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 5), (.int 6)]) "inject" [] ["acc"] ["acc"] (.var "acc"))]),
  .expr (.assign "s" (.int 0)),
  .expr (.sendBlock (.hash [.nil, (.sym "x"), (.int 1), (.sym "y"), (.int 2)]) "each" [] ["pair"] ["pair"] (.assign "s" (.binop .add (.var "s") (.send (.var "pair") "[]" [(.int 1)])))),
  .expr (.pOut [(.var "s")]),
  .expr (.sendBlock (.hash [.nil, (.sym "x"), (.int 1)]) "each" [] ["a", "b", "c"] ["a", "b", "c"] (.pOut [(.arr [(.var "a"), (.var "b"), (.var "c")])]))]

end SpinelSem.FromRuby.HashOneParamBlock

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashOneParamBlock.Code

open SpinelSem


end SpinelSem.FromRuby.HashOneParamBlock.Code
