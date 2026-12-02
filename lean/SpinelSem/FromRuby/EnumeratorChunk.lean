-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerator_chunk.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumeratorChunk

open SpinelSem


/-- `tests/programs/enumerator_chunk.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "words" (.arr [(.str "apple"), (.str "avocado"), (.str "banana"), (.str "blueberry"), (.str "cherry")])),
  .expr (.pOut [(.sendBlock (.send (.var "words") "each_with_index" []) "map" [] ["w", "i"] ["w", "i"] (.interp [(.var "i"), (.str ":"), (.var "w")]))]),
  .expr (.pOut [(.sendBlock (.send (.var "words") "map" []) "with_index" [(.int 1)] ["w", "i"] ["w", "i"] (.binop .mul (.send (.var "w") "length" []) (.var "i")))]),
  .expr (.pOut [(.sendBlock (.var "words") "%chunk" [] ["w"] ["w"] (.send (.var "w") "[]" [(.int 0)]))]),
  .expr (.pOut [(.sendBlock (.send (.var "words") "each_slice" [(.int 2)]) "map" [] ["pair"] ["pair"] (.send (.var "pair") "join" [(.str "+")]))]),
  .expr (.pOut [(.sendBlock (.send (.var "words") "select" []) "with_index" [] ["w", "i"] ["w", "i"] (.send (.var "i") "even?" []))]),
  .expr (.assign "scores" (.arr [(.int 72), (.float 955 (-1)), (.int 64), (.int 88), (.float 955 (-1))])),
  .expr (.pOut [(.send (.var "scores") "min" []), (.send (.var "scores") "max" [])]),
  .expr (.pOut [(.send (.arr [(.int 3), (.float 15 (-1)), (.int 2), (.neg (.float 5 (-1)))]) "sort" [])]),
  .expr (.assign "runs" (.arr [(.int 1), (.int 2), (.int 4), (.int 5), (.int 6), (.int 9)])),
  .expr (.pOut [(.sendBlock (.sendBlock (.var "runs") "%chunk_while" [] ["a", "b"] ["a", "b"] (.binop .eq (.var "b") (.binop .add (.var "a") (.int 1)))) "map" [] ["r"] ["r"] (.send (.var "r") "size" []))]),
  .expr (.pOut [(.sendBlock (.send (.var "runs") "each_cons" [(.int 2)]) "map" [] ["a", "b"] ["a", "b"] (.binop .sub (.var "b") (.var "a")))]),
  .expr (.pOut [(.sendBlock (.send (.int 4) "times" []) "map" [] ["i"] ["i"] (.binop .mul (.var "i") (.var "i")))]),
  .expr (.pOut [(.send (.send (.send (.int 3) "upto" [(.int 5)]) "with_index" []) "to_a" [])]),
  .expr (.pOut [(.sendBlock (.send (.send (.str "abc") "each_char" []) "with_index" []) "map" [] ["c", "i"] ["c", "i"] (.binop .mul (.var "c") (.binop .add (.var "i") (.int 1))))]),
  .expr (.assign "h" (.hash [.nil, (.str "x"), (.int 1), (.str "y"), (.int 2)])),
  .expr (.sendBlock (.send (.var "h") "each" []) "with_index" [] ["%d0", "i"] ["k", "v", "i", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.puts [(.interp [(.var "i"), (.str " "), (.var "k"), (.str "="), (.var "v")])]))),
  .expr (.assign "e" (.send (.range (.int 1) (.int 7) false) "each_slice" [(.int 3)])),
  .expr (.pOut [(.send (.var "e") "to_a" [])]),
  .expr (.pOut [(.send (.var "e") "first" [])]),
  .expr (.pOut [(.sendBlock (.arr [(.int 0), (.int 1), (.int 3), (.int 0), (.int 2), (.int 4)]) "%chunk" [] ["x"] ["x"] (.ite (.send (.var "x") "zero?" []) (.int 0) (.send (.var "x") "odd?" [])))])]

end SpinelSem.FromRuby.EnumeratorChunk

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumeratorChunk.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


end SpinelSem.FromRuby.EnumeratorChunk.Code
