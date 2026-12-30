-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_cycle_slice.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeCycleSlice

open SpinelSem


/-- `tests/programs/range_cycle_slice.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "r" (.range (.int 1) (.int 4) false)),
  .expr (.pOut [(.sendBlock (.var "r") "cycle" [(.int 2)] ["v"] ["v"] (.printOut [(.var "v")]))]),
  .expr (.pOut [(.sendBlock (.var "r") "cycle" [(.int 0)] ["v"] ["v"] (.printOut [(.var "v")]))]),
  .expr (.pOut [(.sendBlock (.var "r") "cycle" [(.int (-3))] ["v"] ["v"] (.printOut [(.var "v")]))]),
  .expr (.pOut [(.sendBlock (.range (.int 3) (.int 3) true) "cycle" [] ["v"] ["v"] (.printOut [(.var "v")]))]),
  .expr (.puts []),
  .expr (.pOut [(.send (.send (.var "r") "cycle" [(.int 2)]) "to_a" [])]),
  .expr (.pOut [(.send (.send (.var "r") "cycle" []) "first" [(.int 6)])]),
  .expr (.pOut [(.send (.send (.send (.range (.int 1) (.int 3) false) "cycle" [(.int 3)]) "each_slice" [(.int 4)]) "to_a" [])]),
  .expr (.assign "n" (.int 0)),
  .expr (.assign "x" (.sendBlock (.var "r") "cycle" [] ["v"] ["v"] (.seq (.assign "n" (.binop .add (.var "n") (.var "v"))) (.ite (.binop .gt (.var "n") (.int 13)) (.brk (.var "n")) .nil)))),
  .expr (.pOut [(.var "x")]),
  .expr (.pOut [(.send (.var "r") "%slice_before" [(.int 3)])]),
  .expr (.pOut [(.send (.var "r") "%slice_before" [(.range (.int 2) (.int 3) false)])]),
  .expr (.pOut [(.sendBlock (.var "r") "%slice_before" [] ["v"] ["v"] (.send (.var "v") "even?" []))]),
  .expr (.pOut [(.sendBlock (.var "r") "%slice_before" [] ["v"] ["v"] (.send (.var "v") "odd?" []))]),
  .expr (.pOut [(.send (.var "r") "%slice_after" [(.int 2)])]),
  .expr (.pOut [(.send (.var "r") "%slice_after" [(.int 9)])]),
  .expr (.pOut [(.send (.range (.int 1) (.int 1) true) "%slice_after" [(.int 1)])]),
  .expr (.pOut [(.sendBlock (.var "r") "%slice_after" [] ["v"] ["v"] (.seq (.printOut [(.var "v")]) (.binop .eq (.ite (.isA (.var "v") "Range") (.send (.var "v") "%range_mod" [(.int 3)]) (.binop .mod (.var "v") (.int 3))) (.int 0))))]),
  .expr (.pOut [(.sendBlock (.arr [(.int 5), (.int 1), (.int 2), (.int 6), (.int 3)]) "%slice_before" [] ["v"] ["v"] (.binop .gt (.var "v") (.int 4)))]),
  .expr (.pOut [(.sendBlock (.hash [.nil, (.sym "a"), (.int 1), (.sym "b"), (.int 2), (.sym "c"), (.int 3)]) "%slice_after" [] ["k", "v"] ["k", "v"] (.send (.var "v") "even?" []))])]

end SpinelSem.FromRuby.RangeCycleSlice

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeCycleSlice.Code

open SpinelSem


end SpinelSem.FromRuby.RangeCycleSlice.Code
