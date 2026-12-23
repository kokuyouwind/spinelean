import SpinelSem.Syntax
-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_round_digits15.rb（Prism → harness/ast.rb → spinel-sem lean-src）

namespace SpinelSem.FromRuby.FloatRound15

open SpinelSem


/-- `tests/programs/float_round_digits15.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.puts [(.send (.float 1 (-1)) "round" [(.int 16)])]),
  .expr (.puts [(.send (.float 123456789012345678 (-17)) "round" [(.int 15)])]),
  .expr (.puts [(.send (.float 7110072311360745 (-24)) "round" [(.int 22)])]),
  .expr (.puts [(.send (.float 10 (-21)) "round" [(.int 25)])]),
  .expr (.puts [(.send (.float 68658229655890285 (-31)) "round" [(.int 30)])]),
  .expr (.puts [(.send (.float 20667484505923977 (-319)) "round" [(.int 345)])]),
  .expr (.puts [(.send (.neg (.float 10 (-18))) "round" [(.int 16)])]),
  .expr (.puts [(.send (.float 106 (-1)) "round" [(.int 15)])]),
  .expr (.puts [(.send (.neg (.float 10184399793733979 (-15))) "round" [(.int 15)])]),
  .expr (.puts [(.send (.float 268142 (-323)) "round" [(.int 318)])]),
  .expr (.puts [(.send (.float 871121103164255 (-17)) "round" [(.int 18)])])]

end SpinelSem.FromRuby.FloatRound15

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatRound15.Code

open SpinelSem


end SpinelSem.FromRuby.FloatRound15.Code
