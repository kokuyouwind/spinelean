-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/mutable_str_array.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MutStrArray

open SpinelSem


/-- `tests/programs/mutable_str_array.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "words" (.send (.str "pear fig apple") "%fresh" [(.str "split"), (.str " ")])),
  .expr (.assign "sorted" (.send (.var "words") "sort" [])),
  .expr (.send (.send (.var "words") "[]" [(.int 1)]) "<<" [(.send .nil "%conv" [(.str "%str_lit"), (.str "s")])]),
  .expr (.pOut [(.var "sorted")]),
  .expr (.pOut [(.send (.var "words") "min" [])]),
  .expr (.pOut [(.send (.var "words") "max" [])]),
  .expr (.assign "names" (.arr [])),
  .expr (.sendBlock (.arr [(.send .nil "%conv" [(.str "%str_lit"), (.str "bob")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "al")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "cy")])]) "each" [] ["n"] ["n"] (.send (.var "names") "<<" [(.send (.var "n") "dup" [])])),
  .expr (.pOut [(.send (.var "names") "include?" [(.str "al")])]),
  .expr (.pOut [(.send (.var "names") "include?" [(.str "dan")])]),
  .expr (.pOut [(.send (.var "names") "count" [(.str "cy")])]),
  .expr (.send (.send (.var "names") "[]" [(.int 0)]) "<<" [(.send .nil "%conv" [(.str "%str_lit"), (.str "by")])]),
  .expr (.pOut [(.send (.var "names") "sort" [])]),
  .expr (.pOut [(.send (.var "names") "max" [])]),
  .expr (.assign "mixed" (.arr [(.send .nil "%conv" [(.str "%str_lit"), (.str "m")]), (.send (.str "k") "%str_new" []), (.send .nil "%conv" [(.str "%str_lit"), (.str "z")])])),
  .expr (.pOut [(.send (.var "mixed") "sort" [])]),
  .expr (.pOut [(.send (.var "mixed") "min" [])]),
  .expr (.pOut [(.send (.var "mixed") "max" [])]),
  .expr (.send (.var "mixed") "delete" [(.str "k")]),
  .expr (.pOut [(.var "mixed")]),
  .expr (.assign "big" (.send (.var "names") "max" [])),
  .expr (.send (.var "big") "<<" [(.str "!")]),
  .expr (.pOut [(.var "names")])]

end SpinelSem.FromRuby.MutStrArray

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MutStrArray.Code

open SpinelSem


end SpinelSem.FromRuby.MutStrArray.Code
