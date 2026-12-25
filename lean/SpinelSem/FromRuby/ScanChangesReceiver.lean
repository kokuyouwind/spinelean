-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/scan_changes_receiver.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ScanChangesReceiver

open SpinelSem


/-- `tests/programs/scan_changes_receiver.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.assign "s" (.send (.str "banana") "%str_new" [])),
  .expr (.assign "seen" (.arr [])),
  .expr (.sendBlock (.var "s") "scan" [(.send (.str "a.") "%regexp" [(.int 0)])] ["m"] ["m"] (.seq (.ite (.isA (.var "m") "String") (.assign "m" (.send (.var "m") "%str_new" [])) .nil) (.seq (.send (.var "seen") "<<" [(.var "m")]) (.send (.var "s") "upcase!" [])))),
  .expr (.pOut [(.var "seen"), (.var "s")]),
  .expr (.assign "t" (.send (.str "banana") "%str_new" [])),
  .expr (.rescue (.sendBlock (.var "t") "scan" [(.send (.str "a") "%regexp" [(.int 0)])] [] [] (.send (.var "t") "<<" [(.str "!")])) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])])]),
  .expr (.pOut [(.var "t")]),
  .expr (.pOut [(.send (.str "Istanbul") "downcase" [(.sym "ascii")]), (.send (.str "STRASSE") "downcase" [(.sym "fold")]), (.send (.str "i") "upcase" [(.sym "turkic")])]),
  .expr (.pOut [(.send (.str "a-b^c") "tr" [(.str "\\-\\^"), (.str "_")]), (.send (.str "a\\b") "delete" [(.str "\\\\")])]),
  .expr (.pOut [(.send (.str "a.b") "sub" [(.send (.str "\\.") "%regexp" [(.int 0)]), (.str "[\\0]")]), (.send (.str "a.b") "gsub" [(.send (.str "\\.") "%regexp" [(.int 0)]), (.str "\\\\")])]),
  .expr (.pOut [(.send (.int 7) "div" [(.float 20 (-1))]), (.send (.int (-7)) "div" [(.float 25 (-1))]), (.send (.int 7) "remainder" [(.float 25 (-1))]), (.send (.int (-7)) "remainder" [(.new "Rational" [(.int 3), (.int 2)])]), (.send (.int 7) "ceildiv" [(.new "Rational" [(.int 3), (.int 2)])])]),
  .expr (.rescue (.send (.int 7) "div" [(.float 0 (-1))]) [{ classes := ["ZeroDivisionError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.ScanChangesReceiver

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ScanChangesReceiver.Code

open SpinelSem


end SpinelSem.FromRuby.ScanChangesReceiver.Code
