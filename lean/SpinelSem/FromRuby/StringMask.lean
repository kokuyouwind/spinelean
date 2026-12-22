-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_mask.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringMask

open SpinelSem

/-- `def mask!(s, t, r)` -/
def «mask!» : MethodDef where
  name := "mask!"
  params := ["s", "t", "r"]
  body := (.seq (.sendBlock (.var "s") "gsub!" [(.var "t")] [] [] (.var "r")) (.var "s"))

/-- `tests/programs/string_mask.rb` のプログラム全体。 -/
def program : Program := [
  .defn «mask!»,
  .expr (.assign "x" (.send (.str "a-b-c") "%str_new" [])),
  .expr (.puts [(.call "mask!" [(.var "x"), (.str "-"), (.str "+")])]),
  .expr (.puts [(.var "x")]),
  .expr (.puts [(.call "mask!" [(.send (.str "あいあ") "%str_new" []), (.str "あ"), (.str "う")])]),
  .expr (.puts [(.call "mask!" [(.send (.str "abc") "%str_new" []), (.str "x"), (.str "+")])]),
  .expr (.puts [(.call "mask!" [(.send (.str "abc") "%str_new" []), (.str ""), (.str ".")])])]

end SpinelSem.FromRuby.StringMask

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringMask.Code

open SpinelSem

/-- `def mask!(s, t, r)` を翻訳した Lean のコード（引数はローカル変数 `s`, `t`, `r`）。 -/
def «mask!» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "s") "gsub!" [← var "t"] (blockM [] [] (do
    var "r"
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mask!_eq» (call : Callee) : denote call StringMask.«mask!».body = «mask!» call := by
  simp only [StringMask.«mask!», «mask!», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringMask.Code
