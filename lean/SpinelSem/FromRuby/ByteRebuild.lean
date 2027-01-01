-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/byte_rebuild.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ByteRebuild

open SpinelSem

/-- `def rebuild(s)` -/
def «rebuild» : MethodDef where
  name := "rebuild"
  params := ["s"]
  body := (.seq (.assign "out" (.send (.str "") "b" [])) (.seq (.sendBlock (.var "s") "each_byte" [] ["b"] ["b"] (.send (.var "out") "<<" [(.var "b")])) (.send (.var "out") "force_encoding" [(.str "UTF-8")])))

/-- `tests/programs/byte_rebuild.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rebuild»,
  .expr (.seq (.send .nil "%conv" [(.str "%ascii_utf8")]) (.puts [(.call "rebuild" [(.send .nil "%conv" [(.str "%str_lit"), (.str "héllo日本")])])])),
  .expr (.pOut [(.call "rebuild" [(.send .nil "%conv" [(.str "%str_lit"), (.str "")])])]),
  .expr (.pOut [(.binop .eq (.call "rebuild" [(.send .nil "%conv" [(.str "%str_lit"), (.str "abc")])]) (.str "abc"))]),
  .expr (.pOut [(.send (.call "rebuild" [(.send .nil "%conv" [(.str "%str_lit"), (.str "日本語")])]) "bytesize" [])])]

end SpinelSem.FromRuby.ByteRebuild

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ByteRebuild.Code

open SpinelSem

/-- `def rebuild(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «rebuild» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← dispatch call (← strLit "") "b" [])
  let _ ← sendBlock call (← var "s") "each_byte" [] (blockM ["b"] ["b"] (do
    dispatch call (← var "out") "<<" [← var "b"]
  ))
  dispatch call (← var "out") "force_encoding" [← strLit "UTF-8"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rebuild_eq» (call : Callee) : denote call ByteRebuild.«rebuild».body = «rebuild» call := by
  simp only [ByteRebuild.«rebuild», «rebuild», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ByteRebuild.Code
