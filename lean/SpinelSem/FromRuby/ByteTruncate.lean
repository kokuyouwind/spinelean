-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/byte_truncate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ByteTruncate

open SpinelSem

/-- `def truncate_bytes(s, n)` -/
def «truncate_bytes» : MethodDef where
  name := "truncate_bytes"
  params := ["s", "n"]
  body := (.seq (.ite (.binop .le (.send (.var "s") "bytesize" []) (.var "n")) (.ret (.var "s")) .nil) (.seq (.assign "t" (.send (.var "s") "byteslice" [(.int 0), (.var "n")])) (.seq (.whileLoop (.notOp (.send (.var "t") "valid_encoding?" [])) (.seq (.assign "n" (.binop .sub (.var "n") (.int 1))) (.assign "t" (.send (.var "s") "byteslice" [(.int 0), (.var "n")])))) (.var "t"))))

/-- `tests/programs/byte_truncate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «truncate_bytes»,
  .expr (.assign "s" (.str "héllo日本")),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 20)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 12)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 11)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 9)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 8)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 2)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 1)])]),
  .expr (.puts [(.call "truncate_bytes" [(.var "s"), (.int 0)])]),
  .expr (.puts [(.call "truncate_bytes" [(.str "abc"), (.int 2)])]),
  .expr (.pOut [(.send (.call "truncate_bytes" [(.str "日本語"), (.int 4)]) "valid_encoding?" [])]),
  .expr (.pOut [(.send (.send (.var "s") "byteslice" [(.int 0), (.int 8)]) "valid_encoding?" [])]),
  .expr (.pOut [(.send (.send (.var "s") "byteslice" [(.int 0), (.int 8)]) "bytes" [])]),
  .expr (.puts [(.send (.send (.var "s") "byteslice" [(.int 0), (.int 8)]) "scrub" [(.str "?")])])]

end SpinelSem.FromRuby.ByteTruncate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ByteTruncate.Code

open SpinelSem

/-- `def truncate_bytes(s, n)` を翻訳した Lean のコード（引数はローカル変数 `s`, `n`）。 -/
def «truncate_bytes» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .le (← dispatch call (← var "s") "bytesize" []) (← var "n")).truthy then (do
      returnM (← var "s")
    ) else (do
      pure .nil
    )
  let _ ← assign "t" (← dispatch call (← var "s") "byteslice" [← lit 0, ← var "n"])
  let _ ← whileM (do notM (← dispatch call (← var "t") "valid_encoding?" [])) (do
    let _ ← assign "n" (← binop .sub (← var "n") (← lit 1))
    assign "t" (← dispatch call (← var "s") "byteslice" [← lit 0, ← var "n"])
  )
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «truncate_bytes_eq» (call : Callee) : denote call ByteTruncate.«truncate_bytes».body = «truncate_bytes» call := by
  simp only [ByteTruncate.«truncate_bytes», «truncate_bytes», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ByteTruncate.Code
