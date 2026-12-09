-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_pred_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoPredRaise

open SpinelSem

/-- `def any_raise_add(h, k)` -/
def «any_raise_add» : MethodDef where
  name := "any_raise_add"
  params := ["h", "k"]
  body := (.seq (.assign "found" .nil) (.seq (.rescue (.assign "found" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "any?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.raiseC "IndexError" (.str "IndexError")) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "found"))))

/-- `tests/programs/hash_ewo_pred_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «any_raise_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "any_raise_add" [(.var "h"), (.int 6)])]),
  .expr (.pOut [(.send (.var "h") "size" [])]),
  .expr (.pOut [(.call "any_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9), (.int 3), (.int (-1))]), (.int 6)])]),
  .expr (.pOut [(.call "any_raise_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "any_raise_add" [(.hash [.nil]), (.int 0)])])]

end SpinelSem.FromRuby.HashEwoPredRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoPredRaise.Code

open SpinelSem

/-- `def any_raise_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «any_raise_add» (call : Callee) : RubyM Value := do
  let _ ← assign "found" .nil
  let _ ← rescueM (do
    assign "found" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "any?" [] (blockM ["kv", "m"] ["kv", "m"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
    )))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "found"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «any_raise_add_eq» (call : Callee) : denote call HashEwoPredRaise.«any_raise_add».body = «any_raise_add» call := by
  simp only [HashEwoPredRaise.«any_raise_add», «any_raise_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoPredRaise.Code
