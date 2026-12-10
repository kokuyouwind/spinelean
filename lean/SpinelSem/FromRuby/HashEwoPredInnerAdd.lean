-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_ewo_pred_inner_add.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEwoPredInnerAdd

open SpinelSem

/-- `def all_inner_add(h, k)` -/
def «all_inner_add» : MethodDef where
  name := "all_inner_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "all?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 1)]) .nil) (.binop .le (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) [{ classes := ["RuntimeError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `def none_inner_add(h, k)` -/
def «none_inner_add» : MethodDef where
  name := "none_inner_add"
  params := ["h", "k"]
  body := (.seq (.assign "r" .nil) (.seq (.rescue (.assign "r" (.sendBlock (.send (.var "h") "each_with_object" [(.var "k")]) "none?" [] ["kv", "m"] ["kv", "m"] (.seq (.ite (.binop .lt (.send (.var "kv") "[]" [(.int 1)]) (.int 0)) (.send (.var "h") "[]=" [(.var "m"), (.int 1)]) .nil) (.binop .gt (.send (.var "kv") "[]" [(.int 1)]) (.var "m"))))) [{ classes := ["RuntimeError"], var := none }] [.nil]) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r"))))

/-- `tests/programs/hash_ewo_pred_inner_add.rb` のプログラム全体。 -/
def program : Program := [
  .defn «all_inner_add»,
  .defn «none_inner_add»,
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "all_inner_add" [(.var "h"), (.int 6)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "all_inner_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9), (.int 3), (.int (-1))]), (.int 6)])]),
  .expr (.pOut [(.call "all_inner_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "all_inner_add" [(.hash [.nil]), (.int 0)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 7)])),
  .expr (.pOut [(.call "none_inner_add" [(.var "g"), (.int 6)])]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.call "none_inner_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9), (.int 3), (.int (-1))]), (.int 6)])]),
  .expr (.pOut [(.call "none_inner_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1)]), (.int 6)])]),
  .expr (.pOut [(.call "none_inner_add" [(.hash [.nil]), (.int 0)])])]

end SpinelSem.FromRuby.HashEwoPredInnerAdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEwoPredInnerAdd.Code

open SpinelSem

/-- `def all_inner_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «all_inner_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "all?" [] (blockM ["kv", "m"] ["kv", "m"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          dispatch call (← var "h") "[]=" [← var "m", ← lit 1]
        ) else (do
          pure .nil
        )
      binop .le (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
    )))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «all_inner_add_eq» (call : Callee) : denote call HashEwoPredInnerAdd.«all_inner_add».body = «all_inner_add» call := by
  simp only [HashEwoPredInnerAdd.«all_inner_add», «all_inner_add», denote_unfold] <;> rfl

/-- `def none_inner_add(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «none_inner_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" .nil
  let _ ← rescueM (do
    assign "r" (← sendBlock call (← dispatch call (← var "h") "each_with_object" [← var "k"]) "none?" [] (blockM ["kv", "m"] ["kv", "m"] (do
      let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
          dispatch call (← var "h") "[]=" [← var "m", ← lit 1]
        ) else (do
          pure .nil
        )
      binop .gt (← dispatch call (← var "kv") "[]" [← lit 1]) (← var "m")
    )))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      pure .nil
    )]
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «none_inner_add_eq» (call : Callee) : denote call HashEwoPredInnerAdd.«none_inner_add».body = «none_inner_add» call := by
  simp only [HashEwoPredInnerAdd.«none_inner_add», «none_inner_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEwoPredInnerAdd.Code
