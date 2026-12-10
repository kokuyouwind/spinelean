-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_cons_set_break_add.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashConsSetBreakAdd

open SpinelSem

/-- `def cons_set_break_add(h, k, m)` -/
def «cons_set_break_add» : MethodDef where
  name := "cons_set_break_add"
  params := ["h", "k", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.sendBlock (.var "h") "each_cons" [(.var "k")] ["w"] ["w"] (.seq (.ite (.binop .ge (.var "c") (.var "m")) (.brk .nil) .nil) (.seq (.send (.var "h") "[]=" [(.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 0)]), (.var "c")]) (.assign "c" (.binop .add (.var "c") (.int 1)))))) (.seq (.send (.var "h") "[]=" [(.int (-1)), (.var "c")]) (.var "c"))))

/-- `tests/programs/hash_cons_set_break_add.rb` のプログラム全体。 -/
def program : Program := [
  .defn «cons_set_break_add»,
  .expr (.assign "h" (.hash [.nil, (.int 0), (.int 5), (.int 1), (.int 6), (.int 2), (.int 7), (.int 3), (.int 8), (.int 4), (.int 9)])),
  .expr (.pOut [(.call "cons_set_break_add" [(.var "h"), (.int 2), (.int 2)]), (.var "h")]),
  .expr (.assign "e" (.hash [.nil, (.int 0), (.int 3), (.int 1), (.int 4)])),
  .expr (.pOut [(.call "cons_set_break_add" [(.var "e"), (.int 2), (.int 0)]), (.var "e")]),
  .expr (.assign "f" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3), (.int 4)])),
  .expr (.pOut [(.call "cons_set_break_add" [(.var "f"), (.int 3), (.int 5)]), (.var "f")]),
  .expr (.assign "q" (.hash [.nil, (.int 0), (.int 1), (.int 1), (.int 2), (.int 2), (.int 3)])),
  .expr (.pOut [(.call "cons_set_break_add" [(.var "q"), (.int 2), (.int 2)]), (.var "q")]),
  .expr (.assign "r" (.hash [.nil, (.int 0), (.int 6), (.int 1), (.int 7)])),
  .expr (.pOut [(.call "cons_set_break_add" [(.var "r"), (.int 3), (.int 4)]), (.var "r")])]

end SpinelSem.FromRuby.HashConsSetBreakAdd

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashConsSetBreakAdd.Code

open SpinelSem

/-- `def cons_set_break_add(h, k, m)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`, `m`）。 -/
def «cons_set_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_cons" [← var "k"] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .ge (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← var "h") "[]=" [← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 0], ← var "c"]
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  let _ ← dispatch call (← var "h") "[]=" [← lit (-1), ← var "c"]
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cons_set_break_add_eq» (call : Callee) : denote call HashConsSetBreakAdd.«cons_set_break_add».body = «cons_set_break_add» call := by
  simp only [HashConsSetBreakAdd.«cons_set_break_add», «cons_set_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashConsSetBreakAdd.Code
