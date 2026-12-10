-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/loop_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LoopNext

open SpinelSem

/-- `def odd_count(n)` -/
def «odd_count» : MethodDef where
  name := "odd_count"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "c" (.int 0)) (.seq (.callBlock "%loop" [] [] [] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .gt (.var "i") (.var "n")) (.brk .nil) .nil) (.seq (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.next .nil) .nil) (.assign "c" (.binop .add (.var "c") (.int 1))))))) (.var "c"))))

/-- `def odd_value(n)` -/
def «odd_value» : MethodDef where
  name := "odd_value"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "c" (.int 0)) (.callBlock "%loop_v" [] [] [] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.seq (.ite (.binop .gt (.var "i") (.var "n")) (.brk (.var "c")) .nil) (.seq (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.next .nil) .nil) (.assign "c" (.binop .add (.var "c") (.int 1)))))))))

/-- `tests/programs/loop_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «odd_count»,
  .defn «odd_value»,
  .expr (.pOut [(.call "odd_count" [(.int 0)]), (.call "odd_count" [(.int 1)]), (.call "odd_count" [(.int 6)]), (.call "odd_count" [(.int 7)])]),
  .expr (.pOut [(.call "odd_value" [(.int 0)]), (.call "odd_value" [(.int 1)]), (.call "odd_value" [(.int 10)]), (.call "odd_value" [(.int 11)])])]

end SpinelSem.FromRuby.LoopNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LoopNext.Code

open SpinelSem

/-- `def odd_count(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd_count» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "c" (← lit 0)
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    let _ ← if (← binop .gt (← var "i") (← var "n")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_count_eq» (call : Callee) : denote call LoopNext.«odd_count».body = «odd_count» call := by
  simp only [LoopNext.«odd_count», «odd_count», denote_unfold] <;> rfl

/-- `def odd_value(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd_value» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "c" (← lit 0)
  callBlockM call "%loop_v" [] (blockM [] [] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    let _ ← if (← binop .gt (← var "i") (← var "n")).truthy then (do
        breakM (← var "c")
      ) else (do
        pure .nil
      )
    let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_value_eq» (call : Callee) : denote call LoopNext.«odd_value».body = «odd_value» call := by
  simp only [LoopNext.«odd_value», «odd_value», denote_unfold] <;> rfl

end SpinelSem.FromRuby.LoopNext.Code
