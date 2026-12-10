-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/loop_hit.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LoopHit

open SpinelSem

/-- `def loop_count(a, d, m)` -/
def «loop_count» : MethodDef where
  name := "loop_count"
  params := ["a", "d", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.assign "i" (.var "a")) (.seq (.callBlock "%loop" [] [] [] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.seq (.ite (.binop .eq (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "i" (.binop .add (.var "i") (.var "d")))))) (.var "c"))))

/-- `def loop_value(a, d, m)` -/
def «loop_value» : MethodDef where
  name := "loop_value"
  params := ["a", "d", "m"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.assign "i" (.var "a")) (.callBlock "%loop_v" [] [] [] (.seq (.assign "c" (.binop .add (.var "c") (.int 1))) (.seq (.ite (.binop .eq (.var "i") (.var "m")) (.brk (.var "c")) .nil) (.assign "i" (.binop .add (.var "i") (.var "d"))))))))

/-- `tests/programs/loop_hit.rb` のプログラム全体。 -/
def program : Program := [
  .defn «loop_count»,
  .defn «loop_value»,
  .expr (.pOut [(.call "loop_count" [(.int 3), (.int 1), (.int 7)]), (.call "loop_count" [(.int (-2)), (.int 5), (.int (-2))]), (.call "loop_count" [(.int 10), (.int (-4)), (.int (-6))])]),
  .expr (.pOut [(.call "loop_value" [(.int 0), (.int 3), (.int 30)]), (.call "loop_value" [(.int 5), (.int 5), (.int 5)]), (.call "loop_value" [(.int 1), (.int (-1)), (.int (-3))])])]

end SpinelSem.FromRuby.LoopHit

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LoopHit.Code

open SpinelSem

/-- `def loop_count(a, d, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `m`）。 -/
def «loop_count» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← assign "i" (← var "a")
  let _ ← callBlockM call "%loop" [] (blockM [] [] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    let _ ← if (← binop .eq (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "i" (← binop .add (← var "i") (← var "d"))
  ))
  var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «loop_count_eq» (call : Callee) : denote call LoopHit.«loop_count».body = «loop_count» call := by
  simp only [LoopHit.«loop_count», «loop_count», denote_unfold] <;> rfl

/-- `def loop_value(a, d, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `d`, `m`）。 -/
def «loop_value» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← assign "i" (← var "a")
  callBlockM call "%loop_v" [] (blockM [] [] (do
    let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
    let _ ← if (← binop .eq (← var "i") (← var "m")).truthy then (do
        breakM (← var "c")
      ) else (do
        pure .nil
      )
    assign "i" (← binop .add (← var "i") (← var "d"))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «loop_value_eq» (call : Callee) : denote call LoopHit.«loop_value».body = «loop_value» call := by
  simp only [LoopHit.«loop_value», «loop_value», denote_unfold] <;> rfl

end SpinelSem.FromRuby.LoopHit.Code
