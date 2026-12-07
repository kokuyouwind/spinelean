-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_rev_ewi.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayRevEwi

open SpinelSem

/-- `def rev_ewi_upto(a, m)` -/
def «rev_ewi_upto» : MethodDef where
  name := "rev_ewi_upto"
  params := ["a", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.var "a") "each" []) "reverse_each" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) (.var "t")))

/-- `def rev2_ewi_upto(a, m)` -/
def «rev2_ewi_upto» : MethodDef where
  name := "rev2_ewi_upto"
  params := ["a", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.send (.var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_with_index" [] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .ge (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) (.var "t")))

/-- `tests/programs/array_rev_ewi.rb` のプログラム全体。 -/
def program : Program := [
  .defn «rev_ewi_upto»,
  .defn «rev2_ewi_upto»,
  .expr (.pOut [(.call "rev_ewi_upto" [(.arr [(.int 4), (.int 5), (.int 6), (.int 7)]), (.int 2)]), (.call "rev_ewi_upto" [(.arr [(.int 4), (.int 5), (.int 6), (.int 7)]), (.int 10)]), (.call "rev_ewi_upto" [(.arr []), (.int 1)]), (.call "rev_ewi_upto" [(.arr [(.int 3), (.int 9)]), (.int 0)])]),
  .expr (.pOut [(.call "rev2_ewi_upto" [(.arr [(.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3)]), (.call "rev2_ewi_upto" [(.arr [(.int 4), (.int 5), (.int 6), (.int 7)]), (.int 10)]), (.call "rev2_ewi_upto" [(.arr [(.int 8)]), (.int (-1))])])]

end SpinelSem.FromRuby.ArrayRevEwi

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayRevEwi.Code

open SpinelSem

/-- `def rev_ewi_upto(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «rev_ewi_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "a") "each" []) "reverse_each" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_ewi_upto_eq» (call : Callee) : denote call ArrayRevEwi.«rev_ewi_upto».body = «rev_ewi_upto» call := by
  simp only [ArrayRevEwi.«rev_ewi_upto», «rev_ewi_upto», denote_unfold] <;> rfl

/-- `def rev2_ewi_upto(a, m)` を翻訳した Lean のコード（引数はローカル変数 `a`, `m`）。 -/
def «rev2_ewi_upto» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← dispatch call (← var "a") "each" []) "reverse_each" []) "reverse_each" []) "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .ge (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev2_ewi_upto_eq» (call : Callee) : denote call ArrayRevEwi.«rev2_ewi_upto».body = «rev2_ewi_upto» call := by
  simp only [ArrayRevEwi.«rev2_ewi_upto», «rev2_ewi_upto», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayRevEwi.Code
