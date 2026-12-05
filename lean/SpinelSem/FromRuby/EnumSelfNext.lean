-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_self_next.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumSelfNext

open SpinelSem

/-- `def diffs(xs)` -/
def «diffs» : MethodDef where
  name := "diffs"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.seq (.assign "r" (.arr [])) (.seq (.assign "n" (.binop .sub (.send (.var "xs") "length" []) (.int 1))) (.seq (.ite (.binop .gt (.var "n") (.int 0)) (.send (.var "e") "next" []) .nil) (.seq (.assign "i" (.int 0)) (.seq (.sendBlock (.var "e") "each" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.var "i") (.var "n")) (.send (.var "r") "<<" [(.binop .sub (.send (.var "e") "next" []) (.var "x"))]) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "r")))))))

/-- `def twice_each(xs)` -/
def «twice_each» : MethodDef where
  name := "twice_each"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.seq (.assign "r" (.arr [])) (.seq (.sendBlock (.var "e") "each" [] ["x"] ["x"] (.send (.var "r") "<<" [(.binop .add (.var "x") (.send (.var "e") "next" []))])) (.var "r"))))

/-- `def first_upto(xs, n)` -/
def «first_upto» : MethodDef where
  name := "first_upto"
  params := ["xs", "n"]
  body := (.send (.send (.var "xs") "each" []) "first" [(.var "n")])

/-- `tests/programs/enum_self_next.rb` のプログラム全体。 -/
def program : Program := [
  .defn «diffs»,
  .defn «twice_each»,
  .defn «first_upto»,
  .expr (.pOut [(.call "diffs" [(.arr [(.int 1), (.int 4), (.int 9), (.int 16), (.int 25)])])]),
  .expr (.pOut [(.call "diffs" [(.arr [(.int 7)])])]),
  .expr (.pOut [(.call "diffs" [(.arr [])])]),
  .expr (.pOut [(.call "twice_each" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "twice_each" [(.arr [])])]),
  .expr (.pOut [(.call "first_upto" [(.arr [(.int 4), (.int 5)]), (.int 5)])]),
  .expr (.pOut [(.call "first_upto" [(.arr [(.int 4), (.int 5), (.int 6)]), (.int 2)])]),
  .expr (.pOut [(.call "first_upto" [(.arr []), (.int 3)])]),
  .expr (.pOut [(.send (.send (.range (.int 1) (.int 3) false) "each" []) "first" [(.int 10)])]),
  .expr (.pOut [(.send (.send (.int 1) "step" [(.int 10), (.int 4)]) "first" [(.int 7)])])]

end SpinelSem.FromRuby.EnumSelfNext

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumSelfNext.Code

open SpinelSem

/-- `def diffs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «diffs» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  let _ ← assign "r" (← arrLit [])
  let _ ← assign "n" (← binop .sub (← dispatch call (← var "xs") "length" []) (← lit 1))
  let _ ← if (← binop .gt (← var "n") (← lit 0)).truthy then (do
      dispatch call (← var "e") "next" []
    ) else (do
      pure .nil
    )
  let _ ← assign "i" (← lit 0)
  let _ ← sendBlock call (← var "e") "each" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .lt (← var "i") (← var "n")).truthy then (do
        dispatch call (← var "r") "<<" [← binop .sub (← dispatch call (← var "e") "next" []) (← var "x")]
      ) else (do
        pure .nil
      )
    assign "i" (← binop .add (← var "i") (← lit 1))
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «diffs_eq» (call : Callee) : denote call EnumSelfNext.«diffs».body = «diffs» call := by
  simp only [EnumSelfNext.«diffs», «diffs», denote_unfold] <;> rfl

/-- `def twice_each(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «twice_each» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  let _ ← assign "r" (← arrLit [])
  let _ ← sendBlock call (← var "e") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "r") "<<" [← binop .add (← var "x") (← dispatch call (← var "e") "next" [])]
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_each_eq» (call : Callee) : denote call EnumSelfNext.«twice_each».body = «twice_each» call := by
  simp only [EnumSelfNext.«twice_each», «twice_each», denote_unfold] <;> rfl

/-- `def first_upto(xs, n)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `n`）。 -/
def «first_upto» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← var "xs") "each" []) "first" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_upto_eq» (call : Callee) : denote call EnumSelfNext.«first_upto».body = «first_upto» call := by
  simp only [EnumSelfNext.«first_upto», «first_upto», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumSelfNext.Code
