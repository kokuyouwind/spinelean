-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/uniq_mutating.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UniqMutating

open SpinelSem

/-- `def uniq_pop_half(xs)` -/
def «uniq_pop_half» : MethodDef where
  name := "uniq_pop_half"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.send (.var "xs") "pop" []) (.var "x")))

/-- `def uniq_grow(xs)` -/
def «uniq_grow» : MethodDef where
  name := "uniq_grow"
  params := ["xs"]
  body := (.seq (.assign "r" (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.var "x") (.int 10)) (.send (.var "xs") "<<" [(.binop .mul (.var "x") (.int 10))]) .nil) (.binop .mod (.var "x") (.int 7))))) (.arr [(.var "r"), (.var "xs")]))

/-- `def uniq_shift(xs)` -/
def «uniq_shift» : MethodDef where
  name := "uniq_shift"
  params := ["xs"]
  body := (.seq (.assign "r" (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.send (.var "xs") "shift" []) (.var "x")))) (.arr [(.var "r"), (.var "xs")]))

/-- `def uniq_overwrite(xs)` -/
def «uniq_overwrite» : MethodDef where
  name := "uniq_overwrite"
  params := ["xs"]
  body := (.seq (.assign "r" (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.send (.var "xs") "[]=" [(.int 1), (.var "x")]) (.var "x")))) (.arr [(.var "r"), (.var "xs")]))

/-- `tests/programs/uniq_mutating.rb` のプログラム全体。 -/
def program : Program := [
  .defn «uniq_pop_half»,
  .defn «uniq_grow»,
  .defn «uniq_shift»,
  .defn «uniq_overwrite»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "uniq_pop_half" [(.var "a")])]),
  .expr (.pOut [(.var "a")]),
  .expr (.assign "b" (.arr [(.int 4), (.int 4), (.int 1), (.int 2)])),
  .expr (.pOut [(.call "uniq_pop_half" [(.var "b")])]),
  .expr (.pOut [(.var "b")]),
  .expr (.pOut [(.call "uniq_pop_half" [(.arr [(.int 7), (.int 7)])])]),
  .expr (.pOut [(.call "uniq_grow" [(.arr [(.int 1), (.int 8), (.int 3)])])]),
  .expr (.pOut [(.call "uniq_grow" [(.arr [(.int 20), (.int 30)])])]),
  .expr (.pOut [(.call "uniq_shift" [(.arr [(.int 3), (.int 1), (.int 2), (.int 5), (.int 3)])])]),
  .expr (.pOut [(.call "uniq_overwrite" [(.arr [(.int 1), (.int 2), (.int 3)])])]),
  .expr (.pOut [(.call "uniq_overwrite" [(.arr [(.int 5), (.int 6), (.int 5), (.int 7)])])])]

end SpinelSem.FromRuby.UniqMutating

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UniqMutating.Code

open SpinelSem

/-- `def uniq_pop_half(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_pop_half» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "pop" []
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_pop_half_eq» (call : Callee) : denote call UniqMutating.«uniq_pop_half».body = «uniq_pop_half» call := by
  simp only [UniqMutating.«uniq_pop_half», «uniq_pop_half», denote_unfold] <;> rfl

/-- `def uniq_grow(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_grow» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 10)).truthy then (do
        dispatch call (← var "xs") "<<" [← binop .mul (← var "x") (← lit 10)]
      ) else (do
        pure .nil
      )
    binop .mod (← var "x") (← lit 7)
  )))
  arrLit [← var "r", ← var "xs"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_grow_eq» (call : Callee) : denote call UniqMutating.«uniq_grow».body = «uniq_grow» call := by
  simp only [UniqMutating.«uniq_grow», «uniq_grow», denote_unfold] <;> rfl

/-- `def uniq_shift(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_shift» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "shift" []
    var "x"
  )))
  arrLit [← var "r", ← var "xs"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_shift_eq» (call : Callee) : denote call UniqMutating.«uniq_shift».body = «uniq_shift» call := by
  simp only [UniqMutating.«uniq_shift», «uniq_shift», denote_unfold] <;> rfl

/-- `def uniq_overwrite(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_overwrite» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "[]=" [← lit 1, ← var "x"]
    var "x"
  )))
  arrLit [← var "r", ← var "xs"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_overwrite_eq» (call : Callee) : denote call UniqMutating.«uniq_overwrite».body = «uniq_overwrite» call := by
  simp only [UniqMutating.«uniq_overwrite», «uniq_overwrite», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UniqMutating.Code
