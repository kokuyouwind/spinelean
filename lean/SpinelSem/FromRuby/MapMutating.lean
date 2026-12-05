-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/map_mutating.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MapMutating

open SpinelSem

/-- `def map_pop_half(xs)` -/
def «map_pop_half» : MethodDef where
  name := "map_pop_half"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.seq (.send (.var "xs") "pop" []) (.binop .mul (.var "x") (.int 10))))

/-- `def countdown(k)` -/
def «countdown» : MethodDef where
  name := "countdown"
  params := ["k"]
  body := (.seq (.assign "xs" (.arr [(.var "k")])) (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.seq (.ite (.binop .gt (.var "x") (.int 0)) (.send (.var "xs") "<<" [(.binop .sub (.var "x") (.int 1))]) .nil) (.var "x"))))

/-- `def scaled_pop_half(xs)` -/
def «scaled_pop_half» : MethodDef where
  name := "scaled_pop_half"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "with_index" [] ["x", "i"] ["x", "i"] (.seq (.send (.var "xs") "pop" []) (.binop .mul (.var "x") (.var "i"))))

/-- `tests/programs/map_mutating.rb` のプログラム全体。 -/
def program : Program := [
  .defn «map_pop_half»,
  .defn «countdown»,
  .defn «scaled_pop_half»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "map_pop_half" [(.var "a")])]),
  .expr (.pOut [(.var "a")]),
  .expr (.pOut [(.call "map_pop_half" [(.arr [])])]),
  .expr (.pOut [(.call "countdown" [(.int 3)])]),
  .expr (.pOut [(.call "countdown" [(.int 0)])]),
  .expr (.assign "b" (.arr [(.int 4), (.int 5), (.int 6), (.int 7)])),
  .expr (.pOut [(.call "scaled_pop_half" [(.var "b")])]),
  .expr (.pOut [(.var "b")])]

end SpinelSem.FromRuby.MapMutating

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MapMutating.Code

open SpinelSem

/-- `def map_pop_half(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «map_pop_half» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "pop" []
    binop .mul (← var "x") (← lit 10)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «map_pop_half_eq» (call : Callee) : denote call MapMutating.«map_pop_half».body = «map_pop_half» call := by
  simp only [MapMutating.«map_pop_half», «map_pop_half», denote_unfold] <;> rfl

/-- `def countdown(k)` を翻訳した Lean のコード（引数はローカル変数 `k`）。 -/
def «countdown» (call : Callee) : RubyM Value := do
  let _ ← assign "xs" (← arrLit [← var "k"])
  sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .gt (← var "x") (← lit 0)).truthy then (do
        dispatch call (← var "xs") "<<" [← binop .sub (← var "x") (← lit 1)]
      ) else (do
        pure .nil
      )
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «countdown_eq» (call : Callee) : denote call MapMutating.«countdown».body = «countdown» call := by
  simp only [MapMutating.«countdown», «countdown», denote_unfold] <;> rfl

/-- `def scaled_pop_half(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «scaled_pop_half» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← dispatch call (← var "xs") "pop" []
    binop .mul (← var "x") (← var "i")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «scaled_pop_half_eq» (call : Callee) : denote call MapMutating.«scaled_pop_half».body = «scaled_pop_half» call := by
  simp only [MapMutating.«scaled_pop_half», «scaled_pop_half», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MapMutating.Code
