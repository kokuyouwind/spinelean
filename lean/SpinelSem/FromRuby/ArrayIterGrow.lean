-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/array_iter_grow.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayIterGrow

open SpinelSem

/-- `def map_upto(xs, m)` -/
def «map_upto» : MethodDef where
  name := "map_upto"
  params := ["xs", "m"]
  body := (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.send (.var "xs") "size" []) (.var "m")) (.send (.var "xs") "<<" [(.var "x")]) .nil) (.var "x")))

/-- `def map_forever(xs)` -/
def «map_forever» : MethodDef where
  name := "map_forever"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.seq (.send (.var "xs") "<<" [(.var "x")]) (.var "x")))

/-- `def ewi_forever(xs)` -/
def «ewi_forever» : MethodDef where
  name := "ewi_forever"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "each_with_index" [] ["x", "i"] ["x", "i"] (.send (.var "xs") "<<" [(.var "i")]))

/-- `def ewo_forever(xs)` -/
def «ewo_forever» : MethodDef where
  name := "ewo_forever"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "each_with_object" [(.var "xs")] ["x", "ys"] ["x", "ys"] (.send (.var "ys") "<<" [(.var "x")]))

/-- `def inject_forever(xs)` -/
def «inject_forever» : MethodDef where
  name := "inject_forever"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "inject" [(.int 0)] ["n", "x"] ["n", "x"] (.seq (.send (.var "xs") "<<" [(.var "x")]) (.binop .add (.var "n") (.int 1))))

/-- `tests/programs/array_iter_grow.rb` のプログラム全体。 -/
def program : Program := [
  .defn «map_upto»,
  .defn «map_forever»,
  .defn «ewi_forever»,
  .defn «ewo_forever»,
  .defn «inject_forever»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2)])),
  .expr (.pOut [(.call "map_upto" [(.var "a"), (.int 5)]), (.var "a")]),
  .expr (.assign "b" (.arr [(.sym "p"), (.sym "q"), (.sym "r")])),
  .expr (.pOut [(.call "map_upto" [(.var "b"), (.int 2)]), (.var "b")]),
  .expr (.pOut [(.call "map_forever" [(.arr [])]), (.call "ewi_forever" [(.arr [])]), (.call "ewo_forever" [(.arr [])]), (.call "inject_forever" [(.arr [])])]),
  .expr (.assign "c" (.arr [(.int 7)])),
  .expr (.pOut [(.sendBlock (.var "c") "select" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.send (.var "c") "size" []) (.int 3)) (.send (.var "c") "<<" [(.var "x")]) .nil) (.bool true))), (.var "c")]),
  .expr (.assign "d" (.arr [(.int 1), (.int 2)])),
  .expr (.pOut [(.send (.send (.var "d") "each_with_index" []) "to_a" []), (.sendBlock (.var "d") "each_with_index" [] ["x", "i"] ["x", "i"] (.ite (.binop .lt (.var "i") (.int 2)) (.send (.var "d") "<<" [(.binop .mul (.var "x") (.int 10))]) .nil)), (.var "d")]),
  .expr (.assign "e" (.arr [(.int 5)])),
  .expr (.pOut [(.sendBlock (.var "e") "inject" [(.int 0)] ["n", "x"] ["n", "x"] (.seq (.ite (.binop .lt (.send (.var "e") "size" []) (.int 4)) (.send (.var "e") "<<" [(.var "x")]) .nil) (.binop .add (.var "n") (.var "x")))), (.send (.sendBlock (.var "e") "reject" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.send (.var "e") "size" []) (.int 6)) (.send (.var "e") "<<" [(.var "x")]) .nil) (.bool false))) "size" []), (.var "e")]),
  .expr (.assign "f" (.arr [(.int 3)])),
  .expr (.pOut [(.sendBlock (.var "f") "count" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.send (.var "f") "size" []) (.int 3)) (.send (.var "f") "<<" [(.var "x")]) .nil) (.bool true))), (.var "f")])]

end SpinelSem.FromRuby.ArrayIterGrow

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayIterGrow.Code

open SpinelSem

/-- `def map_upto(xs, m)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `m`）。 -/
def «map_upto» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "xs") "size" []) (← var "m")).truthy then (do
        dispatch call (← var "xs") "<<" [← var "x"]
      ) else (do
        pure .nil
      )
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «map_upto_eq» (call : Callee) : denote call ArrayIterGrow.«map_upto».body = «map_upto» call := by
  simp only [ArrayIterGrow.«map_upto», «map_upto», denote_unfold] <;> rfl

/-- `def map_forever(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «map_forever» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "<<" [← var "x"]
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «map_forever_eq» (call : Callee) : denote call ArrayIterGrow.«map_forever».body = «map_forever» call := by
  simp only [ArrayIterGrow.«map_forever», «map_forever», denote_unfold] <;> rfl

/-- `def ewi_forever(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewi_forever» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "each_with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    dispatch call (← var "xs") "<<" [← var "i"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewi_forever_eq» (call : Callee) : denote call ArrayIterGrow.«ewi_forever».body = «ewi_forever» call := by
  simp only [ArrayIterGrow.«ewi_forever», «ewi_forever», denote_unfold] <;> rfl

/-- `def ewo_forever(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «ewo_forever» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "each_with_object" [← var "xs"] (blockM ["x", "ys"] ["x", "ys"] (do
    dispatch call (← var "ys") "<<" [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ewo_forever_eq» (call : Callee) : denote call ArrayIterGrow.«ewo_forever».body = «ewo_forever» call := by
  simp only [ArrayIterGrow.«ewo_forever», «ewo_forever», denote_unfold] <;> rfl

/-- `def inject_forever(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «inject_forever» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "inject" [← lit 0] (blockM ["n", "x"] ["n", "x"] (do
    let _ ← dispatch call (← var "xs") "<<" [← var "x"]
    binop .add (← var "n") (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «inject_forever_eq» (call : Callee) : denote call ArrayIterGrow.«inject_forever».body = «inject_forever» call := by
  simp only [ArrayIterGrow.«inject_forever», «inject_forever», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayIterGrow.Code
