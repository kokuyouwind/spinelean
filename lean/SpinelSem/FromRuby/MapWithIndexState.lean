-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/map_with_index_state.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MapWithIndexState

open SpinelSem

/-- `def running(xs)` -/
def «running» : MethodDef where
  name := "running"
  params := ["xs"]
  body := (.seq (.assign "t" (.int 0)) (.sendBlock (.send (.var "xs") "map" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i"))))))

/-- `def pairs(xs)` -/
def «pairs» : MethodDef where
  name := "pairs"
  params := ["xs"]
  body := (.sendBlock (.send (.var "xs") "map" []) "with_index" [] ["x", "i"] ["x", "i"] (.arr [(.var "i"), (.var "x")]))

/-- `def doubled_log(xs, log)` -/
def «doubled_log» : MethodDef where
  name := "doubled_log"
  params := ["xs", "log"]
  body := (.sendBlock (.send (.var "xs") "map" []) "with_index" [] ["x", "i"] ["x", "i"] (.seq (.send (.var "log") "<<" [(.var "i")]) (.binop .mul (.var "x") (.int 2))))

/-- `tests/programs/map_with_index_state.rb` のプログラム全体。 -/
def program : Program := [
  .defn «running»,
  .defn «pairs»,
  .defn «doubled_log»,
  .expr (.pOut [(.call "running" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])])]),
  .expr (.pOut [(.call "running" [(.arr [])])]),
  .expr (.pOut [(.call "pairs" [(.arr [(.int 7), (.int 8), (.int 9)])])]),
  .expr (.pOut [(.call "pairs" [(.arr [])])]),
  .expr (.assign "log" (.arr [])),
  .expr (.pOut [(.call "doubled_log" [(.arr [(.int 5), (.int 6)]), (.var "log")])]),
  .expr (.pOut [(.var "log")])]

end SpinelSem.FromRuby.MapWithIndexState

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MapWithIndexState.Code

open SpinelSem

/-- `def running(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «running» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  sendBlock call (← dispatch call (← var "xs") "map" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «running_eq» (call : Callee) : denote call MapWithIndexState.«running».body = «running» call := by
  simp only [MapWithIndexState.«running», «running», denote_unfold] <;> rfl

/-- `def pairs(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pairs» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    arrLit [← var "i", ← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pairs_eq» (call : Callee) : denote call MapWithIndexState.«pairs».body = «pairs» call := by
  simp only [MapWithIndexState.«pairs», «pairs», denote_unfold] <;> rfl

/-- `def doubled_log(xs, log)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `log`）。 -/
def «doubled_log» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "xs") "map" []) "with_index" [] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← dispatch call (← var "log") "<<" [← var "i"]
    binop .mul (← var "x") (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «doubled_log_eq» (call : Callee) : denote call MapWithIndexState.«doubled_log».body = «doubled_log» call := by
  simp only [MapWithIndexState.«doubled_log», «doubled_log», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MapWithIndexState.Code
