-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enum_self_select.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumSelfSelect

open SpinelSem

/-- `def pos_by_next(xs)` -/
def «pos_by_next» : MethodDef where
  name := "pos_by_next"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.sendBlock (.var "e") "select" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def nonpos_by_next(xs)` -/
def «nonpos_by_next» : MethodDef where
  name := "nonpos_by_next"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.sendBlock (.var "e") "reject" [] ["x"] ["x"] (.binop .gt (.send (.var "e") "next" []) (.int 0))))

/-- `def twice_pos(xs)` -/
def «twice_pos» : MethodDef where
  name := "twice_pos"
  params := ["xs"]
  body := (.seq (.assign "e" (.send (.var "xs") "each" [])) (.sendBlock (.var "e") "filter_map" [] ["x"] ["x", "y"] (.seq (.assign "y" (.send (.var "e") "next" [])) (.ite (.binop .gt (.var "x") (.int 0)) (.binop .add (.var "x") (.var "y")) .nil))))

/-- `tests/programs/enum_self_select.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pos_by_next»,
  .defn «nonpos_by_next»,
  .defn «twice_pos»,
  .expr (.pOut [(.call "pos_by_next" [(.arr [(.int 3), (.int (-1)), (.int 4), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "pos_by_next" [(.arr [])])]),
  .expr (.pOut [(.call "nonpos_by_next" [(.arr [(.int 3), (.int (-1)), (.int 4), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "twice_pos" [(.arr [(.int 3), (.int (-1)), (.int 4), (.int 0), (.int 5)])])]),
  .expr (.pOut [(.call "twice_pos" [(.arr [(.int (-2))])])])]

end SpinelSem.FromRuby.EnumSelfSelect

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumSelfSelect.Code

open SpinelSem

/-- `def pos_by_next(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «pos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  sendBlock call (← var "e") "select" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pos_by_next_eq» (call : Callee) : denote call EnumSelfSelect.«pos_by_next».body = «pos_by_next» call := by
  simp only [EnumSelfSelect.«pos_by_next», «pos_by_next», denote_unfold] <;> rfl

/-- `def nonpos_by_next(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «nonpos_by_next» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  sendBlock call (← var "e") "reject" [] (blockM ["x"] ["x"] (do
    binop .gt (← dispatch call (← var "e") "next" []) (← lit 0)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «nonpos_by_next_eq» (call : Callee) : denote call EnumSelfSelect.«nonpos_by_next».body = «nonpos_by_next» call := by
  simp only [EnumSelfSelect.«nonpos_by_next», «nonpos_by_next», denote_unfold] <;> rfl

/-- `def twice_pos(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «twice_pos» (call : Callee) : RubyM Value := do
  let _ ← assign "e" (← dispatch call (← var "xs") "each" [])
  sendBlock call (← var "e") "filter_map" [] (blockM ["x"] ["x", "y"] (do
    let _ ← assign "y" (← dispatch call (← var "e") "next" [])
    if (← binop .gt (← var "x") (← lit 0)).truthy then
      binop .add (← var "x") (← var "y")
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twice_pos_eq» (call : Callee) : denote call EnumSelfSelect.«twice_pos».body = «twice_pos» call := by
  simp only [EnumSelfSelect.«twice_pos», «twice_pos», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumSelfSelect.Code
