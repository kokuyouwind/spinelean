-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_tally_group.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatTallyGroup

open SpinelSem

/-- `def count_f(xs)` -/
def «count_f» : MethodDef where
  name := "count_f"
  params := ["xs"]
  body := (.send (.var "xs") "tally" [])

/-- `def group_f(xs)` -/
def «group_f» : MethodDef where
  name := "group_f"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.var "x"))

/-- `def group_zero(xs)` -/
def «group_zero» : MethodDef where
  name := "group_zero"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.binop .mul (.var "x") (.float 0 (-1))))

/-- `def group_floor(xs)` -/
def «group_floor» : MethodDef where
  name := "group_floor"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.send (.send (.var "x") "floor" []) "to_f" []))

/-- `tests/programs/float_tally_group.rb` のプログラム全体。 -/
def program : Program := [
  .defn «count_f»,
  .defn «group_f»,
  .defn «group_zero»,
  .defn «group_floor»,
  .expr (.assign "nan" (.binop .div (.float 0 (-1)) (.float 0 (-1)))),
  .expr (.pOut [(.call "count_f" [(.arr [(.float 15 (-1)), (.neg (.float 0 (-1))), (.float 15 (-1)), (.float 0 (-1)), (.float 20 (-1)), (.neg (.float 0 (-1)))])])]),
  .expr (.pOut [(.call "count_f" [(.arr [(.float 0 (-1)), (.var "nan"), (.float 0 (-1))])])]),
  .expr (.pOut [(.call "count_f" [(.arr [])])]),
  .expr (.pOut [(.call "count_f" [(.arr [(.int 3), (.float 30 (-1)), (.int 3)])])]),
  .expr (.pOut [(.call "group_f" [(.arr [(.neg (.float 0 (-1))), (.float 10 (-1)), (.float 0 (-1)), (.float 10 (-1))])])]),
  .expr (.pOut [(.call "group_f" [(.arr [(.var "nan"), (.float 25 (-1))])])]),
  .expr (.pOut [(.call "group_zero" [(.arr [(.float 15 (-1)), (.neg (.float 20 (-1))), (.float 30 (-1)), (.neg (.float 5 (-1)))])])]),
  .expr (.pOut [(.call "group_zero" [(.arr [(.neg (.float 10 (-1))), (.var "nan"), (.float 20 (-1))])])]),
  .expr (.pOut [(.call "group_floor" [(.arr [(.float 12 (-1)), (.float 19 (-1)), (.float 25 (-1)), (.neg (.float 5 (-1))), (.float 20 (-1))])])]),
  .expr (.assign "t" (.call "count_f" [(.arr [(.float 0 (-1)), (.neg (.float 0 (-1)))])])),
  .expr (.pOut [(.send (.var "t") "[]" [(.neg (.float 0 (-1)))])]),
  .expr (.pOut [(.send (.var "t") "keys" [])]),
  .expr (.assign "g" (.call "group_zero" [(.arr [(.neg (.float 30 (-1))), (.float 40 (-1))])])),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.send (.var "g") "[]" [(.float 0 (-1))])])]

end SpinelSem.FromRuby.FloatTallyGroup

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatTallyGroup.Code

open SpinelSem

/-- `def count_f(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_f» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "tally" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_f_eq» (call : Callee) : denote call FloatTallyGroup.«count_f».body = «count_f» call := by
  simp only [FloatTallyGroup.«count_f», «count_f», denote_unfold] <;> rfl

/-- `def group_f(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_f» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_f_eq» (call : Callee) : denote call FloatTallyGroup.«group_f».body = «group_f» call := by
  simp only [FloatTallyGroup.«group_f», «group_f», denote_unfold] <;> rfl

/-- `def group_zero(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_zero» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    binop .mul (← var "x") (← floatLitM 0 (-1))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_zero_eq» (call : Callee) : denote call FloatTallyGroup.«group_zero».body = «group_zero» call := by
  simp only [FloatTallyGroup.«group_zero», «group_zero», denote_unfold] <;> rfl

/-- `def group_floor(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_floor» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    dispatch call (← dispatch call (← var "x") "floor" []) "to_f" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_floor_eq» (call : Callee) : denote call FloatTallyGroup.«group_floor».body = «group_floor» call := by
  simp only [FloatTallyGroup.«group_floor», «group_floor», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatTallyGroup.Code
