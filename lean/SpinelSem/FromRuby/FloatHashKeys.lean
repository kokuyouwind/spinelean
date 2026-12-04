-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/float_hash_keys.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.FloatHashKeys

open SpinelSem

/-- `def dedup_f(xs)` -/
def «dedup_f» : MethodDef where
  name := "dedup_f"
  params := ["xs"]
  body := (.send (.var "xs") "uniq" [])

/-- `def count_f(xs)` -/
def «count_f» : MethodDef where
  name := "count_f"
  params := ["xs"]
  body := (.send (.var "xs") "tally" [])

/-- `def look(h, k)` -/
def «look» : MethodDef where
  name := "look"
  params := ["h", "k"]
  body := (.send (.var "h") "[]" [(.var "k")])

/-- `def drop_f(xs, ys)` -/
def «drop_f» : MethodDef where
  name := "drop_f"
  params := ["xs", "ys"]
  body := (.binop .sub (.var "xs") (.var "ys"))

/-- `tests/programs/float_hash_keys.rb` のプログラム全体。 -/
def program : Program := [
  .defn «dedup_f»,
  .defn «count_f»,
  .defn «look»,
  .defn «drop_f»,
  .expr (.assign "nan" (.binop .div (.float 0 (-1)) (.float 0 (-1)))),
  .expr (.assign "z" (.neg (.float 0 (-1)))),
  .expr (.pOut [(.call "dedup_f" [(.arr [(.float 0 (-1)), (.neg (.float 0 (-1))), (.float 15 (-1)), (.float 0 (-1))])])]),
  .expr (.pOut [(.call "dedup_f" [(.arr [(.neg (.float 0 (-1))), (.float 25 (-1)), (.float 0 (-1))])])]),
  .expr (.pOut [(.call "dedup_f" [(.arr [(.float 10 (-1)), (.var "nan"), (.float 10 (-1)), (.neg (.float 0 (-1)))])])]),
  .expr (.pOut [(.call "count_f" [(.arr [(.float 0 (-1)), (.neg (.float 0 (-1))), (.float 20 (-1)), (.neg (.float 0 (-1)))])])]),
  .expr (.pOut [(.call "count_f" [(.arr [(.var "nan"), (.float 10 (-1)), (.float 10 (-1))])])]),
  .expr (.assign "h" (.hash [.nil, (.float 0 (-1)), (.str "zero"), (.float 15 (-1)), (.str "x")])),
  .expr (.pOut [(.call "look" [(.var "h"), (.var "z")])]),
  .expr (.pOut [(.call "look" [(.var "h"), (.float 0 (-1))])]),
  .expr (.pOut [(.send (.var "h") "key?" [(.var "z")])]),
  .expr (.pOut [(.send (.var "h") "fetch" [(.var "z")])]),
  .expr (.send (.var "h") "[]=" [(.var "z"), (.str "neg")]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.send (.var "h") "delete" [(.var "z")])]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "g" (.hash [.nil, (.var "z"), (.int 1)])),
  .expr (.send (.var "g") "[]=" [(.float 0 (-1)), (.binop .add (.send (.var "g") "[]" [(.float 0 (-1))]) (.int 1))]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.send (.var "g") "key?" [(.var "nan")])]),
  .expr (.pOut [(.call "look" [(.var "g"), (.var "nan")])]),
  .expr (.send (.var "g") "[]=" [(.var "nan"), (.int 7)]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.send (.var "g") "size" [])]),
  .expr (.pOut [(.send (.var "g") "keys" [])]),
  .expr (.pOut [(.binop .eq (.hash [.nil, (.float 0 (-1)), (.int 1)]) (.hash [.nil, (.var "z"), (.int 1)]))]),
  .expr (.pOut [(.binop .eq (.hash [.nil, (.var "z"), (.int 1), (.float 20 (-1)), (.int 3)]) (.hash [.nil, (.float 20 (-1)), (.int 3), (.float 0 (-1)), (.int 1)]))]),
  .expr (.pOut [(.binop .eq (.hash [.nil, (.var "nan"), (.int 1)]) (.hash [.nil, (.float 0 (-1)), (.int 1)]))]),
  .expr (.pOut [(.call "drop_f" [(.arr [(.float 0 (-1)), (.float 10 (-1)), (.neg (.float 0 (-1))), (.float 20 (-1))]), (.arr [(.var "z")])])]),
  .expr (.pOut [(.call "drop_f" [(.arr [(.var "nan"), (.float 10 (-1))]), (.arr [(.float 10 (-1))])])]),
  .expr (.pOut [(.call "drop_f" [(.arr [(.float 10 (-1)), (.float 20 (-1))]), (.arr [(.var "nan"), (.float 20 (-1))])])]),
  .expr (.pOut [(.sendBlock (.arr [(.neg (.float 0 (-1))), (.int 3), (.neg (.float 0 (-1)))]) "group_by" [] ["x"] ["x"] (.var "x"))]),
  .expr (.pOut [(.sendBlock (.arr [(.float 15 (-1)), (.neg (.float 0 (-1))), (.float 25 (-1))]) "uniq" [] ["x"] ["x"] (.binop .mul (.var "x") (.float 0 (-1))))]),
  .expr (.assign "k" (.hash [.nil, (.neg (.float 0 (-1))), (.sym "a"), (.float 0 (-1)), (.sym "b")])),
  .expr (.pOut [(.var "k")]),
  .expr (.rescue (.send (.hash [.nil]) "fetch" [(.var "z")]) [{ classes := ["KeyError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.FloatHashKeys

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.FloatHashKeys.Code

open SpinelSem

/-- `def dedup_f(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «dedup_f» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "uniq" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «dedup_f_eq» (call : Callee) : denote call FloatHashKeys.«dedup_f».body = «dedup_f» call := by
  simp only [FloatHashKeys.«dedup_f», «dedup_f», denote_unfold] <;> rfl

/-- `def count_f(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «count_f» (call : Callee) : RubyM Value := do
  dispatch call (← var "xs") "tally" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_f_eq» (call : Callee) : denote call FloatHashKeys.«count_f».body = «count_f» call := by
  simp only [FloatHashKeys.«count_f», «count_f», denote_unfold] <;> rfl

/-- `def look(h, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `k`）。 -/
def «look» (call : Callee) : RubyM Value := do
  dispatch call (← var "h") "[]" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «look_eq» (call : Callee) : denote call FloatHashKeys.«look».body = «look» call := by
  simp only [FloatHashKeys.«look», «look», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def drop_f(xs, ys)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `ys`）。 -/
def «drop_f» (call : Callee) : RubyM Value := do
  binop .sub (← var "xs") (← var "ys")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «drop_f_eq» (call : Callee) : denote call FloatHashKeys.«drop_f».body = «drop_f» call := by
  simp only [FloatHashKeys.«drop_f», «drop_f», denote_unfold] <;> rfl

end SpinelSem.FromRuby.FloatHashKeys.Code
