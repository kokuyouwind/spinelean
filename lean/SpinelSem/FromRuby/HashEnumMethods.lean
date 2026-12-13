-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_enum_methods.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashEnumMethods

open SpinelSem

/-- `def scores()` -/
def «scores» : MethodDef where
  name := "scores"
  params := []
  body := (.hash [.nil, (.sym "alice"), (.int 3), (.sym "bob"), (.int 5), (.sym "carol"), (.int 4)])

/-- `def total_keys(h)` -/
def «total_keys» : MethodDef where
  name := "total_keys"
  params := ["h"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "h") "each_key" [] ["k"] ["k"] (.assign "n" (.binop .add (.var "n") (.send (.var "k") "size" [])))) (.var "n")))

/-- `def doubled(h)` -/
def «doubled» : MethodDef where
  name := "doubled"
  params := ["h"]
  body := (.sendBlock (.var "h") "transform_values" [] ["v"] ["v"] (.binop .mul (.var "v") (.int 2)))

/-- `def bump!(h)` -/
def «bump!» : MethodDef where
  name := "bump!"
  params := ["h"]
  body := (.sendBlock (.var "h") "transform_values!" [] ["v"] ["v"] (.binop .add (.var "v") (.int 1)))

/-- `def shift_keys!(h)` -/
def «shift_keys!» : MethodDef where
  name := "shift_keys!"
  params := ["h"]
  body := (.sendBlock (.var "h") "transform_keys!" [] ["k"] ["k"] (.binop .add (.var "k") (.int 1)))

/-- `tests/programs/hash_enum_methods.rb` のプログラム全体。 -/
def program : Program := [
  .defn «scores»,
  .defn «total_keys»,
  .defn «doubled»,
  .defn «bump!»,
  .defn «shift_keys!»,
  .expr (.assign "h" (.call "scores" [])),
  .expr (.pOut [(.send (.var "h") "drop" [(.int 1)])]),
  .expr (.pOut [(.sendBlock (.var "h") "one?" [] ["k", "v"] ["k", "v"] (.binop .gt (.var "v") (.int 4)))]),
  .expr (.pOut [(.sendBlock (.var "h") "grep" [(.arr [(.sym "bob"), (.int 5)])] ["kv"] ["kv"] (.send (.var "kv") "[]" [(.int 0)]))]),
  .expr (.pOut [(.send (.var "h") "grep_v" [(.arr [(.sym "bob"), (.int 5)])])]),
  .expr (.pOut [(.send (.var "h") "max" [])]),
  .expr (.pOut [(.send (.var "h") "min" [])]),
  .expr (.pOut [(.call "total_keys" [(.var "h")])]),
  .expr (.assign "sum" (.int 0)),
  .expr (.sendBlock (.var "h") "each_value" [] ["v"] ["v"] (.assign "sum" (.binop .add (.var "sum") (.var "v")))),
  .expr (.pOut [(.var "sum")]),
  .expr (.pOut [(.call "doubled" [(.var "h")])]),
  .expr (.pOut [(.sendBlock (.var "h") "transform_keys" [] ["k"] ["k"] (.send (.var "k") "to_s" []))]),
  .expr (.call "bump!" [(.var "h")]),
  .expr (.pOut [(.var "h")]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.sym "a"), (.int 2), (.sym "b"), (.int 3), (.sym "c")])),
  .expr (.pOut [(.call "shift_keys!" [(.var "g")])]),
  .expr (.sendBlock (.var "h") "each_entry" [] ["kv"] ["kv"] (.printOut [(.send (.var "kv") "[]" [(.int 0)]), (.str " ")])),
  .expr (.puts [])]

end SpinelSem.FromRuby.HashEnumMethods

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashEnumMethods.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def scores()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «scores» (call : Callee) : RubyM Value := do
  hashLit [.nil, ← symLit "alice", ← lit 3, ← symLit "bob", ← lit 5, ← symLit "carol", ← lit 4]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «scores_eq» (call : Callee) : denote call HashEnumMethods.«scores».body = «scores» call := by
  simp only [HashEnumMethods.«scores», «scores», denote_unfold] <;> rfl

/-- `def total_keys(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «total_keys» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "h") "each_key" [] (blockM ["k"] ["k"] (do
    assign "n" (← binop .add (← var "n") (← dispatch call (← var "k") "size" []))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «total_keys_eq» (call : Callee) : denote call HashEnumMethods.«total_keys».body = «total_keys» call := by
  simp only [HashEnumMethods.«total_keys», «total_keys», denote_unfold] <;> rfl

/-- `def doubled(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «doubled» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "transform_values" [] (blockM ["v"] ["v"] (do
    binop .mul (← var "v") (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «doubled_eq» (call : Callee) : denote call HashEnumMethods.«doubled».body = «doubled» call := by
  simp only [HashEnumMethods.«doubled», «doubled», denote_unfold] <;> rfl

/-- `def bump!(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «bump!» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "transform_values!" [] (blockM ["v"] ["v"] (do
    binop .add (← var "v") (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bump!_eq» (call : Callee) : denote call HashEnumMethods.«bump!».body = «bump!» call := by
  simp only [HashEnumMethods.«bump!», «bump!», denote_unfold] <;> rfl

/-- `def shift_keys!(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «shift_keys!» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "transform_keys!" [] (blockM ["k"] ["k"] (do
    binop .add (← var "k") (← lit 1)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shift_keys!_eq» (call : Callee) : denote call HashEnumMethods.«shift_keys!».body = «shift_keys!» call := by
  simp only [HashEnumMethods.«shift_keys!», «shift_keys!», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashEnumMethods.Code
