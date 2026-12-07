-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/safe_nav.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SafeNav

open SpinelSem

/-- `class Node` の `def initialize(val, nxt)` -/
def Node.«initialize» : MethodDef where
  name := "initialize"
  params := ["val", "nxt"]
  body := (.seq (.ivarSet "@val" (.var "val")) (.ivarSet "@nxt" (.var "nxt")))

/-- `class Node` -/
def «Node» : ClassDef where
  name := "Node"
  members := [.reader "val", .reader "nxt", .defn Node.«initialize»]

/-- `def len_or_nil(s)` -/
def «len_or_nil» : MethodDef where
  name := "len_or_nil"
  params := ["s"]
  body := (.ite (.isA (.assign "%sn0" (.var "s")) "NilClass") .nil (.send (.var "%sn0") "length" []))

/-- `def second_val(n)` -/
def «second_val» : MethodDef where
  name := "second_val"
  params := ["n"]
  body := (.ite (.isA (.assign "%sn1" (.ite (.isA (.assign "%sn2" (.var "n")) "NilClass") .nil (.send (.var "%sn2") "nxt" []))) "NilClass") .nil (.send (.var "%sn1") "val" []))

/-- `def count_calls(x)` -/
def «count_calls» : MethodDef where
  name := "count_calls"
  params := ["x"]
  body := (.seq (.assign "c" (.int 0)) (.seq (.assign "r" (.ite (.isA (.assign "%sn3" (.var "x")) "NilClass") .nil (.send (.var "%sn3") "push" [(.assign "c" (.binop .add (.var "c") (.int 1)))]))) (.arr [(.var "r"), (.var "c")])))

/-- `tests/programs/safe_nav.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Node»,
  .defn «len_or_nil»,
  .defn «second_val»,
  .defn «count_calls»,
  .expr (.assign "list" (.new "Node" [(.int 1), (.new "Node" [(.int 2), .nil])])),
  .expr (.pOut [(.call "second_val" [(.var "list")])]),
  .expr (.pOut [(.call "second_val" [(.new "Node" [(.int 3), .nil])])]),
  .expr (.pOut [(.call "second_val" [.nil])]),
  .expr (.pOut [(.call "len_or_nil" [(.str "abc")])]),
  .expr (.pOut [(.call "len_or_nil" [.nil])]),
  .expr (.pOut [(.call "count_calls" [.nil])]),
  .expr (.pOut [(.call "count_calls" [(.arr [(.int 0)])])]),
  .expr (.pOut [(.ite (.isA (.assign "%sn4" (.bool false)) "NilClass") .nil (.send (.var "%sn4") "to_s" []))]),
  .expr (.pOut [(.ite (.isA (.assign "%sn5" .nil) "NilClass") .nil (.send (.var "%sn5") "length" []))]),
  .expr (.assign "a" (.arr [(.int 3), (.int 1), (.int 2)])),
  .expr (.pOut [(.ite (.isA (.assign "%sn6" (.var "a")) "NilClass") .nil (.sendBlock (.var "%sn6") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 2))))]),
  .expr (.assign "b" .nil),
  .expr (.pOut [(.ite (.isA (.assign "%sn7" (.var "b")) "NilClass") .nil (.sendBlock (.var "%sn7") "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 2))))]),
  .expr (.pOut [(.ite (.isA (.assign "%sn8" (.var "b")) "NilClass") .nil (.send (.var "%sn8") "push" [(.puts [(.str "not evaluated")])]))]),
  .expr (.pOut [(.ite (.isA (.assign "%sn9" (.var "a")) "NilClass") .nil (.send (.var "%sn9") "push" [(.puts [(.str "evaluated")])]))])]

end SpinelSem.FromRuby.SafeNav

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SafeNav.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Node` の `def initialize(val, nxt)` を翻訳した Lean のコード。 -/
def Node.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@val" (← var "val")
  ivarSet "@nxt" (← var "nxt")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Node.«initialize_eq» (call : Callee) : denote call SafeNav.Node.«initialize».body = Node.«initialize» call := by
  simp only [SafeNav.Node.«initialize», Node.«initialize», denote_unfold] <;> rfl

/-- `def len_or_nil(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «len_or_nil» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← assign "%sn0" (← var "s"))).truthy then
    pure .nil
  else
    dispatch call (← var "%sn0") "length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «len_or_nil_eq» (call : Callee) : denote call SafeNav.«len_or_nil».body = «len_or_nil» call := by
  simp only [SafeNav.«len_or_nil», «len_or_nil», denote_unfold] <;> rfl

/-- `def second_val(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «second_val» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← assign "%sn1" (← (if (← isAM "NilClass" (← assign "%sn2" (← var "n"))).truthy then (do pure .nil) else (do dispatch call (← var "%sn2") "nxt" []))))).truthy then
    pure .nil
  else
    dispatch call (← var "%sn1") "val" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «second_val_eq» (call : Callee) : denote call SafeNav.«second_val».body = «second_val» call := by
  simp only [SafeNav.«second_val», «second_val», denote_unfold] <;> rfl

/-- `def count_calls(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «count_calls» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← lit 0)
  let _ ← assign "r" (← (if (← isAM "NilClass" (← assign "%sn3" (← var "x"))).truthy then (do pure .nil) else (do dispatch call (← var "%sn3") "push" [← assign "c" (← binop .add (← var "c") (← lit 1))])))
  arrLit [← var "r", ← var "c"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_calls_eq» (call : Callee) : denote call SafeNav.«count_calls».body = «count_calls» call := by
  simp only [SafeNav.«count_calls», «count_calls», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SafeNav.Code
