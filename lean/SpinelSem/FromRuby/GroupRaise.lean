-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/group_raise.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GroupRaise

open SpinelSem

/-- `def hash_group_raise(h)` -/
def «hash_group_raise» : MethodDef where
  name := "hash_group_raise"
  params := ["h"]
  body := (.sendBlock (.var "h") "group_by" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 100)), (.var "v")]) (.var "v")))

/-- `def hash_group_rescue(h)` -/
def «hash_group_rescue» : MethodDef where
  name := "hash_group_rescue"
  params := ["h"]
  body := (.rescue (.sendBlock (.var "h") "group_by" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 100)), (.var "v")]) (.var "v"))) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.seq (.send (.var "h") "[]=" [(.int 0), (.int (-1))]) (.arr [(.send (.var "e") "message" []), (.var "h")]))])

/-- `tests/programs/group_raise.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_group_raise»,
  .defn «hash_group_rescue»,
  .expr (.rescue (.call "hash_group_raise" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20)])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "hash_group_rescue" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20)])])]),
  .expr (.pOut [(.call "hash_group_rescue" [(.hash [.nil, (.int 5), (.str "a")])])])]

end SpinelSem.FromRuby.GroupRaise

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GroupRaise.Code

open SpinelSem

/-- `def hash_group_raise(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_group_raise» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "group_by" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
    var "v"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_group_raise_eq» (call : Callee) : denote call GroupRaise.«hash_group_raise».body = «hash_group_raise» call := by
  simp only [GroupRaise.«hash_group_raise», «hash_group_raise», denote_unfold] <;> rfl

/-- `def hash_group_rescue(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_group_rescue» (call : Callee) : RubyM Value := do
  rescueM (do
    sendBlock call (← var "h") "group_by" [] (blockM ["k", "v"] ["k", "v"] (do
      let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
      var "v"
    ))
  ) [{ classes := ["RuntimeError"], var := some (.var "e") }] [
    (do
      let _ ← dispatch call (← var "h") "[]=" [← lit 0, ← lit (-1)]
      arrLit [← dispatch call (← var "e") "message" [], ← var "h"]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_group_rescue_eq» (call : Callee) : denote call GroupRaise.«hash_group_rescue».body = «hash_group_rescue» call := by
  simp only [GroupRaise.«hash_group_rescue», «hash_group_rescue», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GroupRaise.Code
