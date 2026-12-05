-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/group_mutating.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GroupMutating

open SpinelSem

/-- `def group_pop_half(xs)` -/
def «group_pop_half» : MethodDef where
  name := "group_pop_half"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.seq (.send (.var "xs") "pop" []) (.var "x")))

/-- `def group_grow(xs)` -/
def «group_grow» : MethodDef where
  name := "group_grow"
  params := ["xs"]
  body := (.seq (.assign "g" (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.var "x") (.int 10)) (.send (.var "xs") "<<" [(.binop .mul (.var "x") (.int 10))]) .nil) (.binop .mod (.var "x") (.int 2))))) (.arr [(.var "g"), (.var "xs")]))

/-- `def hash_group_seen(h)` -/
def «hash_group_seen» : MethodDef where
  name := "hash_group_seen"
  params := ["h"]
  body := (.seq (.assign "seen" (.arr [])) (.seq (.assign "g" (.sendBlock (.var "h") "group_by" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "seen") "<<" [(.var "k")]) (.var "v")))) (.arr [(.var "g"), (.var "seen")])))

/-- `def hash_group_bump(h)` -/
def «hash_group_bump» : MethodDef where
  name := "hash_group_bump"
  params := ["h"]
  body := (.seq (.assign "g" (.sendBlock (.var "h") "group_by" [] ["k", "v"] ["k", "v"] (.seq (.ite (.send (.var "h") "key?" [(.binop .add (.var "k") (.int 1))]) (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 1)), (.binop .add (.send (.var "h") "[]" [(.binop .add (.var "k") (.int 1))]) (.int 1))]) .nil) (.binop .mod (.var "v") (.int 2))))) (.arr [(.var "g"), (.var "h")]))

/-- `tests/programs/group_mutating.rb` のプログラム全体。 -/
def program : Program := [
  .defn «group_pop_half»,
  .defn «group_grow»,
  .defn «hash_group_seen»,
  .defn «hash_group_bump»,
  .expr (.assign "a" (.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])),
  .expr (.pOut [(.call "group_pop_half" [(.var "a")])]),
  .expr (.pOut [(.var "a")]),
  .expr (.pOut [(.call "group_pop_half" [(.arr [(.int 7)])])]),
  .expr (.pOut [(.call "group_pop_half" [(.arr [])])]),
  .expr (.pOut [(.call "group_grow" [(.arr [(.int 1), (.int 8), (.int 3)])])]),
  .expr (.pOut [(.call "group_grow" [(.arr [(.int 20), (.int 31)])])]),
  .expr (.pOut [(.call "hash_group_seen" [(.hash [.nil, (.int 1), (.str "a"), (.int 2), (.str "b"), (.int 3), (.str "a"), (.int 4), (.str "c")])])]),
  .expr (.pOut [(.call "hash_group_seen" [(.hash [.nil, (.str "x"), (.int 1), (.str "y"), (.int 1)])])]),
  .expr (.pOut [(.call "hash_group_seen" [(.hash [.nil])])]),
  .expr (.pOut [(.call "hash_group_bump" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 31)])])]),
  .expr (.pOut [(.call "hash_group_bump" [(.hash [.nil, (.int 5), (.int 0)])])])]

end SpinelSem.FromRuby.GroupMutating

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GroupMutating.Code

open SpinelSem

/-- `def group_pop_half(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_pop_half» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "xs") "pop" []
    var "x"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_pop_half_eq» (call : Callee) : denote call GroupMutating.«group_pop_half».body = «group_pop_half» call := by
  simp only [GroupMutating.«group_pop_half», «group_pop_half», denote_unfold] <;> rfl

/-- `def group_grow(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_grow» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 10)).truthy then (do
        dispatch call (← var "xs") "<<" [← binop .mul (← var "x") (← lit 10)]
      ) else (do
        pure .nil
      )
    binop .mod (← var "x") (← lit 2)
  )))
  arrLit [← var "g", ← var "xs"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_grow_eq» (call : Callee) : denote call GroupMutating.«group_grow».body = «group_grow» call := by
  simp only [GroupMutating.«group_grow», «group_grow», denote_unfold] <;> rfl

/-- `def hash_group_seen(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_group_seen» (call : Callee) : RubyM Value := do
  let _ ← assign "seen" (← arrLit [])
  let _ ← assign "g" (← sendBlock call (← var "h") "group_by" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "seen") "<<" [← var "k"]
    var "v"
  )))
  arrLit [← var "g", ← var "seen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_group_seen_eq» (call : Callee) : denote call GroupMutating.«hash_group_seen».body = «hash_group_seen» call := by
  simp only [GroupMutating.«hash_group_seen», «hash_group_seen», denote_unfold] <;> rfl

/-- `def hash_group_bump(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_group_bump» (call : Callee) : RubyM Value := do
  let _ ← assign "g" (← sendBlock call (← var "h") "group_by" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← if (← dispatch call (← var "h") "key?" [← binop .add (← var "k") (← lit 1)]).truthy then (do
        dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 1), ← binop .add (← dispatch call (← var "h") "[]" [← binop .add (← var "k") (← lit 1)]) (← lit 1)]
      ) else (do
        pure .nil
      )
    binop .mod (← var "v") (← lit 2)
  )))
  arrLit [← var "g", ← var "h"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_group_bump_eq» (call : Callee) : denote call GroupMutating.«hash_group_bump».body = «hash_group_bump» call := by
  simp only [GroupMutating.«hash_group_bump», «hash_group_bump», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GroupMutating.Code
