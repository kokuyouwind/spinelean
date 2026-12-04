-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/uniq_stateful.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UniqStateful

open SpinelSem

/-- `def uniq_mod_count(xs)` -/
def «uniq_mod_count» : MethodDef where
  name := "uniq_mod_count"
  params := ["xs"]
  body := (.seq (.assign "calls" (.int 0)) (.seq (.assign "r" (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .mod (.var "x") (.int 3))))) (.arr [(.var "r"), (.var "calls")])))

/-- `def batch_heads(xs, k)` -/
def «batch_heads» : MethodDef where
  name := "batch_heads"
  params := ["xs", "k"]
  body := (.seq (.assign "i" (.int 0)) (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.binop .div (.binop .sub (.var "i") (.int 1)) (.var "k")))))

/-- `def uniq_abs_logged(xs)` -/
def «uniq_abs_logged» : MethodDef where
  name := "uniq_abs_logged"
  params := ["xs"]
  body := (.sendBlock (.var "xs") "uniq" [] ["x"] ["x"] (.seq (.puts [(.interp [(.str "key "), (.send (.var "x") "abs" [])])]) (.send (.var "x") "abs" [])))

/-- `def uniq_seen(xs)` -/
def «uniq_seen» : MethodDef where
  name := "uniq_seen"
  params := ["xs"]
  body := (.seq (.assign "seen" (.arr [])) (.seq (.assign "r" (.sendBlock (.var "xs") "uniq" [] ["s"] ["s"] (.seq (.send (.var "seen") "<<" [(.send (.var "s") "length" [])]) (.send (.var "s") "length" [])))) (.arr [(.var "r"), (.var "seen")])))

/-- `tests/programs/uniq_stateful.rb` のプログラム全体。 -/
def program : Program := [
  .defn «uniq_mod_count»,
  .defn «batch_heads»,
  .defn «uniq_abs_logged»,
  .defn «uniq_seen»,
  .expr (.pOut [(.call "uniq_mod_count" [(.arr [(.int 4), (.int 7), (.int 2), (.int 9), (.int 5), (.int 3)])])]),
  .expr (.pOut [(.call "uniq_mod_count" [(.arr [(.int 1), (.int 1)])])]),
  .expr (.pOut [(.call "uniq_mod_count" [(.arr [])])]),
  .expr (.pOut [(.call "batch_heads" [(.arr [(.int 10), (.int 20), (.int 30), (.int 40), (.int 50), (.int 60), (.int 70)]), (.int 3)])]),
  .expr (.pOut [(.call "batch_heads" [(.arr [(.int 1), (.int 2)]), (.int 1)])]),
  .expr (.pOut [(.call "uniq_abs_logged" [(.arr [(.int 3), (.int (-3)), (.int 2), (.int (-2)), (.int 3)])])]),
  .expr (.pOut [(.call "uniq_seen" [(.arr [(.str "a"), (.str "bb"), (.str "c"), (.str "dd"), (.str "eee")])])])]

end SpinelSem.FromRuby.UniqStateful

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UniqStateful.Code

open SpinelSem

/-- `def uniq_mod_count(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_mod_count» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  let _ ← assign "r" (← sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
    binop .mod (← var "x") (← lit 3)
  )))
  arrLit [← var "r", ← var "calls"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_mod_count_eq» (call : Callee) : denote call UniqStateful.«uniq_mod_count».body = «uniq_mod_count» call := by
  simp only [UniqStateful.«uniq_mod_count», «uniq_mod_count», denote_unfold] <;> rfl

/-- `def batch_heads(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «batch_heads» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    binop .div (← binop .sub (← var "i") (← lit 1)) (← var "k")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «batch_heads_eq» (call : Callee) : denote call UniqStateful.«batch_heads».body = «batch_heads» call := by
  simp only [UniqStateful.«batch_heads», «batch_heads», denote_unfold] <;> rfl

/-- `def uniq_abs_logged(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_abs_logged» (call : Callee) : RubyM Value := do
  sendBlock call (← var "xs") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← puts [← interp [← strLit "key ", ← dispatch call (← var "x") "abs" []]]
    dispatch call (← var "x") "abs" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_abs_logged_eq» (call : Callee) : denote call UniqStateful.«uniq_abs_logged».body = «uniq_abs_logged» call := by
  simp only [UniqStateful.«uniq_abs_logged», «uniq_abs_logged», denote_unfold] <;> rfl

/-- `def uniq_seen(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «uniq_seen» (call : Callee) : RubyM Value := do
  let _ ← assign "seen" (← arrLit [])
  let _ ← assign "r" (← sendBlock call (← var "xs") "uniq" [] (blockM ["s"] ["s"] (do
    let _ ← dispatch call (← var "seen") "<<" [← dispatch call (← var "s") "length" []]
    dispatch call (← var "s") "length" []
  )))
  arrLit [← var "r", ← var "seen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «uniq_seen_eq» (call : Callee) : denote call UniqStateful.«uniq_seen».body = «uniq_seen» call := by
  simp only [UniqStateful.«uniq_seen», «uniq_seen», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UniqStateful.Code
