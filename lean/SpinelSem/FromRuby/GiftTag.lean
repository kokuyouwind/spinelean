-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/gift_tag.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GiftTag

open SpinelSem

/-- `def mark(price, &tag)` -/
def «mark» : MethodDef where
  name := "mark"
  params := ["price"]
  body := (.seq (.assign "__sr_1" (.var "tag")) (.seq (.orOp (.var "tag") (.assign "tag" (.procLit false ["v"] [] (.arr [(.var "v"), (.str "none")])))) (.arr [(.send (.var "tag") "call" [(.var "price")]), (.notOp (.isA (.var "__sr_1") "NilClass"))])))
  blockParam := some "tag"

/-- `def gift(price)` -/
def «gift» : MethodDef where
  name := "gift"
  params := ["price"]
  body := (.callProc "mark" [(.var "price")] (.procLit false ["v"] [] (.arr [(.var "v"), (.str "gift")])))

/-- `def plain(price)` -/
def «plain» : MethodDef where
  name := "plain"
  params := ["price"]
  body := (.call "mark" [(.var "price")])

/-- `tests/programs/gift_tag.rb` のプログラム全体。 -/
def program : Program := [
  .defn «mark»,
  .defn «gift»,
  .defn «plain»,
  .expr (.pOut [(.call "gift" [(.int 300)])]),
  .expr (.pOut [(.call "plain" [(.int 120)])])]

end SpinelSem.FromRuby.GiftTag

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GiftTag.Code

open SpinelSem

/-- `def mark(price, &tag)` を翻訳した Lean のコード（引数はローカル変数 `price`, `tag`）。 -/
def «mark» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "tag")
  let _ ← orM (do var "tag") (do assign "tag" (← procM false ["v"] [] (.arr [(.var "v"), (.str "none")])))
  arrLit [← dispatch call (← var "tag") "call" [← var "price"], ← notM (← isAM "NilClass" (← var "__sr_1"))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «mark_eq» (call : Callee) : denote call GiftTag.«mark».body = «mark» call := by
  simp only [GiftTag.«mark», «mark», denote_unfold] <;> rfl

/-- `def gift(price)` を翻訳した Lean のコード（引数はローカル変数 `price`）。 -/
def «gift» (call : Callee) : RubyM Value := do
  callProcM call "mark" [← var "price"] (← procM false ["v"] [] (.arr [(.var "v"), (.str "gift")])) true

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gift_eq» (call : Callee) : denote call GiftTag.«gift».body = «gift» call := by
  simp only [GiftTag.«gift», «gift», denote_unfold] <;> rfl

/-- `def plain(price)` を翻訳した Lean のコード（引数はローカル変数 `price`）。 -/
def «plain» (call : Callee) : RubyM Value := do
  call "mark" [← var "price"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «plain_eq» (call : Callee) : denote call GiftTag.«plain».body = «plain» call := by
  simp only [GiftTag.«plain», «plain», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GiftTag.Code
