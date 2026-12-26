-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/parcel_quote.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ParcelQuote

open SpinelSem

/-- `class Keywords__sr_box` の `def initialize(pairs)` -/
def Keywords__sr_box.«initialize» : MethodDef where
  name := "initialize"
  params := ["pairs"]
  body := (.ivarSet "@pairs" (.var "pairs"))

/-- `class Keywords__sr_box` の `def pairs()` -/
def Keywords__sr_box.«pairs» : MethodDef where
  name := "pairs"
  params := []
  body := (.ivar "@pairs")

/-- `class Keywords__sr_box` -/
def «Keywords__sr_box» : ClassDef where
  name := "Keywords__sr_box"
  members := [.defn Keywords__sr_box.«initialize», .defn Keywords__sr_box.«pairs»]

/-- `def __sr_keywords(a)` -/
def «__sr_keywords» : MethodDef where
  name := "__sr_keywords"
  params := ["a"]
  body := (.seq (.ite (.andOp (.notOp (.send (.var "a") "empty?" [])) (.isA (.send (.var "a") "[]" [(.binop .sub (.send (.var "a") "size" []) (.int 1))]) "Keywords__sr_box")) .nil (.ret (.hash [.nil]))) (.send (.send (.var "a") "pop" []) "pairs" []))

/-- `def __sr_positional(a)` -/
def «__sr_positional» : MethodDef where
  name := "__sr_positional"
  params := ["a"]
  body := (.seq (.ite (.andOp (.notOp (.send (.var "a") "empty?" [])) (.isA (.send (.var "a") "[]" [(.binop .sub (.send (.var "a") "size" []) (.int 1))]) "Keywords__sr_box")) .nil (.ret .nil)) (.seq (.assign "h" (.send (.send (.var "a") "pop" []) "pairs" [])) (.seq (.ite (.send (.var "h") "empty?" []) .nil (.send (.var "a") "push" [(.var "h")])) .nil)))

/-- `def __sr_arity(n, min, max, more)` -/
def «__sr_arity» : MethodDef where
  name := "__sr_arity"
  params := ["n", "min", "max", "more"]
  body := (.seq (.ite (.andOp (.binop .ge (.var "n") (.var "min")) (.orOp (.binop .eq (.var "max") (.int (-1))) (.binop .le (.var "n") (.var "max")))) (.ret .nil) .nil) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.var "n"), (.str ", expected "), (.ite (.binop .eq (.var "max") (.int (-1))) (.interp [(.var "min"), (.str "+")]) (.ite (.binop .eq (.var "min") (.var "max")) (.send (.var "min") "to_s" []) (.interp [(.var "min"), (.str ".."), (.var "max")]))), (.var "more"), (.str ")")])))

/-- `def __sr_missing(ks, kind)` -/
def «__sr_missing» : MethodDef where
  name := "__sr_missing"
  params := ["ks", "kind"]
  body := (.seq (.ite (.send (.var "ks") "empty?" []) (.ret .nil) .nil) (.raiseC "ArgumentError" (.interp [(.var "kind"), (.str " keyword"), (.ite (.binop .gt (.send (.var "ks") "size" []) (.int 1)) (.str "s") (.str "")), (.str ": "), (.send (.sendBlock (.var "ks") "map" [] ["k"] ["k"] (.send (.var "k") "inspect" [])) "join" [(.str ", ")])])))

/-- `def fee(*__sr_args)` -/
def «fee» : MethodDef where
  name := "fee"
  params := []
  body := (.seq (.call "__sr_positional" [(.var "__sr_args")]) (.seq (.call "__sr_arity" [(.send (.var "__sr_args") "size" []), (.int 1), (.int 2), (.str "")]) (.seq (.assign "kg" (.send (.var "__sr_args") "[]" [(.int 0)])) (.seq (.assign "rate" (.ite (.binop .gt (.send (.var "__sr_args") "size" []) (.int 1)) (.send (.var "__sr_args") "[]" [(.int 1)]) (.ite (.isA (.var "kg") "NilClass") (.raiseC "ArgumentError" (.str "no weight")) (.int 120)))) (.arr [(.var "kg"), (.var "rate")])))))
  rest := some "__sr_args"

/-- `def quote(kg)` -/
def «quote» : MethodDef where
  name := "quote"
  params := ["kg"]
  body := (.rescue (.call "fee" [(.var "kg")]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.arr [(.send (.var "e") "message" [])])])

/-- `tests/programs/parcel_quote.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Keywords__sr_box»,
  .defn «__sr_keywords»,
  .defn «__sr_positional»,
  .defn «__sr_arity»,
  .defn «__sr_missing»,
  .defn «fee»,
  .defn «quote»,
  .expr (.pOut [(.call "quote" [(.int 5)])]),
  .expr (.pOut [(.call "quote" [.nil])]),
  .expr (.pOut [(.call "fee" [(.int 40), (.int 100)])]),
  .expr (.pOut [(.call "fee" [.nil, (.int 100)])])]

end SpinelSem.FromRuby.ParcelQuote

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ParcelQuote.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Keywords__sr_box` の `def initialize(pairs)` を翻訳した Lean のコード。 -/
def Keywords__sr_box.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@pairs" (← var "pairs")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Keywords__sr_box.«initialize_eq» (call : Callee) : denote call ParcelQuote.Keywords__sr_box.«initialize».body = Keywords__sr_box.«initialize» call := by
  simp only [ParcelQuote.Keywords__sr_box.«initialize», Keywords__sr_box.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Keywords__sr_box` の `def pairs()` を翻訳した Lean のコード。 -/
def Keywords__sr_box.«pairs» (call : Callee) : RubyM Value := do
  ivar "@pairs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Keywords__sr_box.«pairs_eq» (call : Callee) : denote call ParcelQuote.Keywords__sr_box.«pairs».body = Keywords__sr_box.«pairs» call := by
  simp only [ParcelQuote.Keywords__sr_box.«pairs», Keywords__sr_box.«pairs», denote_unfold] <;> rfl

/-- `def __sr_keywords(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «__sr_keywords» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do notM (← dispatch call (← var "a") "empty?" [])) (do isAM "Keywords__sr_box" (← dispatch call (← var "a") "[]" [← binop .sub (← dispatch call (← var "a") "size" []) (← lit 1)]))).truthy then (do
      pure .nil
    ) else (do
      returnM (← hashLit [.nil])
    )
  dispatch call (← dispatch call (← var "a") "pop" []) "pairs" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_keywords_eq» (call : Callee) : denote call ParcelQuote.«__sr_keywords».body = «__sr_keywords» call := by
  simp only [ParcelQuote.«__sr_keywords», «__sr_keywords», denote_unfold] <;> rfl

/-- `def __sr_positional(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «__sr_positional» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do notM (← dispatch call (← var "a") "empty?" [])) (do isAM "Keywords__sr_box" (← dispatch call (← var "a") "[]" [← binop .sub (← dispatch call (← var "a") "size" []) (← lit 1)]))).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  let _ ← assign "h" (← dispatch call (← dispatch call (← var "a") "pop" []) "pairs" [])
  let _ ← if (← dispatch call (← var "h") "empty?" []).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← var "a") "push" [← var "h"]
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_positional_eq» (call : Callee) : denote call ParcelQuote.«__sr_positional».body = «__sr_positional» call := by
  simp only [ParcelQuote.«__sr_positional», «__sr_positional», denote_unfold] <;> rfl

/-- `def __sr_arity(n, min, max, more)` を翻訳した Lean のコード（引数はローカル変数 `n`, `min`, `max`, `more`）。 -/
def «__sr_arity» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binop .ge (← var "n") (← var "min")) (do orM (do binop .eq (← var "max") (← lit (-1))) (do binop .le (← var "n") (← var "max")))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← var "n", ← strLit ", expected ", ← (if (← binop .eq (← var "max") (← lit (-1))).truthy then (do interp [← var "min", ← strLit "+"]) else (do (if (← binop .eq (← var "min") (← var "max")).truthy then (do dispatch call (← var "min") "to_s" []) else (do interp [← var "min", ← strLit "..", ← var "max"])))), ← var "more", ← strLit ")"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_arity_eq» (call : Callee) : denote call ParcelQuote.«__sr_arity».body = «__sr_arity» call := by
  simp only [ParcelQuote.«__sr_arity», «__sr_arity», denote_unfold] <;> rfl

/-- `def __sr_missing(ks, kind)` を翻訳した Lean のコード（引数はローカル変数 `ks`, `kind`）。 -/
def «__sr_missing» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "ks") "empty?" []).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  raiseCM "ArgumentError" (← interp [← var "kind", ← strLit " keyword", ← (if (← binop .gt (← dispatch call (← var "ks") "size" []) (← lit 1)).truthy then (do strLit "s") else (do strLit "")), ← strLit ": ", ← dispatch call (← sendBlock call (← var "ks") "map" [] (blockM ["k"] ["k"] (do
    dispatch call (← var "k") "inspect" []
  ))) "join" [← strLit ", "]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_missing_eq» (call : Callee) : denote call ParcelQuote.«__sr_missing».body = «__sr_missing» call := by
  simp only [ParcelQuote.«__sr_missing», «__sr_missing», denote_unfold] <;> rfl

/-- `def fee(*__sr_args)` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «fee» (call : Callee) : RubyM Value := do
  let _ ← call "__sr_positional" [← var "__sr_args"]
  let _ ← call "__sr_arity" [← dispatch call (← var "__sr_args") "size" [], ← lit 1, ← lit 2, ← strLit ""]
  let _ ← assign "kg" (← dispatch call (← var "__sr_args") "[]" [← lit 0])
  let _ ← assign "rate" (← (if (← binop .gt (← dispatch call (← var "__sr_args") "size" []) (← lit 1)).truthy then (do dispatch call (← var "__sr_args") "[]" [← lit 1]) else (do (if (← isAM "NilClass" (← var "kg")).truthy then (do raiseCM "ArgumentError" (← strLit "no weight")) else (do lit 120)))))
  arrLit [← var "kg", ← var "rate"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fee_eq» (call : Callee) : denote call ParcelQuote.«fee».body = «fee» call := by
  simp only [ParcelQuote.«fee», «fee», denote_unfold] <;> rfl

/-- `def quote(kg)` を翻訳した Lean のコード（引数はローカル変数 `kg`）。 -/
def «quote» (call : Callee) : RubyM Value := do
  rescueM (do
    call "fee" [← var "kg"]
  ) [{ classes := ["ArgumentError"], var := some (.var "e") }] [
    (do
      arrLit [← dispatch call (← var "e") "message" []]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quote_eq» (call : Callee) : denote call ParcelQuote.«quote».body = «quote» call := by
  simp only [ParcelQuote.«quote», «quote», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ParcelQuote.Code
