-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/parcel_fee.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ParcelFee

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

/-- `class ByWeight` の `def parts(*__sr_args)` -/
def ByWeight.«parts» : MethodDef where
  name := "parts"
  params := []
  body := (.seq (.assign "__sr_keys" (.call "__sr_keywords" [(.var "__sr_args")])) (.seq (.call "__sr_arity" [(.send (.var "__sr_args") "size" []), (.int 1), (.int 1), (.str "; required keyword: base")]) (.seq (.call "__sr_missing" [(.binop .sub (.arr [(.sym "base")]) (.send (.var "__sr_keys") "keys" [])), (.str "missing")]) (.seq (.call "__sr_missing" [(.binop .sub (.send (.var "__sr_keys") "keys" []) (.arr [(.sym "base"), (.sym "rate")])), (.str "unknown")]) (.seq (.assign "grams" (.send (.var "__sr_args") "[]" [(.int 0)])) (.seq (.assign "base" (.send (.var "__sr_keys") "[]" [(.sym "base")])) (.seq (.assign "rate" (.ite (.send (.var "__sr_keys") "key?" [(.sym "rate")]) (.send (.var "__sr_keys") "[]" [(.sym "rate")]) (.int 3))) (.arr [(.var "base"), (.var "grams"), (.var "rate")]))))))))
  rest := some "__sr_args"

/-- `class ByWeight` -/
def «ByWeight» : ClassDef where
  name := "ByWeight"
  members := [.defn ByWeight.«parts»]

/-- `class Flat` の `def parts(*__sr_args)` -/
def Flat.«parts» : MethodDef where
  name := "parts"
  params := []
  body := (.seq (.assign "__sr_keys" (.call "__sr_keywords" [(.var "__sr_args")])) (.seq (.call "__sr_arity" [(.send (.var "__sr_args") "size" []), (.int 1), (.int 1), (.str "; required keyword: base")]) (.seq (.call "__sr_missing" [(.binop .sub (.arr [(.sym "base")]) (.send (.var "__sr_keys") "keys" [])), (.str "missing")]) (.seq (.call "__sr_missing" [(.binop .sub (.send (.var "__sr_keys") "keys" []) (.arr [(.sym "base")])), (.str "unknown")]) (.seq (.assign "grams" (.send (.var "__sr_args") "[]" [(.int 0)])) (.seq (.assign "base" (.send (.var "__sr_keys") "[]" [(.sym "base")])) (.arr [(.var "base")])))))))
  rest := some "__sr_args"

/-- `class Flat` -/
def «Flat» : ClassDef where
  name := "Flat"
  members := [.defn Flat.«parts»]

/-- `def quote(way, grams, base)` -/
def «quote» : MethodDef where
  name := "quote"
  params := ["way", "grams", "base"]
  body := (.send (.var "way") "parts" [(.var "grams"), (.new "Keywords__sr_box" [(.hash [.nil, (.sym "base"), (.var "base")])])])

/-- `def express(way, grams, base, rate)` -/
def «express» : MethodDef where
  name := "express"
  params := ["way", "grams", "base", "rate"]
  body := (.send (.var "way") "parts" [(.var "grams"), (.new "Keywords__sr_box" [(.hash [.nil, (.sym "rate"), (.var "rate"), (.sym "base"), (.var "base")])])])

/-- `def try()` -/
def «try» : MethodDef where
  name := "try"
  params := []
  body := (.rescue (.pOut [(.yield [])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])

/-- `tests/programs/parcel_fee.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Keywords__sr_box»,
  .defn «__sr_keywords»,
  .defn «__sr_positional»,
  .defn «__sr_arity»,
  .defn «__sr_missing»,
  .classDef «ByWeight»,
  .classDef «Flat»,
  .defn «quote»,
  .defn «express»,
  .defn «try»,
  .expr (.sendBlock (.arr [(.new "ByWeight" []), (.new "Flat" [])]) "each" [] ["way"] ["way"] (.seq (.callBlock "try" [] [] [] (.call "quote" [(.var "way"), (.int 20), (.int 500)])) (.callBlock "try" [] [] [] (.call "express" [(.var "way"), (.int 20), (.int 500), (.int 9)]))))]

end SpinelSem.FromRuby.ParcelFee

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ParcelFee.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Keywords__sr_box` の `def initialize(pairs)` を翻訳した Lean のコード。 -/
def Keywords__sr_box.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@pairs" (← var "pairs")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Keywords__sr_box.«initialize_eq» (call : Callee) : denote call ParcelFee.Keywords__sr_box.«initialize».body = Keywords__sr_box.«initialize» call := by
  simp only [ParcelFee.Keywords__sr_box.«initialize», Keywords__sr_box.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Keywords__sr_box` の `def pairs()` を翻訳した Lean のコード。 -/
def Keywords__sr_box.«pairs» (call : Callee) : RubyM Value := do
  ivar "@pairs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Keywords__sr_box.«pairs_eq» (call : Callee) : denote call ParcelFee.Keywords__sr_box.«pairs».body = Keywords__sr_box.«pairs» call := by
  simp only [ParcelFee.Keywords__sr_box.«pairs», Keywords__sr_box.«pairs», denote_unfold] <;> rfl

/-- `def __sr_keywords(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «__sr_keywords» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do notM (← dispatch call (← var "a") "empty?" [])) (do isAM "Keywords__sr_box" (← dispatch call (← var "a") "[]" [← binop .sub (← dispatch call (← var "a") "size" []) (← lit 1)]))).truthy then (do
      pure .nil
    ) else (do
      returnM (← hashLit [.nil])
    )
  dispatch call (← dispatch call (← var "a") "pop" []) "pairs" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_keywords_eq» (call : Callee) : denote call ParcelFee.«__sr_keywords».body = «__sr_keywords» call := by
  simp only [ParcelFee.«__sr_keywords», «__sr_keywords», denote_unfold] <;> rfl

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
theorem «__sr_positional_eq» (call : Callee) : denote call ParcelFee.«__sr_positional».body = «__sr_positional» call := by
  simp only [ParcelFee.«__sr_positional», «__sr_positional», denote_unfold] <;> rfl

/-- `def __sr_arity(n, min, max, more)` を翻訳した Lean のコード（引数はローカル変数 `n`, `min`, `max`, `more`）。 -/
def «__sr_arity» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binop .ge (← var "n") (← var "min")) (do orM (do binop .eq (← var "max") (← lit (-1))) (do binop .le (← var "n") (← var "max")))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← var "n", ← strLit ", expected ", ← (if (← binop .eq (← var "max") (← lit (-1))).truthy then (do interp [← var "min", ← strLit "+"]) else (do (if (← binop .eq (← var "min") (← var "max")).truthy then (do dispatch call (← var "min") "to_s" []) else (do interp [← var "min", ← strLit "..", ← var "max"])))), ← var "more", ← strLit ")"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_arity_eq» (call : Callee) : denote call ParcelFee.«__sr_arity».body = «__sr_arity» call := by
  simp only [ParcelFee.«__sr_arity», «__sr_arity», denote_unfold] <;> rfl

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
theorem «__sr_missing_eq» (call : Callee) : denote call ParcelFee.«__sr_missing».body = «__sr_missing» call := by
  simp only [ParcelFee.«__sr_missing», «__sr_missing», denote_unfold] <;> rfl

/-- `class ByWeight` の `def parts(*__sr_args)` を翻訳した Lean のコード。 -/
def ByWeight.«parts» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_keys" (← call "__sr_keywords" [← var "__sr_args"])
  let _ ← call "__sr_arity" [← dispatch call (← var "__sr_args") "size" [], ← lit 1, ← lit 1, ← strLit "; required keyword: base"]
  let _ ← call "__sr_missing" [← binop .sub (← arrLit [← symLit "base"]) (← dispatch call (← var "__sr_keys") "keys" []), ← strLit "missing"]
  let _ ← call "__sr_missing" [← binop .sub (← dispatch call (← var "__sr_keys") "keys" []) (← arrLit [← symLit "base", ← symLit "rate"]), ← strLit "unknown"]
  let _ ← assign "grams" (← dispatch call (← var "__sr_args") "[]" [← lit 0])
  let _ ← assign "base" (← dispatch call (← var "__sr_keys") "[]" [← symLit "base"])
  let _ ← assign "rate" (← (if (← dispatch call (← var "__sr_keys") "key?" [← symLit "rate"]).truthy then (do dispatch call (← var "__sr_keys") "[]" [← symLit "rate"]) else (do lit 3)))
  arrLit [← var "base", ← var "grams", ← var "rate"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem ByWeight.«parts_eq» (call : Callee) : denote call ParcelFee.ByWeight.«parts».body = ByWeight.«parts» call := by
  simp only [ParcelFee.ByWeight.«parts», ByWeight.«parts», denote_unfold] <;> rfl

/-- `class Flat` の `def parts(*__sr_args)` を翻訳した Lean のコード。 -/
def Flat.«parts» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_keys" (← call "__sr_keywords" [← var "__sr_args"])
  let _ ← call "__sr_arity" [← dispatch call (← var "__sr_args") "size" [], ← lit 1, ← lit 1, ← strLit "; required keyword: base"]
  let _ ← call "__sr_missing" [← binop .sub (← arrLit [← symLit "base"]) (← dispatch call (← var "__sr_keys") "keys" []), ← strLit "missing"]
  let _ ← call "__sr_missing" [← binop .sub (← dispatch call (← var "__sr_keys") "keys" []) (← arrLit [← symLit "base"]), ← strLit "unknown"]
  let _ ← assign "grams" (← dispatch call (← var "__sr_args") "[]" [← lit 0])
  let _ ← assign "base" (← dispatch call (← var "__sr_keys") "[]" [← symLit "base"])
  arrLit [← var "base"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Flat.«parts_eq» (call : Callee) : denote call ParcelFee.Flat.«parts».body = Flat.«parts» call := by
  simp only [ParcelFee.Flat.«parts», Flat.«parts», denote_unfold] <;> rfl

/-- `def quote(way, grams, base)` を翻訳した Lean のコード（引数はローカル変数 `way`, `grams`, `base`）。 -/
def «quote» (call : Callee) : RubyM Value := do
  dispatch call (← var "way") "parts" [← var "grams", ← newObj call "Keywords__sr_box" [← hashLit [.nil, ← symLit "base", ← var "base"]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quote_eq» (call : Callee) : denote call ParcelFee.«quote».body = «quote» call := by
  simp only [ParcelFee.«quote», «quote», denote_unfold] <;> rfl

/-- `def express(way, grams, base, rate)` を翻訳した Lean のコード（引数はローカル変数 `way`, `grams`, `base`, `rate`）。 -/
def «express» (call : Callee) : RubyM Value := do
  dispatch call (← var "way") "parts" [← var "grams", ← newObj call "Keywords__sr_box" [← hashLit [.nil, ← symLit "rate", ← var "rate", ← symLit "base", ← var "base"]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «express_eq» (call : Callee) : denote call ParcelFee.«express».body = «express» call := by
  simp only [ParcelFee.«express», «express», denote_unfold] <;> rfl

/-- `def try()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «try» (call : Callee) : RubyM Value := do
  rescueM (do
    pM call [← yieldM []]
  ) [{ classes := ["ArgumentError"], var := some (.var "e") }] [
    (do
      puts [← dispatch call (← var "e") "message" []]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «try_eq» (call : Callee) : denote call ParcelFee.«try».body = «try» call := by
  simp only [ParcelFee.«try», «try», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ParcelFee.Code
