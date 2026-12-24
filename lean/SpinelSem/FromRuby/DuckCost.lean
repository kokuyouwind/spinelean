-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/duck_cost.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DuckCost

open SpinelSem

/-- `def __sr_responds_name(m)` -/
def «__sr_responds_name» : MethodDef where
  name := "__sr_responds_name"
  params := ["m"]
  body := (.seq (.ite (.orOp (.isA (.var "m") "Symbol") (.isA (.var "m") "String")) (.ret (.send (.var "m") "to_s" [])) .nil) (.send .nil "%oom:asking an object about a name that is not a Symbol or a String" []))

/-- `def __sr_responds(o, m)` -/
def «__sr_responds» : MethodDef where
  name := "__sr_responds"
  params := ["o", "m"]
  body := (.call "__sr_responds_of_object" [(.var "o"), (.var "m"), (.bool false)])

/-- `def __sr_responds_all(o, m, all)` -/
def «__sr_responds_all» : MethodDef where
  name := "__sr_responds_all"
  params := ["o", "m", "all"]
  body := (.call "__sr_responds_of_object" [(.var "o"), (.var "m"), (.var "all")])

/-- `def __sr_responds_of_object(o, m, all)` -/
def «__sr_responds_of_object» : MethodDef where
  name := "__sr_responds_of_object"
  params := ["o", "m", "all"]
  body := (.seq (.ite (.call "__sr_responds_by_table" [(.var "o"), (.call "__sr_responds_name" [(.var "m")]), (.var "all")]) (.ret (.bool true)) .nil) (.bool false))

/-- `def __sr_responds_by_table(o, n, all)` -/
def «__sr_responds_by_table» : MethodDef where
  name := "__sr_responds_by_table"
  params := ["o", "n", "all"]
  body := (.seq (.ite (.isA (.var "o") "Card") (.ret (.orOp (.binop .eq (.send (.var "n") "reverse" []) (.str "tsoc")) (.ite (.andOp (.var "all") (.binop .eq (.send (.var "n") "reverse" []) (.str "nigram"))) (.bool true) (.bool false)))) .nil) (.seq (.ite (.isA (.var "o") "Gift") (.ret (.bool false)) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "o") "NilClass") (.isA (.var "o") "TrueClass")) (.isA (.var "o") "FalseClass")) (.isA (.var "o") "Integer")) (.isA (.var "o") "Float")) (.isA (.var "o") "String")) (.isA (.var "o") "Symbol")) (.isA (.var "o") "Array")) (.isA (.var "o") "Hash")) (.isA (.var "o") "Range")) (.ret (.bool false)) .nil) (.send (.var "o") "respond_to?" [(.var "n")]))))

/-- `class Card` の `def initialize(price)` -/
def Card.«initialize» : MethodDef where
  name := "initialize"
  params := ["price"]
  body := (.ivarSet "@price" (.var "price"))

/-- `class Card` の `def cost()` -/
def Card.«cost» : MethodDef where
  name := "cost"
  params := []
  body := (.ivar "@price")

/-- `class Card` の `def margin()` -/
def Card.«margin» : MethodDef where
  name := "margin"
  params := []
  body := (.int 5)

/-- `class Card` -/
def «Card» : ClassDef where
  name := "Card"
  members := [.defn Card.«initialize», .defn Card.«cost», .defn Card.«margin»]

/-- `class Gift` の `def note()` -/
def Gift.«note» : MethodDef where
  name := "note"
  params := []
  body := (.sym "free")

/-- `class Gift` -/
def «Gift» : ClassDef where
  name := "Gift"
  members := [.defn Gift.«note»]

/-- `def cost_of(item)` -/
def «cost_of» : MethodDef where
  name := "cost_of"
  params := ["item"]
  body := (.ite (.call "__sr_responds" [(.var "item"), (.sym "cost")]) (.send (.var "item") "cost" []) (.int 0))

/-- `def card_cost(price)` -/
def «card_cost» : MethodDef where
  name := "card_cost"
  params := ["price"]
  body := (.call "cost_of" [(.new "Card" [(.var "price")])])

/-- `def gift_cost()` -/
def «gift_cost» : MethodDef where
  name := "gift_cost"
  params := []
  body := (.call "cost_of" [(.new "Gift" [])])

/-- `def margin_seen(price, all)` -/
def «margin_seen» : MethodDef where
  name := "margin_seen"
  params := ["price", "all"]
  body := (.call "__sr_responds_all" [(.new "Card" [(.var "price")]), (.sym "margin"), (.var "all")])

/-- `tests/programs/duck_cost.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_responds_name»,
  .defn «__sr_responds»,
  .defn «__sr_responds_all»,
  .defn «__sr_responds_of_object»,
  .defn «__sr_responds_by_table»,
  .classDef «Card»,
  .classDef «Gift»,
  .defn «cost_of»,
  .defn «card_cost»,
  .defn «gift_cost»,
  .defn «margin_seen»,
  .expr (.pOut [(.call "card_cost" [(.int 120)]), (.call "gift_cost" []), (.call "cost_of" [(.int 7)]), (.call "cost_of" [.nil])]),
  .expr (.pOut [(.call "margin_seen" [(.int 120), (.bool false)]), (.call "margin_seen" [(.int 120), (.bool true)])])]

end SpinelSem.FromRuby.DuckCost

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DuckCost.Code

open SpinelSem

/-- `def __sr_responds_name(m)` を翻訳した Lean のコード（引数はローカル変数 `m`）。 -/
def «__sr_responds_name» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Symbol" (← var "m")) (do isAM "String" (← var "m"))).truthy then (do
      returnM (← dispatch call (← var "m") "to_s" [])
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:asking an object about a name that is not a Symbol or a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_name_eq» (call : Callee) : denote call DuckCost.«__sr_responds_name».body = «__sr_responds_name» call := by
  simp only [DuckCost.«__sr_responds_name», «__sr_responds_name», denote_unfold] <;> rfl

/-- `def __sr_responds(o, m)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`）。 -/
def «__sr_responds» (call : Callee) : RubyM Value := do
  call "__sr_responds_of_object" [← var "o", ← var "m", (.bool false)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_eq» (call : Callee) : denote call DuckCost.«__sr_responds».body = «__sr_responds» call := by
  simp only [DuckCost.«__sr_responds», «__sr_responds», denote_unfold] <;> rfl

/-- `def __sr_responds_all(o, m, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`, `all`）。 -/
def «__sr_responds_all» (call : Callee) : RubyM Value := do
  call "__sr_responds_of_object" [← var "o", ← var "m", ← var "all"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_all_eq» (call : Callee) : denote call DuckCost.«__sr_responds_all».body = «__sr_responds_all» call := by
  simp only [DuckCost.«__sr_responds_all», «__sr_responds_all», denote_unfold] <;> rfl

/-- `def __sr_responds_of_object(o, m, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`, `all`）。 -/
def «__sr_responds_of_object» (call : Callee) : RubyM Value := do
  let _ ← if (← call "__sr_responds_by_table" [← var "o", ← call "__sr_responds_name" [← var "m"], ← var "all"]).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_of_object_eq» (call : Callee) : denote call DuckCost.«__sr_responds_of_object».body = «__sr_responds_of_object» call := by
  simp only [DuckCost.«__sr_responds_of_object», «__sr_responds_of_object», denote_unfold] <;> rfl

/-- `def __sr_responds_by_table(o, n, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `n`, `all`）。 -/
def «__sr_responds_by_table» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Card" (← var "o")).truthy then (do
      returnM (← orM (do binop .eq (← dispatch call (← var "n") "reverse" []) (← strLit "tsoc")) (do (if (← andM (do var "all") (do binop .eq (← dispatch call (← var "n") "reverse" []) (← strLit "nigram"))).truthy then (do pure (.bool true)) else (do pure (.bool false)))))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Gift" (← var "o")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "o")) (do isAM "TrueClass" (← var "o"))) (do isAM "FalseClass" (← var "o"))) (do isAM "Integer" (← var "o"))) (do isAM "Float" (← var "o"))) (do isAM "String" (← var "o"))) (do isAM "Symbol" (← var "o"))) (do isAM "Array" (← var "o"))) (do isAM "Hash" (← var "o"))) (do isAM "Range" (← var "o"))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  dispatch call (← var "o") "respond_to?" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_by_table_eq» (call : Callee) : denote call DuckCost.«__sr_responds_by_table».body = «__sr_responds_by_table» call := by
  simp only [DuckCost.«__sr_responds_by_table», «__sr_responds_by_table», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Card` の `def initialize(price)` を翻訳した Lean のコード。 -/
def Card.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Card.«initialize_eq» (call : Callee) : denote call DuckCost.Card.«initialize».body = Card.«initialize» call := by
  simp only [DuckCost.Card.«initialize», Card.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Card` の `def cost()` を翻訳した Lean のコード。 -/
def Card.«cost» (call : Callee) : RubyM Value := do
  ivar "@price"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Card.«cost_eq» (call : Callee) : denote call DuckCost.Card.«cost».body = Card.«cost» call := by
  simp only [DuckCost.Card.«cost», Card.«cost», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Card` の `def margin()` を翻訳した Lean のコード。 -/
def Card.«margin» (call : Callee) : RubyM Value := do
  lit 5

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Card.«margin_eq» (call : Callee) : denote call DuckCost.Card.«margin».body = Card.«margin» call := by
  simp only [DuckCost.Card.«margin», Card.«margin», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Gift` の `def note()` を翻訳した Lean のコード。 -/
def Gift.«note» (call : Callee) : RubyM Value := do
  symLit "free"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Gift.«note_eq» (call : Callee) : denote call DuckCost.Gift.«note».body = Gift.«note» call := by
  simp only [DuckCost.Gift.«note», Gift.«note», denote_unfold] <;> rfl

/-- `def cost_of(item)` を翻訳した Lean のコード（引数はローカル変数 `item`）。 -/
def «cost_of» (call : Callee) : RubyM Value := do
  if (← call "__sr_responds" [← var "item", ← symLit "cost"]).truthy then
    dispatch call (← var "item") "cost" []
  else
    lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cost_of_eq» (call : Callee) : denote call DuckCost.«cost_of».body = «cost_of» call := by
  simp only [DuckCost.«cost_of», «cost_of», denote_unfold] <;> rfl

/-- `def card_cost(price)` を翻訳した Lean のコード（引数はローカル変数 `price`）。 -/
def «card_cost» (call : Callee) : RubyM Value := do
  call "cost_of" [← newObj call "Card" [← var "price"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «card_cost_eq» (call : Callee) : denote call DuckCost.«card_cost».body = «card_cost» call := by
  simp only [DuckCost.«card_cost», «card_cost», denote_unfold] <;> rfl

/-- `def gift_cost()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «gift_cost» (call : Callee) : RubyM Value := do
  call "cost_of" [← newObj call "Gift" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «gift_cost_eq» (call : Callee) : denote call DuckCost.«gift_cost».body = «gift_cost» call := by
  simp only [DuckCost.«gift_cost», «gift_cost», denote_unfold] <;> rfl

/-- `def margin_seen(price, all)` を翻訳した Lean のコード（引数はローカル変数 `price`, `all`）。 -/
def «margin_seen» (call : Callee) : RubyM Value := do
  call "__sr_responds_all" [← newObj call "Card" [← var "price"], ← symLit "margin", ← var "all"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «margin_seen_eq» (call : Callee) : denote call DuckCost.«margin_seen».body = «margin_seen» call := by
  simp only [DuckCost.«margin_seen», «margin_seen», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DuckCost.Code
