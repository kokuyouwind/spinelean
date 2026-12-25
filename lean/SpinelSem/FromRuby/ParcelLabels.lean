-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/parcel_labels.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ParcelLabels

open SpinelSem

/-- `def __sr_ary_try(x)` -/
def «__sr_ary_try» : MethodDef where
  name := "__sr_ary_try"
  params := ["x"]
  body := (.seq (.ite (.orOp (.isA (.var "x") "Array") (.notOp (.send (.var "x") "respond_to?" [(.sym "__sr_to_ary")]))) (.ret (.var "x")) .nil) (.seq (.assign "a" (.send (.var "x") "__sr_to_ary" [])) (.seq (.ite (.isA (.var "a") "NilClass") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "a") "Array") .nil (.raiseC "TypeError" (.interp [(.str "can't convert "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " to Array ("), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str "#to_ary gives "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "a")])]), (.str ")")]))) (.var "a")))))

/-- `def __sr_ary_need(x)` -/
def «__sr_ary_need» : MethodDef where
  name := "__sr_ary_need"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Array") (.ret (.var "x")) .nil) (.seq (.ite (.send (.var "x") "respond_to?" [(.sym "__sr_to_ary")]) .nil (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_text" [(.ite (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.send (.var "x") "inspect" []) (.send .nil "%conv" [(.str "%class"), (.var "x")]))]), (.str " into Array")]))) (.seq (.assign "a" (.send (.var "x") "__sr_to_ary" [])) (.seq (.ite (.isA (.var "a") "Array") .nil (.raiseC "TypeError" (.interp [(.str "can't convert "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " to Array ("), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str "#to_ary gives "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "a")])]), (.str ")")]))) (.var "a")))))

/-- `def __sr_ary_deep(x)` -/
def «__sr_ary_deep» : MethodDef where
  name := "__sr_ary_deep"
  params := ["x"]
  body := (.seq (.assign "a" (.call "__sr_ary_try" [(.var "x")])) (.ite (.isA (.var "a") "Array") (.sendBlock (.var "a") "map" [] ["e"] ["e"] (.call "__sr_ary_deep" [(.var "e")])) (.var "a")))

/-- `def __sr_ary_level(r, n)` -/
def «__sr_ary_level» : MethodDef where
  name := "__sr_ary_level"
  params := ["r", "n"]
  body := (.ite (.binop .eq (.var "n") (.int 0)) (.var "r") (.sendBlock (.var "r") "map" [] ["e"] ["e", "a"] (.seq (.assign "a" (.call "__sr_ary_try" [(.var "e")])) (.ite (.isA (.var "a") "Array") (.call "__sr_ary_level" [(.var "a"), (.binop .sub (.var "n") (.int 1))]) (.var "a")))))

/-- `def __sr_ary_one(x)` -/
def «__sr_ary_one» : MethodDef where
  name := "__sr_ary_one"
  params := ["x"]
  body := (.seq (.assign "a" (.call "__sr_ary_try" [(.var "x")])) (.ite (.isA (.var "a") "Array") (.var "a") (.arr [(.var "a")])))

/-- `class Label` の `def initialize(kind, text)` -/
def Label.«initialize» : MethodDef where
  name := "initialize"
  params := ["kind", "text"]
  body := (.seq (.ivarSet "@kind" (.var "kind")) (.ivarSet "@text" (.var "text")))

/-- `class Label` の `def __sr_own_class()` -/
def Label.«__sr_own_class» : MethodDef where
  name := "__sr_own_class"
  params := []
  body := (.ivar "@kind")

/-- `class Label` の `def __sr_own_send(to)` -/
def Label.«__sr_own_send» : MethodDef where
  name := "__sr_own_send"
  params := ["to"]
  body := (.hash [.nil, (.sym "to"), (.var "to"), (.sym "text"), (.ivar "@text")])

/-- `class Label` の `def __sr_op_to_s(open = "<")` -/
def Label.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := ["open"]
  body := (.interp [(.call "__sr_text" [(.var "open")]), (.call "__sr_text" [(.ivar "@text")])])
  defaults := [(.str "<")]

/-- `class Label` -/
def «Label» : ClassDef where
  name := "Label"
  members := [.defn Label.«initialize», .defn Label.«__sr_own_class», .defn Label.«__sr_own_send», .defn Label.«__sr_op_to_s»]

/-- `def __sr_text(r)` -/
def «__sr_text» : MethodDef where
  name := "__sr_text"
  params := ["r"]
  body := (.seq (.ite (.isA (.var "r") "Label") .nil (.ret (.var "r"))) (.seq (.assign "s" (.send (.var "r") "__sr_op_to_s" [])) (.ite (.isA (.var "s") "String") (.var "s") (.send .nil "%oom:a to_s that does not return a String" []))))

/-- `def __sr_to_s1(r, a)` -/
def «__sr_to_s1» : MethodDef where
  name := "__sr_to_s1"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Label") (.send (.var "r") "__sr_op_to_s" [(.var "a")]) (.send (.var "r") "to_s" [(.var "a")]))

/-- `def __sr_show(r)` -/
def «__sr_show» : MethodDef where
  name := "__sr_show"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.sendBlock (.var "r") "map" [] ["v"] ["v"] (.call "__sr_show" [(.var "v")])) (.call "__sr_text" [(.var "r")]))

/-- `class Crate` の `def initialize(name, count)` -/
def Crate.«initialize» : MethodDef where
  name := "initialize"
  params := ["name", "count"]
  body := (.seq (.ivarSet "@name" (.var "name")) (.ivarSet "@count" (.var "count")))

/-- `class Crate` の `def __sr_to_ary()` -/
def Crate.«__sr_to_ary» : MethodDef where
  name := "__sr_to_ary"
  params := []
  body := (.arr [(.ivar "@name"), (.ivar "@count")])

/-- `class Crate` -/
def «Crate» : ClassDef where
  name := "Crate"
  members := [.defn Crate.«initialize», .defn Crate.«__sr_to_ary»]

/-- `def kind_of(kind, text)` -/
def «kind_of» : MethodDef where
  name := "kind_of"
  params := ["kind", "text"]
  body := (.send (.new "Label" [(.var "kind"), (.var "text")]) "__sr_own_class" [])

/-- `def recipient(text, to)` -/
def «recipient» : MethodDef where
  name := "recipient"
  params := ["text", "to"]
  body := (.send (.send (.new "Label" [(.sym "post"), (.var "text")]) "__sr_own_send" [(.var "to")]) "[]" [(.sym "to")])

/-- `def carried(text, to)` -/
def «carried» : MethodDef where
  name := "carried"
  params := ["text", "to"]
  body := (.send (.send (.new "Label" [(.sym "post"), (.var "text")]) "__sr_own_send" [(.var "to")]) "[]" [(.sym "text")])

/-- `def counts(a, b)` -/
def «counts» : MethodDef where
  name := "counts"
  params := ["a", "b"]
  body := (.sendBlock (.arr [(.new "Crate" [(.str "pens"), (.var "a")]), (.new "Crate" [(.str "cups"), (.var "b")])]) "map" [] ["__sr_1"] ["__sr_1", "__sr_2", "__sr_3"] (.seq (.assign "__sr_2" .nil) (.seq (.assign "__sr_3" .nil) (.seq (.masgn [(.var "__sr_2"), (.var "__sr_3")] [(.call "__sr_ary_try" [(.var "__sr_1")])]) (.var "__sr_3")))))

/-- `def first_count(a, b)` -/
def «first_count» : MethodDef where
  name := "first_count"
  params := ["a", "b"]
  body := (.send (.call "counts" [(.var "a"), (.var "b")]) "first" [])

/-- `def last_count(a, b)` -/
def «last_count» : MethodDef where
  name := "last_count"
  params := ["a", "b"]
  body := (.send (.call "counts" [(.var "a"), (.var "b")]) "last" [])

/-- `tests/programs/parcel_labels.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_ary_try»,
  .defn «__sr_ary_need»,
  .defn «__sr_ary_deep»,
  .defn «__sr_ary_level»,
  .defn «__sr_ary_one»,
  .classDef «Label»,
  .defn «__sr_text»,
  .defn «__sr_to_s1»,
  .defn «__sr_show»,
  .classDef «Crate»,
  .defn «kind_of»,
  .defn «recipient»,
  .defn «carried»,
  .defn «counts»,
  .defn «first_count»,
  .defn «last_count»,
  .expr (.pOut [(.call "kind_of" [(.sym "air"), (.str "books")]), (.call "recipient" [(.str "books"), (.str "Osaka")]), (.call "carried" [(.str "books"), (.str "Osaka")]), (.call "first_count" [(.int 3), (.int 4)]), (.call "last_count" [(.int 3), (.int 4)])]),
  .expr (.puts [(.call "__sr_show" [(.call "__sr_ary_deep" [(.new "Label" [(.sym "air"), (.str "books")])])]), (.call "__sr_to_s1" [(.new "Label" [(.sym "air"), (.str "books")]), (.str "[")])])]

end SpinelSem.FromRuby.ParcelLabels

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ParcelLabels.Code

open SpinelSem

/-- `def __sr_ary_try(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_ary_try» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Array" (← var "x")) (do notM (← dispatch call (← var "x") "respond_to?" [← symLit "__sr_to_ary"]))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← dispatch call (← var "x") "__sr_to_ary" [])
  let _ ← if (← isAM "NilClass" (← var "a")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Array" (← var "a")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " to Array (", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit "#to_ary gives ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "a"]], ← strLit ")"])
    )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_ary_try_eq» (call : Callee) : denote call ParcelLabels.«__sr_ary_try».body = «__sr_ary_try» call := by
  simp only [ParcelLabels.«__sr_ary_try», «__sr_ary_try», denote_unfold] <;> rfl

/-- `def __sr_ary_need(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_ary_need» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Array" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "x") "respond_to?" [← symLit "__sr_to_ary"]).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_text" [← (if (← orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))).truthy then (do dispatch call (← var "x") "inspect" []) else (do dispatch call .nil "%conv" [← strLit "%class", ← var "x"]))], ← strLit " into Array"])
    )
  let _ ← assign "a" (← dispatch call (← var "x") "__sr_to_ary" [])
  let _ ← if (← isAM "Array" (← var "a")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " to Array (", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit "#to_ary gives ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "a"]], ← strLit ")"])
    )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_ary_need_eq» (call : Callee) : denote call ParcelLabels.«__sr_ary_need».body = «__sr_ary_need» call := by
  simp only [ParcelLabels.«__sr_ary_need», «__sr_ary_need», denote_unfold] <;> rfl

/-- `def __sr_ary_deep(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_ary_deep» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← call "__sr_ary_try" [← var "x"])
  if (← isAM "Array" (← var "a")).truthy then
    sendBlock call (← var "a") "map" [] (blockM ["e"] ["e"] (do
      call "__sr_ary_deep" [← var "e"]
    ))
  else
    var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_ary_deep_eq» (call : Callee) : denote call ParcelLabels.«__sr_ary_deep».body = «__sr_ary_deep» call := by
  simp only [ParcelLabels.«__sr_ary_deep», «__sr_ary_deep», denote_unfold] <;> rfl

/-- `def __sr_ary_level(r, n)` を翻訳した Lean のコード（引数はローカル変数 `r`, `n`）。 -/
def «__sr_ary_level» (call : Callee) : RubyM Value := do
  if (← binop .eq (← var "n") (← lit 0)).truthy then
    var "r"
  else
    sendBlock call (← var "r") "map" [] (blockM ["e"] ["e", "a"] (do
      let _ ← assign "a" (← call "__sr_ary_try" [← var "e"])
      if (← isAM "Array" (← var "a")).truthy then
        call "__sr_ary_level" [← var "a", ← binop .sub (← var "n") (← lit 1)]
      else
        var "a"
    ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_ary_level_eq» (call : Callee) : denote call ParcelLabels.«__sr_ary_level».body = «__sr_ary_level» call := by
  simp only [ParcelLabels.«__sr_ary_level», «__sr_ary_level», denote_unfold] <;> rfl

/-- `def __sr_ary_one(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_ary_one» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← call "__sr_ary_try" [← var "x"])
  if (← isAM "Array" (← var "a")).truthy then
    var "a"
  else
    arrLit [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_ary_one_eq» (call : Callee) : denote call ParcelLabels.«__sr_ary_one».body = «__sr_ary_one» call := by
  simp only [ParcelLabels.«__sr_ary_one», «__sr_ary_one», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Label` の `def initialize(kind, text)` を翻訳した Lean のコード。 -/
def Label.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@kind" (← var "kind")
  ivarSet "@text" (← var "text")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«initialize_eq» (call : Callee) : denote call ParcelLabels.Label.«initialize».body = Label.«initialize» call := by
  simp only [ParcelLabels.Label.«initialize», Label.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Label` の `def __sr_own_class()` を翻訳した Lean のコード。 -/
def Label.«__sr_own_class» (call : Callee) : RubyM Value := do
  ivar "@kind"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«__sr_own_class_eq» (call : Callee) : denote call ParcelLabels.Label.«__sr_own_class».body = Label.«__sr_own_class» call := by
  simp only [ParcelLabels.Label.«__sr_own_class», Label.«__sr_own_class», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Label` の `def __sr_own_send(to)` を翻訳した Lean のコード。 -/
def Label.«__sr_own_send» (call : Callee) : RubyM Value := do
  hashLit [.nil, ← symLit "to", ← var "to", ← symLit "text", ← ivar "@text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«__sr_own_send_eq» (call : Callee) : denote call ParcelLabels.Label.«__sr_own_send».body = Label.«__sr_own_send» call := by
  simp only [ParcelLabels.Label.«__sr_own_send», Label.«__sr_own_send», denote_unfold] <;> rfl

/-- `class Label` の `def __sr_op_to_s(open = "<")` を翻訳した Lean のコード。 -/
def Label.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  interp [← call "__sr_text" [← var "open"], ← call "__sr_text" [← ivar "@text"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Label.«__sr_op_to_s_eq» (call : Callee) : denote call ParcelLabels.Label.«__sr_op_to_s».body = Label.«__sr_op_to_s» call := by
  simp only [ParcelLabels.Label.«__sr_op_to_s», Label.«__sr_op_to_s», denote_unfold] <;> rfl

/-- `def __sr_text(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_text» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Label" (← var "r")).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "r")
    )
  let _ ← assign "s" (← dispatch call (← var "r") "__sr_op_to_s" [])
  if (← isAM "String" (← var "s")).truthy then
    var "s"
  else
    dispatch call .nil "%oom:a to_s that does not return a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_text_eq» (call : Callee) : denote call ParcelLabels.«__sr_text».body = «__sr_text» call := by
  simp only [ParcelLabels.«__sr_text», «__sr_text», denote_unfold] <;> rfl

/-- `def __sr_to_s1(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_to_s1» (call : Callee) : RubyM Value := do
  if (← isAM "Label" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_to_s" [← var "a"]
  else
    dispatch call (← var "r") "to_s" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_to_s1_eq» (call : Callee) : denote call ParcelLabels.«__sr_to_s1».body = «__sr_to_s1» call := by
  simp only [ParcelLabels.«__sr_to_s1», «__sr_to_s1», denote_unfold] <;> rfl

/-- `def __sr_show(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_show» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    sendBlock call (← var "r") "map" [] (blockM ["v"] ["v"] (do
      call "__sr_show" [← var "v"]
    ))
  else
    call "__sr_text" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_show_eq» (call : Callee) : denote call ParcelLabels.«__sr_show».body = «__sr_show» call := by
  simp only [ParcelLabels.«__sr_show», «__sr_show», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Crate` の `def initialize(name, count)` を翻訳した Lean のコード。 -/
def Crate.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@name" (← var "name")
  ivarSet "@count" (← var "count")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Crate.«initialize_eq» (call : Callee) : denote call ParcelLabels.Crate.«initialize».body = Crate.«initialize» call := by
  simp only [ParcelLabels.Crate.«initialize», Crate.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Crate` の `def __sr_to_ary()` を翻訳した Lean のコード。 -/
def Crate.«__sr_to_ary» (call : Callee) : RubyM Value := do
  arrLit [← ivar "@name", ← ivar "@count"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Crate.«__sr_to_ary_eq» (call : Callee) : denote call ParcelLabels.Crate.«__sr_to_ary».body = Crate.«__sr_to_ary» call := by
  simp only [ParcelLabels.Crate.«__sr_to_ary», Crate.«__sr_to_ary», denote_unfold] <;> rfl

/-- `def kind_of(kind, text)` を翻訳した Lean のコード（引数はローカル変数 `kind`, `text`）。 -/
def «kind_of» (call : Callee) : RubyM Value := do
  dispatch call (← newObj call "Label" [← var "kind", ← var "text"]) "__sr_own_class" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kind_of_eq» (call : Callee) : denote call ParcelLabels.«kind_of».body = «kind_of» call := by
  simp only [ParcelLabels.«kind_of», «kind_of», denote_unfold] <;> rfl

/-- `def recipient(text, to)` を翻訳した Lean のコード（引数はローカル変数 `text`, `to`）。 -/
def «recipient» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← newObj call "Label" [← symLit "post", ← var "text"]) "__sr_own_send" [← var "to"]) "[]" [← symLit "to"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «recipient_eq» (call : Callee) : denote call ParcelLabels.«recipient».body = «recipient» call := by
  simp only [ParcelLabels.«recipient», «recipient», denote_unfold] <;> rfl

/-- `def carried(text, to)` を翻訳した Lean のコード（引数はローカル変数 `text`, `to`）。 -/
def «carried» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← newObj call "Label" [← symLit "post", ← var "text"]) "__sr_own_send" [← var "to"]) "[]" [← symLit "text"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «carried_eq» (call : Callee) : denote call ParcelLabels.«carried».body = «carried» call := by
  simp only [ParcelLabels.«carried», «carried», denote_unfold] <;> rfl

/-- `def counts(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «counts» (call : Callee) : RubyM Value := do
  sendBlock call (← arrLit [← newObj call "Crate" [← strLit "pens", ← var "a"], ← newObj call "Crate" [← strLit "cups", ← var "b"]]) "map" [] (blockM ["__sr_1"] ["__sr_1", "__sr_2", "__sr_3"] (do
    let _ ← assign "__sr_2" .nil
    let _ ← assign "__sr_3" .nil
    let _ ← masgnM [(.var "__sr_2"), (.var "__sr_3")] [← call "__sr_ary_try" [← var "__sr_1"]]
    var "__sr_3"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «counts_eq» (call : Callee) : denote call ParcelLabels.«counts».body = «counts» call := by
  simp only [ParcelLabels.«counts», «counts», denote_unfold] <;> rfl

/-- `def first_count(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «first_count» (call : Callee) : RubyM Value := do
  dispatch call (← call "counts" [← var "a", ← var "b"]) "first" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «first_count_eq» (call : Callee) : denote call ParcelLabels.«first_count».body = «first_count» call := by
  simp only [ParcelLabels.«first_count», «first_count», denote_unfold] <;> rfl

/-- `def last_count(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «last_count» (call : Callee) : RubyM Value := do
  dispatch call (← call "counts" [← var "a", ← var "b"]) "last" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_count_eq» (call : Callee) : denote call ParcelLabels.«last_count».body = «last_count» call := by
  simp only [ParcelLabels.«last_count», «last_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ParcelLabels.Code
