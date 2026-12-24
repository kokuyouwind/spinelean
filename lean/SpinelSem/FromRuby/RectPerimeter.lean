-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rect_perimeter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RectPerimeter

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
  body := (.seq (.ite (.isA (.var "o") "Rect") (.ret (.orOp (.binop .eq (.send (.var "n") "reverse" []) (.str "retemirep")) (.binop .eq (.send (.var "n") "reverse" []) (.str "emulov")))) .nil) (.seq (.ite (.binop .eq (.var "o") (.send .nil "%conv" [(.str "%class_const"), (.str "Rect")])) (.ret (.bool false)) .nil) (.seq (.ite (.isA (.var "o") "Proc") (.ret (.bool false)) .nil) (.seq (.ite (.binop .eq (.send (.send (.send .nil "%conv" [(.str "%class"), (.var "o")]) "to_s" []) "reverse" []) (.str "dohteM")) (.ret (.bool false)) .nil) (.seq (.ite (.isA (.var "o") "Exception") (.ret (.bool false)) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "o") "NilClass") (.isA (.var "o") "TrueClass")) (.isA (.var "o") "FalseClass")) (.isA (.var "o") "Integer")) (.isA (.var "o") "Float")) (.isA (.var "o") "String")) (.isA (.var "o") "Symbol")) (.isA (.var "o") "Array")) (.isA (.var "o") "Hash")) (.isA (.var "o") "Range")) (.ret (.bool false)) .nil) (.send (.var "o") "respond_to?" [(.var "n")])))))))

/-- `class Rect` の `def initialize(width, height)` -/
def Rect.«initialize» : MethodDef where
  name := "initialize"
  params := ["width", "height"]
  body := (.seq (.ivarSet "@width" (.var "width")) (.ivarSet "@height" (.var "height")))

/-- `class Rect` の `def area()` -/
def Rect.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.ivar "@width") (.ivar "@height"))

/-- `class Rect` の `def perimeter(*args)` -/
def Rect.«perimeter» : MethodDef where
  name := "perimeter"
  params := []
  body := (.ite (.binop .eq (.sym "perimeter") (.sym "perimeter")) (.binop .mul (.binop .add (.ivar "@width") (.ivar "@height")) (.int 2)) (.raiseC "NoMethodError" (.interp [(.str "undefined method 'perimeter' for an instance of "), (.send .nil "%conv" [(.str "%class"), .self])])))
  rest := some "args"

/-- `class Rect` の `def volume(*__sr_rest)` -/
def Rect.«volume» : MethodDef where
  name := "volume"
  params := []
  body := (.raiseC "NoMethodError" (.interp [(.str "undefined method 'volume' for an instance of "), (.send .nil "%conv" [(.str "%class"), .self])]))
  rest := some "__sr_rest"

/-- `class Rect` の `def __sr_answers_perimeter()` -/
def Rect.«__sr_answers_perimeter» : MethodDef where
  name := "__sr_answers_perimeter"
  params := []
  body := (.orOp (.binop .eq (.sym "perimeter") (.sym "perimeter")) (.bool false))

/-- `class Rect` の `def __sr_answers_volume()` -/
def Rect.«__sr_answers_volume» : MethodDef where
  name := "__sr_answers_volume"
  params := []
  body := (.orOp (.binop .eq (.sym "volume") (.sym "perimeter")) (.bool false))

/-- `class Rect` -/
def «Rect» : ClassDef where
  name := "Rect"
  members := [.defn Rect.«initialize», .defn Rect.«area», .defn Rect.«perimeter», .defn Rect.«volume», .defn Rect.«__sr_answers_perimeter», .defn Rect.«__sr_answers_volume»]

/-- `tests/programs/rect_perimeter.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_responds_name»,
  .defn «__sr_responds»,
  .defn «__sr_responds_all»,
  .defn «__sr_responds_of_object»,
  .defn «__sr_responds_by_table»,
  .classDef «Rect»,
  .expr (.assign "r" (.new "Rect" [(.int 3), (.int 4)])),
  .expr (.pOut [(.send (.var "r") "area" []), (.send (.var "r") "perimeter" [])]),
  .expr (.pOut [(.seq (.assign "__sr_1" (.var "r")) (.ite (.isA (.var "__sr_1") "Rect") (.ite (.send (.var "__sr_1") "__sr_answers_perimeter" []) (.bool true) (.bool false)) (.call "__sr_responds" [(.var "__sr_1"), (.sym "perimeter")]))), (.seq (.assign "__sr_2" (.var "r")) (.ite (.isA (.var "__sr_2") "Rect") (.ite (.send (.var "__sr_2") "__sr_answers_volume" []) (.bool true) (.bool false)) (.call "__sr_responds" [(.var "__sr_2"), (.sym "volume")])))]),
  .expr (.rescue (.send (.var "r") "volume" []) [{ classes := ["NoMethodError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RectPerimeter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RectPerimeter.Code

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
theorem «__sr_responds_name_eq» (call : Callee) : denote call RectPerimeter.«__sr_responds_name».body = «__sr_responds_name» call := by
  simp only [RectPerimeter.«__sr_responds_name», «__sr_responds_name», denote_unfold] <;> rfl

/-- `def __sr_responds(o, m)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`）。 -/
def «__sr_responds» (call : Callee) : RubyM Value := do
  call "__sr_responds_of_object" [← var "o", ← var "m", (.bool false)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_eq» (call : Callee) : denote call RectPerimeter.«__sr_responds».body = «__sr_responds» call := by
  simp only [RectPerimeter.«__sr_responds», «__sr_responds», denote_unfold] <;> rfl

/-- `def __sr_responds_all(o, m, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`, `all`）。 -/
def «__sr_responds_all» (call : Callee) : RubyM Value := do
  call "__sr_responds_of_object" [← var "o", ← var "m", ← var "all"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_all_eq» (call : Callee) : denote call RectPerimeter.«__sr_responds_all».body = «__sr_responds_all» call := by
  simp only [RectPerimeter.«__sr_responds_all», «__sr_responds_all», denote_unfold] <;> rfl

/-- `def __sr_responds_of_object(o, m, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `m`, `all`）。 -/
def «__sr_responds_of_object» (call : Callee) : RubyM Value := do
  let _ ← if (← call "__sr_responds_by_table" [← var "o", ← call "__sr_responds_name" [← var "m"], ← var "all"]).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_responds_of_object_eq» (call : Callee) : denote call RectPerimeter.«__sr_responds_of_object».body = «__sr_responds_of_object» call := by
  simp only [RectPerimeter.«__sr_responds_of_object», «__sr_responds_of_object», denote_unfold] <;> rfl

/-- `def __sr_responds_by_table(o, n, all)` を翻訳した Lean のコード（引数はローカル変数 `o`, `n`, `all`）。 -/
def «__sr_responds_by_table» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Rect" (← var "o")).truthy then (do
      returnM (← orM (do binop .eq (← dispatch call (← var "n") "reverse" []) (← strLit "retemirep")) (do binop .eq (← dispatch call (← var "n") "reverse" []) (← strLit "emulov")))
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← var "o") (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Rect"])).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Proc" (← var "o")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← dispatch call (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "o"]) "to_s" []) "reverse" []) (← strLit "dohteM")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Exception" (← var "o")).truthy then (do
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
theorem «__sr_responds_by_table_eq» (call : Callee) : denote call RectPerimeter.«__sr_responds_by_table».body = «__sr_responds_by_table» call := by
  simp only [RectPerimeter.«__sr_responds_by_table», «__sr_responds_by_table», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def initialize(width, height)` を翻訳した Lean のコード。 -/
def Rect.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@width" (← var "width")
  ivarSet "@height" (← var "height")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«initialize_eq» (call : Callee) : denote call RectPerimeter.Rect.«initialize».body = Rect.«initialize» call := by
  simp only [RectPerimeter.Rect.«initialize», Rect.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def area()` を翻訳した Lean のコード。 -/
def Rect.«area» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@width") (← ivar "@height")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«area_eq» (call : Callee) : denote call RectPerimeter.Rect.«area».body = Rect.«area» call := by
  simp only [RectPerimeter.Rect.«area», Rect.«area», denote_unfold] <;> rfl

/-- `class Rect` の `def perimeter(*args)` を翻訳した Lean のコード。 -/
def Rect.«perimeter» (call : Callee) : RubyM Value := do
  if (← binop .eq (← symLit "perimeter") (← symLit "perimeter")).truthy then
    binop .mul (← binop .add (← ivar "@width") (← ivar "@height")) (← lit 2)
  else
    raiseCM "NoMethodError" (← interp [← strLit "undefined method 'perimeter' for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«perimeter_eq» (call : Callee) : denote call RectPerimeter.Rect.«perimeter».body = Rect.«perimeter» call := by
  simp only [RectPerimeter.Rect.«perimeter», Rect.«perimeter», denote_unfold] <;> rfl

/-- `class Rect` の `def volume(*__sr_rest)` を翻訳した Lean のコード。 -/
def Rect.«volume» (call : Callee) : RubyM Value := do
  raiseCM "NoMethodError" (← interp [← strLit "undefined method 'volume' for an instance of ", ← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«volume_eq» (call : Callee) : denote call RectPerimeter.Rect.«volume».body = Rect.«volume» call := by
  simp only [RectPerimeter.Rect.«volume», Rect.«volume», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def __sr_answers_perimeter()` を翻訳した Lean のコード。 -/
def Rect.«__sr_answers_perimeter» (call : Callee) : RubyM Value := do
  orM (do binop .eq (← symLit "perimeter") (← symLit "perimeter")) (do pure (.bool false))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«__sr_answers_perimeter_eq» (call : Callee) : denote call RectPerimeter.Rect.«__sr_answers_perimeter».body = Rect.«__sr_answers_perimeter» call := by
  simp only [RectPerimeter.Rect.«__sr_answers_perimeter», Rect.«__sr_answers_perimeter», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Rect` の `def __sr_answers_volume()` を翻訳した Lean のコード。 -/
def Rect.«__sr_answers_volume» (call : Callee) : RubyM Value := do
  orM (do binop .eq (← symLit "volume") (← symLit "perimeter")) (do pure (.bool false))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«__sr_answers_volume_eq» (call : Callee) : denote call RectPerimeter.Rect.«__sr_answers_volume».body = Rect.«__sr_answers_volume» call := by
  simp only [RectPerimeter.Rect.«__sr_answers_volume», Rect.«__sr_answers_volume», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RectPerimeter.Code
