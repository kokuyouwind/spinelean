-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/export_formats.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ExportFormats

open SpinelSem

/-- `def __sr_names_back()` -/
def «__sr_names_back» : MethodDef where
  name := "__sr_names_back"
  params := []
  body := .nil

/-- `def __sr_puts_2(xs)` -/
def «__sr_puts_2» : MethodDef where
  name := "__sr_puts_2"
  params := ["xs"]
  body := (.seq (.ite (.send (.var "xs") "empty?" []) (.ret (.puts [])) .nil) (.seq (.sendBlock (.var "xs") "each" [] ["__sr_4"] ["__sr_4", "__sr_5"] (.ite (.isA (.var "__sr_4") "Array") (.ite (.send (.var "__sr_4") "empty?" []) .nil (.call "__sr_puts_2" [(.var "__sr_4")])) (.puts [(.ite (.send (.assign "__sr_5" (.send (.interp [(.var "__sr_4")]) "%str_new" [])) "include?" [(.str "__sr_")]) (.send (.var "__sr_5") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_5"))]))) .nil))

/-- `class Format` の `def self.inherited(kind)` -/
def Format.«self.inherited» : MethodDef where
  name := "inherited"
  params := ["kind"]
  body := (.send (.const "Format::NAMES") "<<" [(.ite (.andOp (.isA (.assign "__sr_6" (.send (.var "kind") "name" [])) "String") (.send (.var "__sr_6") "include?" [(.str "__sr_")])) (.send (.var "__sr_6") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_6"))])

/-- `class Format` の `def self.label()` -/
def Format.«self.label» : MethodDef where
  name := "label"
  params := []
  body := (.send (.interp [(.str "["), (.ite (.andOp (.isA (.assign "__sr_7" (.send (.interp [(.send .nil "%conv" [(.str "%class_const"), (.str "Format")])]) "%str_new" [])) "String") (.send (.var "__sr_7") "include?" [(.str "__sr_")])) (.send (.var "__sr_7") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_7")), (.str "]")]) "%str_new" [])

/-- `class Format` -/
def «Format» : ClassDef where
  name := "Format"
  members := []
  smethods := [Format.«self.inherited», Format.«self.label»]

/-- `class Export__sr_Csv` の `def self.inherited(kind)` -/
def Export__sr_Csv.«self.inherited» : MethodDef where
  name := "inherited"
  params := ["kind"]
  body := (.send (.const "Format::NAMES") "<<" [(.ite (.andOp (.isA (.assign "__sr_6" (.send (.var "kind") "name" [])) "String") (.send (.var "__sr_6") "include?" [(.str "__sr_")])) (.send (.var "__sr_6") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_6"))])

/-- `class Export__sr_Csv` の `def self.label()` -/
def Export__sr_Csv.«self.label» : MethodDef where
  name := "label"
  params := []
  body := (.send (.interp [(.str "["), (.ite (.andOp (.isA (.assign "__sr_7" (.send (.interp [(.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv")])]) "%str_new" [])) "String") (.send (.var "__sr_7") "include?" [(.str "__sr_")])) (.send (.var "__sr_7") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_7")), (.str "]")]) "%str_new" [])

/-- `class Export__sr_Csv < Format` -/
def «Export__sr_Csv» : ClassDef where
  name := "Export__sr_Csv"
  members := []
  parent := some "Format"
  smethods := [Export__sr_Csv.«self.inherited», Export__sr_Csv.«self.label»]

/-- `class Export__sr_Csv` の `def join(xs)` -/
def Export__sr_Csv.«join» : MethodDef where
  name := "join"
  params := ["xs"]
  body := (.ite (.andOp (.isA (.assign "__sr_9" (.send (.sendBlock (.var "xs") "map" [] ["__sr_3"] ["__sr_3", "__sr_8"] (.ite (.andOp (.isA (.assign "__sr_8" (.send (.var "__sr_3") "to_s" [])) "String") (.send (.var "__sr_8") "include?" [(.str "__sr_")])) (.send (.var "__sr_8") "%fresh" [(.str "gsub"), (.str "__sr_"), (.str "::")]) (.var "__sr_8"))) "join" [(.str ",")])) "String") (.send (.var "__sr_9") "include?" [(.str "__sr_")])) (.send (.var "__sr_9") "%fresh" [(.str "gsub"), (.str "__sr_"), (.str "::")]) (.var "__sr_9"))

/-- `class Export__sr_Csv < Format`（本体の続き） -/
def «Export__sr_Csv%2» : ClassDef where
  name := "Export__sr_Csv"
  members := [.defn Export__sr_Csv.«join»]
  parent := some "Format"
  smethods := [Export__sr_Csv.«self.inherited», Export__sr_Csv.«self.label»]
  again := true

/-- `class Export__sr_Csv__sr_Short` の `def self.label()` -/
def Export__sr_Csv__sr_Short.«self.label» : MethodDef where
  name := "label"
  params := []
  body := (.send (.interp [(.str "["), (.ite (.andOp (.isA (.assign "__sr_7" (.send (.interp [(.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv__sr_Short")])]) "%str_new" [])) "String") (.send (.var "__sr_7") "include?" [(.str "__sr_")])) (.send (.var "__sr_7") "gsub" [(.str "__sr_"), (.str "::")]) (.var "__sr_7")), (.str "]")]) "%str_new" [])

/-- `class Export__sr_Csv__sr_Short < Export__sr_Csv` -/
def «Export__sr_Csv__sr_Short» : ClassDef where
  name := "Export__sr_Csv__sr_Short"
  members := []
  parent := some "Export__sr_Csv"
  smethods := [Export__sr_Csv__sr_Short.«self.label»]

/-- `class Export__sr_Csv__sr_Short` の `def join(xs)` -/
def Export__sr_Csv__sr_Short.«join» : MethodDef where
  name := "join"
  params := ["xs"]
  body := (.call "Export__sr_Csv#join" [.self, (.send (.var "xs") "first" [(.int 2)])])

/-- `class Export__sr_Csv__sr_Short < Export__sr_Csv`（本体の続き） -/
def «Export__sr_Csv__sr_Short%2» : ClassDef where
  name := "Export__sr_Csv__sr_Short"
  members := [.defn Export__sr_Csv__sr_Short.«join»]
  parent := some "Export__sr_Csv"
  smethods := [Export__sr_Csv__sr_Short.«self.label»]
  again := true

/-- `module Export` の `def self.__sr_11()` -/
def Export.«self.__sr_11» : MethodDef where
  name := "__sr_11"
  params := []
  body := (.rescue (.raiseC "ArgumentError" (.str "no rows")) [{ classes := ["ArgumentError"], var := some (.var "%ex1") }] [(.seq (.send (.const "$__sr_1_e") "[]=" [(.int 0), (.var "%ex1")]) (.puts [(.send (.send (.send (.const "$__sr_1_e") "[]" [(.int 0)]) "message" []) "gsub" [(.str "__sr_"), (.str "::")])]))])

/-- `module Export` の `def self.default()` -/
def Export.«self.default» : MethodDef where
  name := "default"
  params := []
  body := (.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv__sr_Short")])

/-- `module Export` -/
def «Export» : ClassDef where
  name := "Export"
  members := []
  isModule := true
  smethods := [Export.«self.__sr_11», Export.«self.default»]

/-- `tests/programs/export_formats.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_names_back»,
  .defn «__sr_puts_2»,
  .classDef «Format»,
  .expr (.seq (.constSet "$__sr_1_e" (.arr [.nil])) (.constSet "Format::NAMES" (.arr []))),
  .expr (.constSet "Export__sr_Failure" (.send .nil "%conv" [(.str "%class_const"), (.str "ArgumentError")])),
  .classDef «Export__sr_Csv»,
  .expr (.call "Format.inherited" [(.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv")])]),
  .classDef «Export__sr_Csv%2»,
  .classDef «Export__sr_Csv__sr_Short»,
  .expr (.call "Export__sr_Csv.inherited" [(.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv__sr_Short")])]),
  .classDef «Export__sr_Csv__sr_Short%2»,
  .classDef «Export»,
  .expr (.call "Export.__sr_11" []),
  .expr (.call "__sr_puts_2" [(.arr [(.const "Format::NAMES")])]),
  .expr (.call "__sr_puts_2" [(.arr [(.send (.call "Export.default" []) "label" [])])]),
  .expr (.call "__sr_puts_2" [(.arr [(.ite (.andOp (.isA (.assign "__sr_10" (.send (.send .nil "%exc" [(.str "named"), (.send .nil "%conv" [(.str "%class_new"), (.call "Export.default" [])]), .nil]) "join" [(.arr [(.int 1), (.int 2), (.int 3)])])) "String") (.send (.var "__sr_10") "include?" [(.str "__sr_")])) (.send (.var "__sr_10") "%fresh" [(.str "gsub"), (.str "__sr_"), (.str "::")]) (.var "__sr_10"))])]),
  .expr (.puts [(.send (.send (.send .nil "%conv" [(.str "%class_super"), (.send .nil "%conv" [(.str "%class_const"), (.str "Export__sr_Csv__sr_Short")])]) "inspect" []) "gsub" [(.str "__sr_"), (.str "::")]), (.send .nil "inspect" [])]),
  .expr (.rescue (.raiseC "NameError" (.str "uninitialized constant Export::Xml")) [{ classes := ["NameError"], var := some (.var "e") }] [(.puts [(.send (.send (.var "e") "message" []) "gsub" [(.str "__sr_"), (.str "::")])])])]

end SpinelSem.FromRuby.ExportFormats

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ExportFormats.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_names_back()` を翻訳した Lean のコード（引数はローカル変数 ）。 -/
def «__sr_names_back» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_names_back_eq» (call : Callee) : denote call ExportFormats.«__sr_names_back».body = «__sr_names_back» call := by
  simp only [ExportFormats.«__sr_names_back», «__sr_names_back», denote_unfold] <;> rfl

/-- `def __sr_puts_2(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «__sr_puts_2» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "xs") "empty?" []).truthy then (do
      returnM (← puts [])
    ) else (do
      pure .nil
    )
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["__sr_4"] ["__sr_4", "__sr_5"] (do
    if (← isAM "Array" (← var "__sr_4")).truthy then
      if (← dispatch call (← var "__sr_4") "empty?" []).truthy then
        pure .nil
      else
        call "__sr_puts_2" [← var "__sr_4"]
    else
      puts [← (if (← dispatch call (← assign "__sr_5" (← dispatch call (← interp [← var "__sr_4"]) "%str_new" [])) "include?" [← strLit "__sr_"]).truthy then (do dispatch call (← var "__sr_5") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_5"))]
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_puts_2_eq» (call : Callee) : denote call ExportFormats.«__sr_puts_2».body = «__sr_puts_2» call := by
  simp only [ExportFormats.«__sr_puts_2», «__sr_puts_2», denote_unfold] <;> rfl

/-- `class Format` の `def self.inherited(kind)` を翻訳した Lean のコード。 -/
def Format.«self.inherited» (call : Callee) : RubyM Value := do
  dispatch call (← constM "Format::NAMES") "<<" [← (if (← andM (do isAM "String" (← assign "__sr_6" (← dispatch call (← var "kind") "name" []))) (do dispatch call (← var "__sr_6") "include?" [← strLit "__sr_"])).truthy then (do dispatch call (← var "__sr_6") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_6"))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Format.«self.inherited_eq» (call : Callee) : denote call ExportFormats.Format.«self.inherited».body = Format.«self.inherited» call := by
  simp only [ExportFormats.Format.«self.inherited», Format.«self.inherited», denote_unfold] <;> rfl

/-- `class Format` の `def self.label()` を翻訳した Lean のコード。 -/
def Format.«self.label» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← strLit "[", ← (if (← andM (do isAM "String" (← assign "__sr_7" (← dispatch call (← interp [← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Format"]]) "%str_new" []))) (do dispatch call (← var "__sr_7") "include?" [← strLit "__sr_"])).truthy then (do dispatch call (← var "__sr_7") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_7")), ← strLit "]"]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Format.«self.label_eq» (call : Callee) : denote call ExportFormats.Format.«self.label».body = Format.«self.label» call := by
  simp only [ExportFormats.Format.«self.label», Format.«self.label», denote_unfold] <;> rfl

/-- `class Export__sr_Csv` の `def self.inherited(kind)` を翻訳した Lean のコード。 -/
def Export__sr_Csv.«self.inherited» (call : Callee) : RubyM Value := do
  dispatch call (← constM "Format::NAMES") "<<" [← (if (← andM (do isAM "String" (← assign "__sr_6" (← dispatch call (← var "kind") "name" []))) (do dispatch call (← var "__sr_6") "include?" [← strLit "__sr_"])).truthy then (do dispatch call (← var "__sr_6") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_6"))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export__sr_Csv.«self.inherited_eq» (call : Callee) : denote call ExportFormats.Export__sr_Csv.«self.inherited».body = Export__sr_Csv.«self.inherited» call := by
  simp only [ExportFormats.Export__sr_Csv.«self.inherited», Export__sr_Csv.«self.inherited», denote_unfold] <;> rfl

/-- `class Export__sr_Csv` の `def self.label()` を翻訳した Lean のコード。 -/
def Export__sr_Csv.«self.label» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← strLit "[", ← (if (← andM (do isAM "String" (← assign "__sr_7" (← dispatch call (← interp [← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Export__sr_Csv"]]) "%str_new" []))) (do dispatch call (← var "__sr_7") "include?" [← strLit "__sr_"])).truthy then (do dispatch call (← var "__sr_7") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_7")), ← strLit "]"]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export__sr_Csv.«self.label_eq» (call : Callee) : denote call ExportFormats.Export__sr_Csv.«self.label».body = Export__sr_Csv.«self.label» call := by
  simp only [ExportFormats.Export__sr_Csv.«self.label», Export__sr_Csv.«self.label», denote_unfold] <;> rfl

/-- `class Export__sr_Csv` の `def join(xs)` を翻訳した Lean のコード。 -/
def Export__sr_Csv.«join» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "String" (← assign "__sr_9" (← dispatch call (← sendBlock call (← var "xs") "map" [] (blockM ["__sr_3"] ["__sr_3", "__sr_8"] (do
    if (← andM (do isAM "String" (← assign "__sr_8" (← dispatch call (← var "__sr_3") "to_s" []))) (do dispatch call (← var "__sr_8") "include?" [← strLit "__sr_"])).truthy then
      dispatch call (← var "__sr_8") "%fresh" [← strLit "gsub", ← strLit "__sr_", ← strLit "::"]
    else
      var "__sr_8"
  ))) "join" [← strLit ","]))) (do dispatch call (← var "__sr_9") "include?" [← strLit "__sr_"])).truthy then
    dispatch call (← var "__sr_9") "%fresh" [← strLit "gsub", ← strLit "__sr_", ← strLit "::"]
  else
    var "__sr_9"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export__sr_Csv.«join_eq» (call : Callee) : denote call ExportFormats.Export__sr_Csv.«join».body = Export__sr_Csv.«join» call := by
  simp only [ExportFormats.Export__sr_Csv.«join», Export__sr_Csv.«join», denote_unfold] <;> rfl

/-- `class Export__sr_Csv__sr_Short` の `def self.label()` を翻訳した Lean のコード。 -/
def Export__sr_Csv__sr_Short.«self.label» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← strLit "[", ← (if (← andM (do isAM "String" (← assign "__sr_7" (← dispatch call (← interp [← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Export__sr_Csv__sr_Short"]]) "%str_new" []))) (do dispatch call (← var "__sr_7") "include?" [← strLit "__sr_"])).truthy then (do dispatch call (← var "__sr_7") "gsub" [← strLit "__sr_", ← strLit "::"]) else (do var "__sr_7")), ← strLit "]"]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export__sr_Csv__sr_Short.«self.label_eq» (call : Callee) : denote call ExportFormats.Export__sr_Csv__sr_Short.«self.label».body = Export__sr_Csv__sr_Short.«self.label» call := by
  simp only [ExportFormats.Export__sr_Csv__sr_Short.«self.label», Export__sr_Csv__sr_Short.«self.label», denote_unfold] <;> rfl

/-- `class Export__sr_Csv__sr_Short` の `def join(xs)` を翻訳した Lean のコード。 -/
def Export__sr_Csv__sr_Short.«join» (call : Callee) : RubyM Value := do
  call "Export__sr_Csv#join" [← selfVal, ← dispatch call (← var "xs") "first" [← lit 2]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export__sr_Csv__sr_Short.«join_eq» (call : Callee) : denote call ExportFormats.Export__sr_Csv__sr_Short.«join».body = Export__sr_Csv__sr_Short.«join» call := by
  simp only [ExportFormats.Export__sr_Csv__sr_Short.«join», Export__sr_Csv__sr_Short.«join», denote_unfold] <;> rfl

/-- `module Export` の `def self.__sr_11()` を翻訳した Lean のコード。 -/
def Export.«self.__sr_11» (call : Callee) : RubyM Value := do
  rescueM (do
    raiseCM "ArgumentError" (← strLit "no rows")
  ) [{ classes := ["ArgumentError"], var := some (.var "%ex1") }] [
    (do
      let _ ← dispatch call (← constM "$__sr_1_e") "[]=" [← lit 0, ← var "%ex1"]
      puts [← dispatch call (← dispatch call (← dispatch call (← constM "$__sr_1_e") "[]" [← lit 0]) "message" []) "gsub" [← strLit "__sr_", ← strLit "::"]]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export.«self.__sr_11_eq» (call : Callee) : denote call ExportFormats.Export.«self.__sr_11».body = Export.«self.__sr_11» call := by
  simp only [ExportFormats.Export.«self.__sr_11», Export.«self.__sr_11», denote_unfold] <;> rfl

/-- `module Export` の `def self.default()` を翻訳した Lean のコード。 -/
def Export.«self.default» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Export__sr_Csv__sr_Short"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Export.«self.default_eq» (call : Callee) : denote call ExportFormats.Export.«self.default».body = Export.«self.default» call := by
  simp only [ExportFormats.Export.«self.default», Export.«self.default», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ExportFormats.Code
