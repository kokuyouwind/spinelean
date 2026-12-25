-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/span_record.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SpanRecord

open SpinelSem

/-- `class Struct__sr_base` の `def __sr_names()` -/
def Struct__sr_base.«__sr_names» : MethodDef where
  name := "__sr_names"
  params := []
  body := (.arr [])

/-- `class Struct__sr_base` の `def __sr_labels()` -/
def Struct__sr_base.«__sr_labels» : MethodDef where
  name := "__sr_labels"
  params := []
  body := (.arr [])

/-- `class Struct__sr_base` の `def __sr_slot(k)` -/
def Struct__sr_base.«__sr_slot» : MethodDef where
  name := "__sr_slot"
  params := ["k"]
  body := .nil

/-- `class Struct__sr_base` の `def __sr_all()` -/
def Struct__sr_base.«__sr_all» : MethodDef where
  name := "__sr_all"
  params := []
  body := (.arr [])

/-- `class Struct__sr_base` の `def __sr_get(i)` -/
def Struct__sr_base.«__sr_get» : MethodDef where
  name := "__sr_get"
  params := ["i"]
  body := (.var "i")

/-- `class Struct__sr_base` の `def __sr_put(i, v)` -/
def Struct__sr_base.«__sr_put» : MethodDef where
  name := "__sr_put"
  params := ["i", "v"]
  body := (.var "v")

/-- `class Struct__sr_base` の `def __sr_fill(v)` -/
def Struct__sr_base.«__sr_fill» : MethodDef where
  name := "__sr_fill"
  params := ["v"]
  body := (.var "v")

/-- `class Struct__sr_base` の `def initialize(*v)` -/
def Struct__sr_base.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.seq (.ite (.binop .gt (.send (.var "v") "size" []) (.send (.send .self "__sr_names" []) "size" [])) (.raiseC "ArgumentError" (.str "struct size differs")) .nil) (.send .self "__sr_fill" [(.var "v")]))
  rest := some "v"

/-- `class Struct__sr_base` の `def size()` -/
def Struct__sr_base.«size» : MethodDef where
  name := "size"
  params := []
  body := (.send (.send .self "__sr_names" []) "size" [])

/-- `class Struct__sr_base` の `def each()` -/
def Struct__sr_base.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.send .nil "%oom:each without a block on a Struct" [])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.send .self "__sr_names" []) "size" [])) (.seq (.yield [(.send .self "__sr_get" [(.var "i")])]) (.assign "i" (.binop .add (.var "i") (.int 1))))) .self)))

/-- `class Struct__sr_base` の `def to_h()` -/
def Struct__sr_base.«to_h» : MethodDef where
  name := "to_h"
  params := []
  body := (.seq (.assign "h" (.hash [.nil])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.send .self "__sr_names" []) "size" [])) (.seq (.ite .blockGiven (.seq (.assign "r" (.yield [(.send (.send .self "__sr_names" []) "[]" [(.var "i")]), (.send .self "__sr_get" [(.var "i")])])) (.seq (.ite (.isA (.var "r") "Array") .nil (.raiseC "TypeError" (.interp [(.str "wrong element type "), (.send .nil "%conv" [(.str "%class"), (.var "r")]), (.str " (expected array)")]))) (.seq (.ite (.notOp (.opCall .eq (.send (.var "r") "size" []) (.int 2))) (.raiseC "ArgumentError" (.interp [(.str "element has wrong array length (expected 2, was "), (.send (.var "r") "size" []), (.str ")")])) .nil) (.send (.var "h") "[]=" [(.send (.var "r") "[]" [(.int 0)]), (.send (.var "r") "[]" [(.int 1)])])))) (.send (.var "h") "[]=" [(.send (.send .self "__sr_names" []) "[]" [(.var "i")]), (.send .self "__sr_get" [(.var "i")])])) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "h"))))

/-- `class Struct__sr_base` の `def ==(o)` -/
def Struct__sr_base.«==» : MethodDef where
  name := "=="
  params := ["o"]
  body := (.seq (.ite (.send .nil "%conv" [(.str "%same"), .self, (.var "o")]) (.ret (.bool true)) .nil) (.andOp (.opCall .eq (.send .nil "%conv" [(.str "%class"), (.var "o")]) (.send .nil "%conv" [(.str "%class"), .self])) (.opCall .eq (.send .self "__sr_all" []) (.send (.var "o") "__sr_all" []))))

/-- `class Struct__sr_base` の `def eql?(o)` -/
def Struct__sr_base.«eql?» : MethodDef where
  name := "eql?"
  params := ["o"]
  body := (.seq (.ite (.send .nil "%conv" [(.str "%same"), .self, (.var "o")]) (.ret (.bool true)) .nil) (.andOp (.opCall .eq (.send .nil "%conv" [(.str "%class"), (.var "o")]) (.send .nil "%conv" [(.str "%class"), .self])) (.send (.send .self "__sr_all" []) "eql?" [(.send (.var "o") "__sr_all" [])])))

/-- `class Struct__sr_base` の `def hash()` -/
def Struct__sr_base.«hash» : MethodDef where
  name := "hash"
  params := []
  body := (.send .nil "%conv" [(.str "%hash"), (.arr [(.send (.send .nil "%conv" [(.str "%class"), .self]) "to_s" []), (.send .self "__sr_all" [])])])

/-- `class Struct__sr_base` の `def inspect()` -/
def Struct__sr_base.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send .self "__sr_inspect" [])

/-- `class Struct__sr_base` の `def __sr_title()` -/
def Struct__sr_base.«__sr_title» : MethodDef where
  name := "__sr_title"
  params := []
  body := (.send (.interp [(.str "#<struct "), (.send (.send .nil "%conv" [(.str "%class"), .self]) "to_s" [])]) "%str_new" [])

/-- `class Struct__sr_base` の `def __sr_inspect()` -/
def Struct__sr_base.«__sr_inspect» : MethodDef where
  name := "__sr_inspect"
  params := []
  body := (.seq (.ite (.sendBlock (.send (.const "$__sr_showing") "[]" [(.int 0)]) "any?" [] ["x"] ["x"] (.send .nil "%conv" [(.str "%same"), (.var "x"), .self])) (.seq (.ite (.send (.send .self "__sr_title" []) "start_with?" [(.str "#<struct ")]) (.ret (.send (.binop .add (.send .self "__sr_title" []) (.str ":...>")) "%str_new" [])) .nil) (.send .nil "%oom:a Struct without a name in itself" [])) .nil) (.seq (.send (.send (.const "$__sr_showing") "[]" [(.int 0)]) "<<" [.self]) (.ensure (.send .self "__sr_fields" []) (.send (.send (.const "$__sr_showing") "[]" [(.int 0)]) "pop" []))))

/-- `class Struct__sr_base` の `def __sr_fields()` -/
def Struct__sr_base.«__sr_fields» : MethodDef where
  name := "__sr_fields"
  params := []
  body := (.seq (.assign "s" (.send .self "__sr_title" [])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.send .self "__sr_names" []) "size" [])) (.seq (.assign "s" (.binop .add (.var "s") (.ite (.binop .gt (.var "i") (.int 0)) (.str ", ") (.str " ")))) (.seq (.assign "t" (.send (.send .self "__sr_get" [(.var "i")]) "inspect" [])) (.seq (.ite (.isA (.var "t") "String") .nil (.send .nil "%oom:inspect that does not return a String" [])) (.seq (.assign "s" (.send (.binop .add (.var "s") (.binop .add (.binop .add (.send (.send .self "__sr_labels" []) "[]" [(.var "i")]) (.str "=")) (.var "t"))) "%str_new" [])) (.assign "i" (.binop .add (.var "i") (.int 1)))))))) (.send (.binop .add (.var "s") (.str ">")) "%str_new" []))))

/-- `class Struct__sr_base` -/
def «Struct__sr_base» : ClassDef where
  name := "Struct__sr_base"
  members := [.defn Struct__sr_base.«__sr_names», .defn Struct__sr_base.«__sr_labels», .defn Struct__sr_base.«__sr_slot», .defn Struct__sr_base.«__sr_all», .defn Struct__sr_base.«__sr_get», .defn Struct__sr_base.«__sr_put», .defn Struct__sr_base.«__sr_fill», .defn Struct__sr_base.«initialize», .defn Struct__sr_base.«size», .defn Struct__sr_base.«each», .defn Struct__sr_base.«to_h», .defn Struct__sr_base.«==», .defn Struct__sr_base.«eql?», .defn Struct__sr_base.«hash», .defn Struct__sr_base.«inspect», .defn Struct__sr_base.«__sr_title», .defn Struct__sr_base.«__sr_inspect», .defn Struct__sr_base.«__sr_fields», .writer "%frozen"]
  includes := ["Enumerable"]

/-- `def __sr_struct_text(o)` -/
def «__sr_struct_text» : MethodDef where
  name := "__sr_struct_text"
  params := ["o"]
  body := (.ite (.isA (.var "o") "Struct__sr_base") (.send (.var "o") "__sr_inspect" []) (.var "o"))

/-- `def __sr_struct_texts(o)` -/
def «__sr_struct_texts» : MethodDef where
  name := "__sr_struct_texts"
  params := ["o"]
  body := (.ite (.isA (.var "o") "Array") (.sendBlock (.send (.var "o") "flatten" []) "map" [] ["v"] ["v"] (.call "__sr_struct_text" [(.var "v")])) (.call "__sr_struct_text" [(.var "o")]))

/-- `class Record` の `def tagged(name)` -/
def Record.«tagged» : MethodDef where
  name := "tagged"
  params := ["name"]
  body := (.send (.interp [(.call "__sr_struct_text" [(.var "name")]), (.str ": "), (.send .self "to_a" [])]) "%str_new" [])

/-- `class Record < Struct__sr_base` -/
def «Record» : ClassDef where
  name := "Record"
  members := [.defn Record.«tagged», .writer "%frozen"]
  parent := some "Struct__sr_base"

/-- `class Span` の `def __sr_names()` -/
def Span.«__sr_names» : MethodDef where
  name := "__sr_names"
  params := []
  body := (.arr [(.sym "low"), (.sym "high")])

/-- `class Span` の `def __sr_labels()` -/
def Span.«__sr_labels» : MethodDef where
  name := "__sr_labels"
  params := []
  body := (.arr [(.str "low"), (.str "high")])

/-- `class Span` の `def __sr_slot(k)` -/
def Span.«__sr_slot» : MethodDef where
  name := "__sr_slot"
  params := ["k"]
  body := (.ite (.opCall .eq (.var "k") (.sym "low")) (.int 0) (.ite (.opCall .eq (.var "k") (.sym "high")) (.int 1) .nil))

/-- `class Span` の `def __sr_all()` -/
def Span.«__sr_all» : MethodDef where
  name := "__sr_all"
  params := []
  body := (.arr [(.ivar "@low"), (.ivar "@high")])

/-- `class Span` の `def __sr_get(i)` -/
def Span.«__sr_get» : MethodDef where
  name := "__sr_get"
  params := ["i"]
  body := (.ite (.opCall .eq (.var "i") (.int 0)) (.ivar "@low") (.ivar "@high"))

/-- `class Span` の `def __sr_put(i, v)` -/
def Span.«__sr_put» : MethodDef where
  name := "__sr_put"
  params := ["i", "v"]
  body := (.seq (.ite (.opCall .eq (.var "i") (.int 0)) (.ivarSet "@low" (.var "v")) .nil) (.seq (.ite (.opCall .eq (.var "i") (.int 1)) (.ivarSet "@high" (.var "v")) .nil) (.var "v")))

/-- `class Span` の `def __sr_fill(v)` -/
def Span.«__sr_fill» : MethodDef where
  name := "__sr_fill"
  params := ["v"]
  body := (.seq (.ivarSet "@low" (.send (.var "v") "[]" [(.int 0)])) (.seq (.ivarSet "@high" (.send (.var "v") "[]" [(.int 1)])) .nil))

/-- `class Span` の `def width()` -/
def Span.«width» : MethodDef where
  name := "width"
  params := []
  body := (.binop .sub (.send .self "high" []) (.send .self "low" []))

/-- `class Span` の `def stretch(n)` -/
def Span.«stretch» : MethodDef where
  name := "stretch"
  params := ["n"]
  body := (.seq (.send .self "high=" [(.binop .add (.send .self "high" []) (.var "n"))]) .self)

/-- `class Span < Record` -/
def «Span» : ClassDef where
  name := "Span"
  members := [.defn Span.«__sr_names», .defn Span.«__sr_labels», .defn Span.«__sr_slot», .defn Span.«__sr_all», .defn Span.«__sr_get», .defn Span.«__sr_put», .defn Span.«__sr_fill», .reader "low", .writer "low", .reader "high", .writer "high", .defn Span.«width», .defn Span.«stretch», .writer "%frozen"]
  parent := some "Record"

/-- `tests/programs/span_record.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_showing" (.arr [.nil])) (.send (.const "$__sr_showing") "[]=" [(.int 0), (.arr [])])),
  .classDef «Struct__sr_base»,
  .defn «__sr_struct_text»,
  .defn «__sr_struct_texts»,
  .classDef «Record»,
  .classDef «Span»,
  .expr (.assign "s" (.new "Span" [(.int 3), (.int 10)])),
  .expr (.pOut [(.send (.var "s") "width" [])]),
  .expr (.pOut [(.send (.send (.var "s") "stretch" [(.int 5)]) "high" []), (.send (.var "s") "width" [])]),
  .expr (.puts [(.call "__sr_struct_texts" [(.send (.var "s") "tagged" [(.str "span")])])]),
  .expr (.pOut [(.var "s"), (.opCall .eq (.var "s") (.new "Span" [(.int 3), (.int 15)])), (.send (.var "s") "to_h" [])]),
  .expr (.pOut [(.send (.var "s") "sum" [])])]

end SpinelSem.FromRuby.SpanRecord

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SpanRecord.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_names()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_names» (call : Callee) : RubyM Value := do
  arrLit []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_names_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_names».body = Struct__sr_base.«__sr_names» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_names», Struct__sr_base.«__sr_names», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_labels()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_labels» (call : Callee) : RubyM Value := do
  arrLit []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_labels_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_labels».body = Struct__sr_base.«__sr_labels» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_labels», Struct__sr_base.«__sr_labels», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_slot(k)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_slot» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_slot_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_slot».body = Struct__sr_base.«__sr_slot» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_slot», Struct__sr_base.«__sr_slot», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_all()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_all» (call : Callee) : RubyM Value := do
  arrLit []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_all_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_all».body = Struct__sr_base.«__sr_all» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_all», Struct__sr_base.«__sr_all», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_get(i)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_get» (call : Callee) : RubyM Value := do
  var "i"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_get_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_get».body = Struct__sr_base.«__sr_get» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_get», Struct__sr_base.«__sr_get», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_put(i, v)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_put» (call : Callee) : RubyM Value := do
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_put_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_put».body = Struct__sr_base.«__sr_put» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_put», Struct__sr_base.«__sr_put», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Struct__sr_base` の `def __sr_fill(v)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_fill» (call : Callee) : RubyM Value := do
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_fill_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_fill».body = Struct__sr_base.«__sr_fill» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_fill», Struct__sr_base.«__sr_fill», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def initialize(*v)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«initialize» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← dispatch call (← var "v") "size" []) (← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "size" [])).truthy then (do
      raiseCM "ArgumentError" (← strLit "struct size differs")
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_fill" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«initialize_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«initialize».body = Struct__sr_base.«initialize» call := by
  simp only [SpanRecord.Struct__sr_base.«initialize», Struct__sr_base.«initialize», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def size()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«size» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_names" []) "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«size_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«size».body = Struct__sr_base.«size» call := by
  simp only [SpanRecord.Struct__sr_base.«size», Struct__sr_base.«size», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def each()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:each without a block on a Struct" []
    )
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "size" [])) (do
    let _ ← yieldM [← dispatch call (← selfVal) "__sr_get" [← var "i"]]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«each_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«each».body = Struct__sr_base.«each» call := by
  simp only [SpanRecord.Struct__sr_base.«each», Struct__sr_base.«each», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def to_h()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«to_h» (call : Callee) : RubyM Value := do
  let _ ← assign "h" (← hashLit [.nil])
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "size" [])) (do
    let _ ← if (← blockGivenM).truthy then (do
        let _ ← assign "r" (← yieldM [← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "[]" [← var "i"], ← dispatch call (← selfVal) "__sr_get" [← var "i"]])
        let _ ← if (← isAM "Array" (← var "r")).truthy then (do
            pure .nil
          ) else (do
            raiseCM "TypeError" (← interp [← strLit "wrong element type ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "r"], ← strLit " (expected array)"])
          )
        let _ ← if (← notM (← binopM call .eq (← dispatch call (← var "r") "size" []) (← lit 2))).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "element has wrong array length (expected 2, was ", ← dispatch call (← var "r") "size" [], ← strLit ")"])
          ) else (do
            pure .nil
          )
        dispatch call (← var "h") "[]=" [← dispatch call (← var "r") "[]" [← lit 0], ← dispatch call (← var "r") "[]" [← lit 1]]
      ) else (do
        dispatch call (← var "h") "[]=" [← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "[]" [← var "i"], ← dispatch call (← selfVal) "__sr_get" [← var "i"]]
      )
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«to_h_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«to_h».body = Struct__sr_base.«to_h» call := by
  simp only [SpanRecord.Struct__sr_base.«to_h», Struct__sr_base.«to_h», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def ==(o)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«==» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call .nil "%conv" [← strLit "%same", ← selfVal, ← var "o"]).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  andM (do binopM call .eq (← dispatch call .nil "%conv" [← strLit "%class", ← var "o"]) (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal])) (do binopM call .eq (← dispatch call (← selfVal) "__sr_all" []) (← dispatch call (← var "o") "__sr_all" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«==_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«==».body = Struct__sr_base.«==» call := by
  simp only [SpanRecord.Struct__sr_base.«==», Struct__sr_base.«==», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def eql?(o)` を翻訳した Lean のコード。 -/
def Struct__sr_base.«eql?» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call .nil "%conv" [← strLit "%same", ← selfVal, ← var "o"]).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  andM (do binopM call .eq (← dispatch call .nil "%conv" [← strLit "%class", ← var "o"]) (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal])) (do dispatch call (← dispatch call (← selfVal) "__sr_all" []) "eql?" [← dispatch call (← var "o") "__sr_all" []])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«eql?_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«eql?».body = Struct__sr_base.«eql?» call := by
  simp only [SpanRecord.Struct__sr_base.«eql?», Struct__sr_base.«eql?», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def hash()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«hash» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%hash", ← arrLit [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "to_s" [], ← dispatch call (← selfVal) "__sr_all" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«hash_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«hash».body = Struct__sr_base.«hash» call := by
  simp only [SpanRecord.Struct__sr_base.«hash», Struct__sr_base.«hash», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def inspect()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«inspect» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_inspect" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«inspect_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«inspect».body = Struct__sr_base.«inspect» call := by
  simp only [SpanRecord.Struct__sr_base.«inspect», Struct__sr_base.«inspect», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def __sr_title()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_title» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← strLit "#<struct ", ← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "to_s" []]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_title_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_title».body = Struct__sr_base.«__sr_title» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_title», Struct__sr_base.«__sr_title», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def __sr_inspect()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_inspect» (call : Callee) : RubyM Value := do
  let _ ← if (← sendBlock call (← dispatch call (← constM "$__sr_showing") "[]" [← lit 0]) "any?" [] (blockM ["x"] ["x"] (do
    dispatch call .nil "%conv" [← strLit "%same", ← var "x", ← selfVal]
  ))).truthy then (do
      let _ ← if (← dispatch call (← dispatch call (← selfVal) "__sr_title" []) "start_with?" [← strLit "#<struct "]).truthy then (do
          returnM (← dispatch call (← binop .add (← dispatch call (← selfVal) "__sr_title" []) (← strLit ":...>")) "%str_new" [])
        ) else (do
          pure .nil
        )
      dispatch call .nil "%oom:a Struct without a name in itself" []
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← dispatch call (← constM "$__sr_showing") "[]" [← lit 0]) "<<" [← selfVal]
  ensureM (do
    dispatch call (← selfVal) "__sr_fields" []
  ) (do
    dispatch call (← dispatch call (← constM "$__sr_showing") "[]" [← lit 0]) "pop" []
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_inspect_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_inspect».body = Struct__sr_base.«__sr_inspect» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_inspect», Struct__sr_base.«__sr_inspect», denote_unfold] <;> rfl

/-- `class Struct__sr_base` の `def __sr_fields()` を翻訳した Lean のコード。 -/
def Struct__sr_base.«__sr_fields» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← selfVal) "__sr_title" [])
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← dispatch call (← selfVal) "__sr_names" []) "size" [])) (do
    let _ ← assign "s" (← binop .add (← var "s") (← (if (← binop .gt (← var "i") (← lit 0)).truthy then (do strLit ", ") else (do strLit " "))))
    let _ ← assign "t" (← dispatch call (← dispatch call (← selfVal) "__sr_get" [← var "i"]) "inspect" [])
    let _ ← if (← isAM "String" (← var "t")).truthy then (do
        pure .nil
      ) else (do
        dispatch call .nil "%oom:inspect that does not return a String" []
      )
    let _ ← assign "s" (← dispatch call (← binop .add (← var "s") (← binop .add (← binop .add (← dispatch call (← dispatch call (← selfVal) "__sr_labels" []) "[]" [← var "i"]) (← strLit "=")) (← var "t"))) "%str_new" [])
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  dispatch call (← binop .add (← var "s") (← strLit ">")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Struct__sr_base.«__sr_fields_eq» (call : Callee) : denote call SpanRecord.Struct__sr_base.«__sr_fields».body = Struct__sr_base.«__sr_fields» call := by
  simp only [SpanRecord.Struct__sr_base.«__sr_fields», Struct__sr_base.«__sr_fields», denote_unfold] <;> rfl

/-- `def __sr_struct_text(o)` を翻訳した Lean のコード（引数はローカル変数 `o`）。 -/
def «__sr_struct_text» (call : Callee) : RubyM Value := do
  if (← isAM "Struct__sr_base" (← var "o")).truthy then
    dispatch call (← var "o") "__sr_inspect" []
  else
    var "o"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_struct_text_eq» (call : Callee) : denote call SpanRecord.«__sr_struct_text».body = «__sr_struct_text» call := by
  simp only [SpanRecord.«__sr_struct_text», «__sr_struct_text», denote_unfold] <;> rfl

/-- `def __sr_struct_texts(o)` を翻訳した Lean のコード（引数はローカル変数 `o`）。 -/
def «__sr_struct_texts» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "o")).truthy then
    sendBlock call (← dispatch call (← var "o") "flatten" []) "map" [] (blockM ["v"] ["v"] (do
      call "__sr_struct_text" [← var "v"]
    ))
  else
    call "__sr_struct_text" [← var "o"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_struct_texts_eq» (call : Callee) : denote call SpanRecord.«__sr_struct_texts».body = «__sr_struct_texts» call := by
  simp only [SpanRecord.«__sr_struct_texts», «__sr_struct_texts», denote_unfold] <;> rfl

/-- `class Record` の `def tagged(name)` を翻訳した Lean のコード。 -/
def Record.«tagged» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_struct_text" [← var "name"], ← strLit ": ", ← dispatch call (← selfVal) "to_a" []]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Record.«tagged_eq» (call : Callee) : denote call SpanRecord.Record.«tagged».body = Record.«tagged» call := by
  simp only [SpanRecord.Record.«tagged», Record.«tagged», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Span` の `def __sr_names()` を翻訳した Lean のコード。 -/
def Span.«__sr_names» (call : Callee) : RubyM Value := do
  arrLit [← symLit "low", ← symLit "high"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_names_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_names».body = Span.«__sr_names» call := by
  simp only [SpanRecord.Span.«__sr_names», Span.«__sr_names», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Span` の `def __sr_labels()` を翻訳した Lean のコード。 -/
def Span.«__sr_labels» (call : Callee) : RubyM Value := do
  arrLit [← strLit "low", ← strLit "high"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_labels_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_labels».body = Span.«__sr_labels» call := by
  simp only [SpanRecord.Span.«__sr_labels», Span.«__sr_labels», denote_unfold] <;> rfl

/-- `class Span` の `def __sr_slot(k)` を翻訳した Lean のコード。 -/
def Span.«__sr_slot» (call : Callee) : RubyM Value := do
  if (← binopM call .eq (← var "k") (← symLit "low")).truthy then
    lit 0
  else
    if (← binopM call .eq (← var "k") (← symLit "high")).truthy then
      lit 1
    else
      pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_slot_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_slot».body = Span.«__sr_slot» call := by
  simp only [SpanRecord.Span.«__sr_slot», Span.«__sr_slot», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Span` の `def __sr_all()` を翻訳した Lean のコード。 -/
def Span.«__sr_all» (call : Callee) : RubyM Value := do
  arrLit [← ivar "@low", ← ivar "@high"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_all_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_all».body = Span.«__sr_all» call := by
  simp only [SpanRecord.Span.«__sr_all», Span.«__sr_all», denote_unfold] <;> rfl

/-- `class Span` の `def __sr_get(i)` を翻訳した Lean のコード。 -/
def Span.«__sr_get» (call : Callee) : RubyM Value := do
  if (← binopM call .eq (← var "i") (← lit 0)).truthy then
    ivar "@low"
  else
    ivar "@high"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_get_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_get».body = Span.«__sr_get» call := by
  simp only [SpanRecord.Span.«__sr_get», Span.«__sr_get», denote_unfold] <;> rfl

/-- `class Span` の `def __sr_put(i, v)` を翻訳した Lean のコード。 -/
def Span.«__sr_put» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← var "i") (← lit 0)).truthy then (do
      ivarSet "@low" (← var "v")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "i") (← lit 1)).truthy then (do
      ivarSet "@high" (← var "v")
    ) else (do
      pure .nil
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_put_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_put».body = Span.«__sr_put» call := by
  simp only [SpanRecord.Span.«__sr_put», Span.«__sr_put», denote_unfold] <;> rfl

/-- `class Span` の `def __sr_fill(v)` を翻訳した Lean のコード。 -/
def Span.«__sr_fill» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@low" (← dispatch call (← var "v") "[]" [← lit 0])
  let _ ← ivarSet "@high" (← dispatch call (← var "v") "[]" [← lit 1])
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«__sr_fill_eq» (call : Callee) : denote call SpanRecord.Span.«__sr_fill».body = Span.«__sr_fill» call := by
  simp only [SpanRecord.Span.«__sr_fill», Span.«__sr_fill», denote_unfold] <;> rfl

/-- `class Span` の `def width()` を翻訳した Lean のコード。 -/
def Span.«width» (call : Callee) : RubyM Value := do
  binop .sub (← dispatch call (← selfVal) "high" []) (← dispatch call (← selfVal) "low" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«width_eq» (call : Callee) : denote call SpanRecord.Span.«width».body = Span.«width» call := by
  simp only [SpanRecord.Span.«width», Span.«width», denote_unfold] <;> rfl

/-- `class Span` の `def stretch(n)` を翻訳した Lean のコード。 -/
def Span.«stretch» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "high=" [← binop .add (← dispatch call (← selfVal) "high" []) (← var "n")]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Span.«stretch_eq» (call : Callee) : denote call SpanRecord.Span.«stretch».body = Span.«stretch» call := by
  simp only [SpanRecord.Span.«stretch», Span.«stretch», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SpanRecord.Code
