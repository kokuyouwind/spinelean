-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/anonymous_span.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.AnonymousSpan

open SpinelSem

/-- `Class__sr_3 = Struct.new(:low, :high)` -/
def «Class__sr_3» : ClassDef where
  name := "Class__sr_3"
  members := []
  struct := some ["low", "high"]

/-- `def ordered(a, b)` -/
def «ordered» : MethodDef where
  name := "ordered"
  params := ["a", "b"]
  body := (.seq (.assign "span" (.send .nil "%conv" [(.str "%class_const"), (.str "Class__sr_3")])) (.ite (.binop .lt (.var "a") (.var "b")) (.new "Class__sr_3" [(.var "a"), (.var "b")]) (.new "Class__sr_3" [(.var "b"), (.var "a")])))

/-- `def width(a, b)` -/
def «width» : MethodDef where
  name := "width"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.call "ordered" [(.var "a"), (.var "b")])) (.binop .sub (.send (.var "s") "high" []) (.send (.var "s") "low" [])))

/-- `class Class__sr_4` の `def area()` -/
def Class__sr_4.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.send .self "w" []) (.send .self "h" []))

/-- `Class__sr_4 = Struct.new(:w, :h)` -/
def «Class__sr_4» : ClassDef where
  name := "Class__sr_4"
  members := [.defn Class__sr_4.«area»]
  struct := some ["w", "h"]

/-- `tests/programs/anonymous_span.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.constSet "EDGES" (.send .nil "%conv" [(.str "%freeze_q"), (.arr [(.sym "low"), (.sym "high")])])),
  .classDef «Class__sr_3»,
  .defn «ordered»,
  .defn «width»,
  .expr (.seq (.assign "__sr_5" (.call "width" [(.int 3), (.int 10)])) (.seq (.puts [(.sendBlock (.send (.send (.send (.send (.send (.var "__sr_5") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))]) (.var "__sr_5"))),
  .expr (.seq (.assign "__sr_6" (.call "width" [(.int 10), (.int 3)])) (.seq (.puts [(.sendBlock (.send (.send (.send (.send (.send (.var "__sr_6") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))]) (.var "__sr_6"))),
  .expr (.seq (.assign "__sr_7" (.call "width" [(.int (-4)), (.int 4)])) (.seq (.puts [(.sendBlock (.send (.send (.send (.send (.send (.var "__sr_7") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))]) (.var "__sr_7"))),
  .expr (.seq (.assign "__sr_8" (.call "ordered" [(.int 5), (.int 2)])) (.seq (.puts [(.sendBlock (.send (.send (.send (.send (.send (.var "__sr_8") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))]) (.var "__sr_8"))),
  .expr (.puts [(.interp [(.seq (.assign "__sr_2" (.call "ordered" [(.int 1), (.int 2)])) (.ite (.isA (.var "__sr_2") "String") (.var "__sr_2") (.sendBlock (.send (.send (.send (.send (.send (.var "__sr_2") "to_s" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))))])]),
  .classDef «Class__sr_4»,
  .expr (.assign "size" (.send .nil "%conv" [(.str "%class_const"), (.str "Class__sr_4")])),
  .expr (.seq (.assign "__sr_9" (.send (.new "Class__sr_4" [(.int 3), (.int 4)]) "area" [])) (.seq (.assign "__sr_10" (.ite (.andOp (.isA (.assign "__sr_1" (.send (.var "size") "name" [])) "String") (.send (.var "__sr_1") "start_with?" [(.str "Class__sr_")])) .nil (.var "__sr_1"))) (.seq (.assign "__sr_11" (.new "Class__sr_4" [(.int 3), (.int 4)])) (.seq (.puts [(.sendBlock (.send (.send (.send (.send (.send (.var "__sr_9") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" [])), (.sendBlock (.send (.send (.send (.send (.send (.var "__sr_10") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" [])), (.sendBlock (.send (.send (.send (.send (.send (.var "__sr_11") "inspect" []) "gsub" [(.str "#<struct Class__sr_3 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_3>"), (.str "#<struct >")]) "gsub" [(.str "#<struct Class__sr_4 "), (.str "#<struct ")]) "gsub" [(.str "#<struct Class__sr_4>"), (.str "#<struct >")]) "gsub" [(.str "Class__sr_")] [] [] (.send .nil "%oom:the name of an anonymous class" []))]) (.arr [(.var "__sr_9"), (.var "__sr_10"), (.var "__sr_11")])))))]

end SpinelSem.FromRuby.AnonymousSpan

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.AnonymousSpan.Code

open SpinelSem

/-- `def ordered(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «ordered» (call : Callee) : RubyM Value := do
  let _ ← assign "span" (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Class__sr_3"])
  if (← binop .lt (← var "a") (← var "b")).truthy then
    newObj call "Class__sr_3" [← var "a", ← var "b"]
  else
    newObj call "Class__sr_3" [← var "b", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «ordered_eq» (call : Callee) : denote call AnonymousSpan.«ordered».body = «ordered» call := by
  simp only [AnonymousSpan.«ordered», «ordered», denote_unfold] <;> rfl

/-- `def width(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «width» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← call "ordered" [← var "a", ← var "b"])
  binop .sub (← dispatch call (← var "s") "high" []) (← dispatch call (← var "s") "low" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «width_eq» (call : Callee) : denote call AnonymousSpan.«width».body = «width» call := by
  simp only [AnonymousSpan.«width», «width», denote_unfold] <;> rfl

/-- `class Class__sr_4` の `def area()` を翻訳した Lean のコード。 -/
def Class__sr_4.«area» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "w" []) (← dispatch call (← selfVal) "h" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Class__sr_4.«area_eq» (call : Callee) : denote call AnonymousSpan.Class__sr_4.«area».body = Class__sr_4.«area» call := by
  simp only [AnonymousSpan.Class__sr_4.«area», Class__sr_4.«area», denote_unfold] <;> rfl

end SpinelSem.FromRuby.AnonymousSpan.Code
