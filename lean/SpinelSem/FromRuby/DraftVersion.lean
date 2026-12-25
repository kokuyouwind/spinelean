-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/draft_version.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.DraftVersion

open SpinelSem

/-- `def __sr_clone(x, freeze)` -/
def «__sr_clone» : MethodDef where
  name := "__sr_clone"
  params := ["x", "freeze"]
  body := (.seq (.ite (.orOp (.orOp (.isA (.var "freeze") "NilClass") (.binop .eq (.var "freeze") (.bool true))) (.binop .eq (.var "freeze") (.bool false))) .nil (.raiseC "ArgumentError" (.interp [(.str "unexpected value for freeze: "), (.send .nil "%conv" [(.str "%class"), (.var "freeze")])]))) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.seq (.ite (.binop .eq (.var "freeze") (.bool false)) (.raiseC "ArgumentError" (.interp [(.str "can't unfreeze "), (.send .nil "%conv" [(.str "%class"), (.var "x")])])) .nil) (.ret (.var "x"))) .nil) (.seq (.ite (.andOp (.isA (.var "x") "Hash") (.notOp (.andOp (.isA (.send (.var "x") "default" []) "NilClass") (.isA (.send (.var "x") "default_proc" []) "NilClass")))) (.send .nil "%oom:clone of a Hash with a default value" []) .nil) (.seq (.assign "copy" (.ite (.isA (.var "x") "Hash") (.send (.hash [.nil]) "merge" [(.var "x")]) (.send (.var "x") "dup" []))) (.seq (.ite (.orOp (.var "freeze") (.andOp (.isA (.var "freeze") "NilClass") (.send .nil "%conv" [(.str "%frozen?"), (.var "x")]))) (.send .nil "%conv" [(.str "%freeze_q"), (.var "copy")]) .nil) (.var "copy"))))))

/-- `def __sr_clone_of(x, f)` -/
def «__sr_clone_of» : MethodDef where
  name := "__sr_clone_of"
  params := ["x", "f"]
  body := (.seq (.ite (.isA (.var "x") "Draft") (.ret (.send (.var "x") "__sr_own_clone" [(.var "f")])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "f") "NilClass") (.binop .eq (.var "f") (.bool true))) (.binop .eq (.var "f") (.bool false))) .nil (.raiseC "ArgumentError" (.interp [(.str "unexpected value for freeze: "), (.send .nil "%conv" [(.str "%class"), (.var "f")])]))) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.seq (.ite (.binop .eq (.var "f") (.bool false)) (.raiseC "ArgumentError" (.interp [(.str "can't unfreeze "), (.send .nil "%conv" [(.str "%class"), (.var "x")])])) .nil) (.ret (.var "x"))) .nil) (.ite (.isA (.var "f") "NilClass") (.call "__sr_clone" [(.var "x"), .nil]) (.call "__sr_clone" [(.var "x"), (.var "f")])))))

/-- `class Draft` の `def __sr_iv_title(v)` -/
def Draft.«__sr_iv_title» : MethodDef where
  name := "__sr_iv_title"
  params := ["v"]
  body := (.ivarSet "@title" (.var "v"))

/-- `class Draft` の `def __sr_iv_note(v)` -/
def Draft.«__sr_iv_note» : MethodDef where
  name := "__sr_iv_note"
  params := ["v"]
  body := (.ivarSet "@note" (.var "v"))

/-- `class Draft` の `def __sr_copy_clone(f)` -/
def Draft.«__sr_copy_clone» : MethodDef where
  name := "__sr_copy_clone"
  params := ["f"]
  body := (.seq (.ite (.orOp (.orOp (.isA (.var "f") "NilClass") (.binop .eq (.var "f") (.bool true))) (.binop .eq (.var "f") (.bool false))) .nil (.raiseC "ArgumentError" (.interp [(.str "unexpected value for freeze: "), (.send .nil "%conv" [(.str "%class"), (.var "f")])]))) (.seq (.assign "t" (.send (.send .nil "%conv" [(.str "%class"), .self]) "__sr_allocate" [])) (.seq (.send (.var "t") "__sr_iv_title" [(.ivar "@title")]) (.seq (.send (.var "t") "__sr_iv_note" [(.ivar "@note")]) (.seq (.ite (.orOp (.binop .eq (.var "f") (.bool true)) (.andOp (.isA (.var "f") "NilClass") (.send .nil "%conv" [(.str "%frozen?"), .self]))) (.send .nil "%conv" [(.str "%freeze_q"), (.var "t")]) .nil) (.var "t"))))))

/-- `class Draft` の `def initialize(title, note)` -/
def Draft.«initialize» : MethodDef where
  name := "initialize"
  params := ["title", "note"]
  body := (.ite (.send (.const "$__sr_bare") "[]" [(.int 0)]) .nil (.seq (.ivarSet "@title" (.var "title")) (.ivarSet "@note" (.var "note"))))

/-- `class Draft` の `def __sr_own_clone(freeze = nil)` -/
def Draft.«__sr_own_clone» : MethodDef where
  name := "__sr_own_clone"
  params := ["freeze"]
  body := (.seq (.assign "copy" (.new "Draft" [(.ivar "@title"), .nil])) (.seq (.ite (.var "freeze") (.send .nil "%conv" [(.str "%freeze_q"), (.var "copy")]) .nil) (.var "copy")))
  defaults := [.nil]

/-- `class Draft` の `def self.__sr_make()` -/
def Draft.«self.__sr_make» : MethodDef where
  name := "__sr_make"
  params := []
  body := (.seq (.send (.const "$__sr_bare") "[]=" [(.int 0), (.bool true)]) (.seq (.assign "__sr_1" (.new "Draft" [.nil, .nil])) (.seq (.send (.const "$__sr_bare") "[]=" [(.int 0), (.bool false)]) (.var "__sr_1"))))

/-- `class Draft` の `def self.__sr_allocate()` -/
def Draft.«self.__sr_allocate» : MethodDef where
  name := "__sr_allocate"
  params := []
  body := (.call "Draft.__sr_make" [])

/-- `class Draft` -/
def «Draft» : ClassDef where
  name := "Draft"
  members := [.defn Draft.«__sr_iv_title», .defn Draft.«__sr_iv_note», .defn Draft.«__sr_copy_clone», .reader "title", .reader "note", .writer "note", .defn Draft.«initialize», .defn Draft.«__sr_own_clone», .writer "%frozen"]
  smethods := [Draft.«self.__sr_make», Draft.«self.__sr_allocate»]

/-- `def cloned_title(title, note)` -/
def «cloned_title» : MethodDef where
  name := "cloned_title"
  params := ["title", "note"]
  body := (.send (.call "__sr_clone_of" [(.new "Draft" [(.var "title"), (.var "note")]), .nil]) "title" [])

/-- `def cloned_note(title, note)` -/
def «cloned_note» : MethodDef where
  name := "cloned_note"
  params := ["title", "note"]
  body := (.send (.call "__sr_clone_of" [(.new "Draft" [(.var "title"), (.var "note")]), (.bool true)]) "note" [])

/-- `def reopened?(title, note)` -/
def «reopened?» : MethodDef where
  name := "reopened?"
  params := ["title", "note"]
  body := (.notOp (.send .nil "%conv" [(.str "%frozen?"), (.call "__sr_clone_of" [(.send .nil "%conv" [(.str "%freeze_q"), (.new "Draft" [(.var "title"), (.var "note")])]), .nil])]))

/-- `def sealed?(title, note)` -/
def «sealed?» : MethodDef where
  name := "sealed?"
  params := ["title", "note"]
  body := (.send .nil "%conv" [(.str "%frozen?"), (.call "__sr_clone_of" [(.new "Draft" [(.var "title"), (.var "note")]), (.bool true)])])

/-- `tests/programs/draft_version.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_clone»,
  .defn «__sr_clone_of»,
  .classDef «Draft»,
  .defn «cloned_title»,
  .defn «cloned_note»,
  .defn «reopened?»,
  .defn «sealed?»,
  .expr (.seq (.constSet "$__sr_bare" (.arr [.nil])) (.pOut [(.call "cloned_title" [(.send .nil "%conv" [(.str "%str_lit"), (.str "plan")]), (.int 3)]), (.call "cloned_note" [(.send .nil "%conv" [(.str "%str_lit"), (.str "plan")]), (.int 3)])])),
  .expr (.pOut [(.call "reopened?" [(.send .nil "%conv" [(.str "%str_lit"), (.str "plan")]), (.int 3)]), (.call "sealed?" [(.send .nil "%conv" [(.str "%str_lit"), (.str "plan")]), (.int 3)])])]

end SpinelSem.FromRuby.DraftVersion

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.DraftVersion.Code

open SpinelSem

/-- `def __sr_clone(x, freeze)` を翻訳した Lean のコード（引数はローカル変数 `x`, `freeze`）。 -/
def «__sr_clone» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "freeze")) (do binop .eq (← var "freeze") (.bool true))) (do binop .eq (← var "freeze") (.bool false))).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "unexpected value for freeze: ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "freeze"]])
    )
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      let _ ← if (← binop .eq (← var "freeze") (.bool false)).truthy then (do
          raiseCM "ArgumentError" (← interp [← strLit "can't unfreeze ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]])
        ) else (do
          pure .nil
        )
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Hash" (← var "x")) (do notM (← andM (do isAM "NilClass" (← dispatch call (← var "x") "default" [])) (do isAM "NilClass" (← dispatch call (← var "x") "default_proc" []))))).truthy then (do
      dispatch call .nil "%oom:clone of a Hash with a default value" []
    ) else (do
      pure .nil
    )
  let _ ← assign "copy" (← (if (← isAM "Hash" (← var "x")).truthy then (do dispatch call (← hashLit [.nil]) "merge" [← var "x"]) else (do dispatch call (← var "x") "dup" [])))
  let _ ← if (← orM (do var "freeze") (do andM (do isAM "NilClass" (← var "freeze")) (do dispatch call .nil "%conv" [← strLit "%frozen?", ← var "x"]))).truthy then (do
      dispatch call .nil "%conv" [← strLit "%freeze_q", ← var "copy"]
    ) else (do
      pure .nil
    )
  var "copy"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clone_eq» (call : Callee) : denote call DraftVersion.«__sr_clone».body = «__sr_clone» call := by
  simp only [DraftVersion.«__sr_clone», «__sr_clone», denote_unfold] <;> rfl

/-- `def __sr_clone_of(x, f)` を翻訳した Lean のコード（引数はローカル変数 `x`, `f`）。 -/
def «__sr_clone_of» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Draft" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "__sr_own_clone" [← var "f"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "f")) (do binop .eq (← var "f") (.bool true))) (do binop .eq (← var "f") (.bool false))).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "unexpected value for freeze: ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "f"]])
    )
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      let _ ← if (← binop .eq (← var "f") (.bool false)).truthy then (do
          raiseCM "ArgumentError" (← interp [← strLit "can't unfreeze ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]])
        ) else (do
          pure .nil
        )
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  if (← isAM "NilClass" (← var "f")).truthy then
    call "__sr_clone" [← var "x", .nil]
  else
    call "__sr_clone" [← var "x", ← var "f"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clone_of_eq» (call : Callee) : denote call DraftVersion.«__sr_clone_of».body = «__sr_clone_of» call := by
  simp only [DraftVersion.«__sr_clone_of», «__sr_clone_of», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Draft` の `def __sr_iv_title(v)` を翻訳した Lean のコード。 -/
def Draft.«__sr_iv_title» (call : Callee) : RubyM Value := do
  ivarSet "@title" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«__sr_iv_title_eq» (call : Callee) : denote call DraftVersion.Draft.«__sr_iv_title».body = Draft.«__sr_iv_title» call := by
  simp only [DraftVersion.Draft.«__sr_iv_title», Draft.«__sr_iv_title», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Draft` の `def __sr_iv_note(v)` を翻訳した Lean のコード。 -/
def Draft.«__sr_iv_note» (call : Callee) : RubyM Value := do
  ivarSet "@note" (← var "v")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«__sr_iv_note_eq» (call : Callee) : denote call DraftVersion.Draft.«__sr_iv_note».body = Draft.«__sr_iv_note» call := by
  simp only [DraftVersion.Draft.«__sr_iv_note», Draft.«__sr_iv_note», denote_unfold] <;> rfl

/-- `class Draft` の `def __sr_copy_clone(f)` を翻訳した Lean のコード。 -/
def Draft.«__sr_copy_clone» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "f")) (do binop .eq (← var "f") (.bool true))) (do binop .eq (← var "f") (.bool false))).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "unexpected value for freeze: ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "f"]])
    )
  let _ ← assign "t" (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "__sr_allocate" [])
  let _ ← dispatch call (← var "t") "__sr_iv_title" [← ivar "@title"]
  let _ ← dispatch call (← var "t") "__sr_iv_note" [← ivar "@note"]
  let _ ← if (← orM (do binop .eq (← var "f") (.bool true)) (do andM (do isAM "NilClass" (← var "f")) (do dispatch call .nil "%conv" [← strLit "%frozen?", ← selfVal]))).truthy then (do
      dispatch call .nil "%conv" [← strLit "%freeze_q", ← var "t"]
    ) else (do
      pure .nil
    )
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«__sr_copy_clone_eq» (call : Callee) : denote call DraftVersion.Draft.«__sr_copy_clone».body = Draft.«__sr_copy_clone» call := by
  simp only [DraftVersion.Draft.«__sr_copy_clone», Draft.«__sr_copy_clone», denote_unfold] <;> rfl

/-- `class Draft` の `def initialize(title, note)` を翻訳した Lean のコード。 -/
def Draft.«initialize» (call : Callee) : RubyM Value := do
  if (← dispatch call (← constM "$__sr_bare") "[]" [← lit 0]).truthy then
    pure .nil
  else
    let _ ← ivarSet "@title" (← var "title")
    ivarSet "@note" (← var "note")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«initialize_eq» (call : Callee) : denote call DraftVersion.Draft.«initialize».body = Draft.«initialize» call := by
  simp only [DraftVersion.Draft.«initialize», Draft.«initialize», denote_unfold] <;> rfl

/-- `class Draft` の `def __sr_own_clone(freeze = nil)` を翻訳した Lean のコード。 -/
def Draft.«__sr_own_clone» (call : Callee) : RubyM Value := do
  let _ ← assign "copy" (← newObj call "Draft" [← ivar "@title", .nil])
  let _ ← if (← var "freeze").truthy then (do
      dispatch call .nil "%conv" [← strLit "%freeze_q", ← var "copy"]
    ) else (do
      pure .nil
    )
  var "copy"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«__sr_own_clone_eq» (call : Callee) : denote call DraftVersion.Draft.«__sr_own_clone».body = Draft.«__sr_own_clone» call := by
  simp only [DraftVersion.Draft.«__sr_own_clone», Draft.«__sr_own_clone», denote_unfold] <;> rfl

/-- `class Draft` の `def self.__sr_make()` を翻訳した Lean のコード。 -/
def Draft.«self.__sr_make» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← constM "$__sr_bare") "[]=" [← lit 0, (.bool true)]
  let _ ← assign "__sr_1" (← newObj call "Draft" [.nil, .nil])
  let _ ← dispatch call (← constM "$__sr_bare") "[]=" [← lit 0, (.bool false)]
  var "__sr_1"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«self.__sr_make_eq» (call : Callee) : denote call DraftVersion.Draft.«self.__sr_make».body = Draft.«self.__sr_make» call := by
  simp only [DraftVersion.Draft.«self.__sr_make», Draft.«self.__sr_make», denote_unfold] <;> rfl

/-- `class Draft` の `def self.__sr_allocate()` を翻訳した Lean のコード。 -/
def Draft.«self.__sr_allocate» (call : Callee) : RubyM Value := do
  call "Draft.__sr_make" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Draft.«self.__sr_allocate_eq» (call : Callee) : denote call DraftVersion.Draft.«self.__sr_allocate».body = Draft.«self.__sr_allocate» call := by
  simp only [DraftVersion.Draft.«self.__sr_allocate», Draft.«self.__sr_allocate», denote_unfold] <;> rfl

/-- `def cloned_title(title, note)` を翻訳した Lean のコード（引数はローカル変数 `title`, `note`）。 -/
def «cloned_title» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_clone_of" [← newObj call "Draft" [← var "title", ← var "note"], .nil]) "title" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cloned_title_eq» (call : Callee) : denote call DraftVersion.«cloned_title».body = «cloned_title» call := by
  simp only [DraftVersion.«cloned_title», «cloned_title», denote_unfold] <;> rfl

/-- `def cloned_note(title, note)` を翻訳した Lean のコード（引数はローカル変数 `title`, `note`）。 -/
def «cloned_note» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_clone_of" [← newObj call "Draft" [← var "title", ← var "note"], (.bool true)]) "note" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cloned_note_eq» (call : Callee) : denote call DraftVersion.«cloned_note».body = «cloned_note» call := by
  simp only [DraftVersion.«cloned_note», «cloned_note», denote_unfold] <;> rfl

/-- `def reopened?(title, note)` を翻訳した Lean のコード（引数はローカル変数 `title`, `note`）。 -/
def «reopened?» (call : Callee) : RubyM Value := do
  notM (← dispatch call .nil "%conv" [← strLit "%frozen?", ← call "__sr_clone_of" [← dispatch call .nil "%conv" [← strLit "%freeze_q", ← newObj call "Draft" [← var "title", ← var "note"]], .nil]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «reopened?_eq» (call : Callee) : denote call DraftVersion.«reopened?».body = «reopened?» call := by
  simp only [DraftVersion.«reopened?», «reopened?», denote_unfold] <;> rfl

/-- `def sealed?(title, note)` を翻訳した Lean のコード（引数はローカル変数 `title`, `note`）。 -/
def «sealed?» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%frozen?", ← call "__sr_clone_of" [← newObj call "Draft" [← var "title", ← var "note"], (.bool true)]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sealed?_eq» (call : Callee) : denote call DraftVersion.«sealed?».body = «sealed?» call := by
  simp only [DraftVersion.«sealed?», «sealed?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.DraftVersion.Code
