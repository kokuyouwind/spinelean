-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/label_frames.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LabelFrames

open SpinelSem

/-- `def __sr_clamp(x, a, b)` -/
def «__sr_clamp» : MethodDef where
  name := "__sr_clamp"
  params := ["x", "a", "b"]
  body := (.seq (.ite (.andOp (.andOp (.isA (.var "x") "String") (.orOp (.isA (.var "a") "NilClass") (.isA (.var "a") "String"))) (.orOp (.isA (.var "b") "NilClass") (.isA (.var "b") "String"))) .nil (.ret (.send (.var "x") "clamp" [(.var "a"), (.var "b")]))) (.call "__sr_clamp_text" [(.var "x"), (.var "a"), (.var "b")]))

/-- `def __sr_clamp_text(x, a, b)` -/
def «__sr_clamp_text» : MethodDef where
  name := "__sr_clamp_text"
  params := ["x", "a", "b"]
  body := (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "a") "NilClass")) (.notOp (.isA (.var "b") "NilClass"))) (.binop .gt (.var "a") (.var "b"))) (.raiseC "ArgumentError" (.str "min argument must be less than or equal to max argument")) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "a") "NilClass")) (.binop .lt (.var "x") (.var "a"))) (.ret (.var "a")) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "b") "NilClass")) (.binop .gt (.var "x") (.var "b"))) (.ret (.var "b")) .nil) (.var "x"))))

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def __sr_split_limit(x, n)` -/
def «__sr_split_limit» : MethodDef where
  name := "__sr_split_limit"
  params := ["x", "n"]
  body := (.seq (.orOp (.andOp (.isA (.var "x") "String") (.isA (.var "n") "Integer")) (.send .nil "%oom:split with a limit" [])) (.ite (.andOp (.binop .eq (.var "n") (.int 1)) (.notOp (.send (.var "x") "empty?" []))) (.arr [(.call "__sr_dup_of" [(.var "x")])]) (.seq (.assign "y" (.send (.var "x") "%fresh" [(.str "sub"), (.send (.str "\\A[\\t\\n\\v\\f\\r ]+") "%regexp" [(.int 0)]), (.str "")])) (.ite (.send (.var "y") "empty?" []) (.ite (.orOp (.send (.var "x") "empty?" []) (.binop .eq (.var "n") (.int 0))) (.arr []) (.arr [(.str "")])) (.send (.var "y") "%fresh" [(.str "split"), (.send (.str "[\\t\\n\\v\\f\\r ]+") "%regexp" [(.int 0)]), (.var "n")])))))

/-- `def shelf(name)` -/
def «shelf» : MethodDef where
  name := "shelf"
  params := ["name"]
  body := (.call "__sr_clamp" [(.var "name"), (.sym "b"), (.sym "y")])

/-- `def shelved?(name)` -/
def «shelved?» : MethodDef where
  name := "shelved?"
  params := ["name"]
  body := (.send (.var "name") "between?" [(.sym "b"), (.sym "y")])

/-- `def fields(line, count)` -/
def «fields» : MethodDef where
  name := "fields"
  params := ["line", "count"]
  body := (.call "__sr_split_limit" [(.var "line"), (.var "count")])

/-- `def stamp(frame, at, text)` -/
def «stamp» : MethodDef where
  name := "stamp"
  params := ["frame", "at", "text"]
  body := (.seq (.send (.var "frame") "[]=" [(.var "at"), (.send (.var "text") "length" []), (.var "text")]) (.var "frame"))

/-- `tests/programs/label_frames.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_clamp»,
  .defn «__sr_clamp_text»,
  .defn «__sr_dup_of»,
  .defn «__sr_split_limit»,
  .defn «shelf»,
  .defn «shelved?»,
  .defn «fields»,
  .defn «stamp»,
  .expr (.pOut [(.call "shelf" [(.sym "a")]), (.call "shelf" [(.sym "cat")]), (.call "shelf" [(.sym "zoo")]), (.call "shelved?" [(.sym "cat")])]),
  .expr (.pOut [(.call "fields" [(.send .nil "%conv" [(.str "%str_lit"), (.str " red  green blue ")]), (.int 2)])]),
  .expr (.assign "f" (.send (.str "....") "b" [])),
  .expr (.pOut [(.call "stamp" [(.var "f"), (.int 1), (.send .nil "%conv" [(.str "%str_lit"), (.str "ab")])]), (.call "stamp" [(.var "f"), (.int (-1)), (.send (.send .nil "%conv" [(.str "%bytes"), (.int 255)]) "b" [])])]),
  .expr (.pOut [(.send (.var "f") "slice!" [(.int 1), (.int 2)]), (.var "f")]),
  .expr (.rescue (.call "shelved?" [(.int 3)]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.call "stamp" [(.send .nil "%conv" [(.str "%freeze"), (.send (.str "ab") "%str_new" [])]), (.int 0), (.send .nil "%conv" [(.str "%str_lit"), (.str "c")])]) [{ classes := ["FrozenError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.LabelFrames

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LabelFrames.Code

open SpinelSem

/-- `def __sr_clamp(x, a, b)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`, `b`）。 -/
def «__sr_clamp» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do isAM "String" (← var "x")) (do orM (do isAM "NilClass" (← var "a")) (do isAM "String" (← var "a")))) (do orM (do isAM "NilClass" (← var "b")) (do isAM "String" (← var "b")))).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← var "x") "clamp" [← var "a", ← var "b"])
    )
  call "__sr_clamp_text" [← var "x", ← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clamp_eq» (call : Callee) : denote call LabelFrames.«__sr_clamp».body = «__sr_clamp» call := by
  simp only [LabelFrames.«__sr_clamp», «__sr_clamp», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __sr_clamp_text(x, a, b)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`, `b`）。 -/
def «__sr_clamp_text» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "a"))) (do notM (← isAM "NilClass" (← var "b")))) (do binop .gt (← var "a") (← var "b"))).truthy then (do
      raiseCM "ArgumentError" (← strLit "min argument must be less than or equal to max argument")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "a"))) (do binop .lt (← var "x") (← var "a"))).truthy then (do
      returnM (← var "a")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "b"))) (do binop .gt (← var "x") (← var "b"))).truthy then (do
      returnM (← var "b")
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clamp_text_eq» (call : Callee) : denote call LabelFrames.«__sr_clamp_text».body = «__sr_clamp_text» call := by
  simp only [LabelFrames.«__sr_clamp_text», «__sr_clamp_text», denote_unfold] <;> rfl

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call LabelFrames.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [LabelFrames.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def __sr_split_limit(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «__sr_split_limit» (call : Callee) : RubyM Value := do
  let _ ← orM (do andM (do isAM "String" (← var "x")) (do isAM "Integer" (← var "n"))) (do dispatch call .nil "%oom:split with a limit" [])
  if (← andM (do binop .eq (← var "n") (← lit 1)) (do notM (← dispatch call (← var "x") "empty?" []))).truthy then
    arrLit [← call "__sr_dup_of" [← var "x"]]
  else
    let _ ← assign "y" (← dispatch call (← var "x") "%fresh" [← strLit "sub", ← dispatch call (← strLit "\\A[\\t\\n\\v\\f\\r ]+") "%regexp" [← lit 0], ← strLit ""])
    if (← dispatch call (← var "y") "empty?" []).truthy then
      if (← orM (do dispatch call (← var "x") "empty?" []) (do binop .eq (← var "n") (← lit 0))).truthy then
        arrLit []
      else
        arrLit [← strLit ""]
    else
      dispatch call (← var "y") "%fresh" [← strLit "split", ← dispatch call (← strLit "[\\t\\n\\v\\f\\r ]+") "%regexp" [← lit 0], ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_split_limit_eq» (call : Callee) : denote call LabelFrames.«__sr_split_limit».body = «__sr_split_limit» call := by
  simp only [LabelFrames.«__sr_split_limit», «__sr_split_limit», denote_unfold] <;> rfl

/-- `def shelf(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «shelf» (call : Callee) : RubyM Value := do
  call "__sr_clamp" [← var "name", ← symLit "b", ← symLit "y"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shelf_eq» (call : Callee) : denote call LabelFrames.«shelf».body = «shelf» call := by
  simp only [LabelFrames.«shelf», «shelf», denote_unfold] <;> rfl

/-- `def shelved?(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «shelved?» (call : Callee) : RubyM Value := do
  dispatch call (← var "name") "between?" [← symLit "b", ← symLit "y"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «shelved?_eq» (call : Callee) : denote call LabelFrames.«shelved?».body = «shelved?» call := by
  simp only [LabelFrames.«shelved?», «shelved?», denote_unfold] <;> rfl

/-- `def fields(line, count)` を翻訳した Lean のコード（引数はローカル変数 `line`, `count`）。 -/
def «fields» (call : Callee) : RubyM Value := do
  call "__sr_split_limit" [← var "line", ← var "count"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «fields_eq» (call : Callee) : denote call LabelFrames.«fields».body = «fields» call := by
  simp only [LabelFrames.«fields», «fields», denote_unfold] <;> rfl

/-- `def stamp(frame, at, text)` を翻訳した Lean のコード（引数はローカル変数 `frame`, `at`, `text`）。 -/
def «stamp» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "frame") "[]=" [← var "at", ← dispatch call (← var "text") "length" [], ← var "text"]
  var "frame"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «stamp_eq» (call : Callee) : denote call LabelFrames.«stamp».body = «stamp» call := by
  simp only [LabelFrames.«stamp», «stamp», denote_unfold] <;> rfl

end SpinelSem.FromRuby.LabelFrames.Code
