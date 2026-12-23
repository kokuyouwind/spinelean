-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/point_memo.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PointMemo

open SpinelSem

/-- `class Point` の `def initialize(x, y)` -/
def Point.«initialize» : MethodDef where
  name := "initialize"
  params := ["x", "y"]
  body := (.seq (.ivarSet "@x" (.var "x")) (.ivarSet "@y" (.var "y")))

/-- `class Point` の `def eql?(other)` -/
def Point.«eql?» : MethodDef where
  name := "eql?"
  params := ["other"]
  body := (.andOp (.binop .eq (.ivar "@x") (.send (.var "other") "x" [])) (.binop .eq (.ivar "@y") (.send (.var "other") "y" [])))

/-- `class Point` の `def hash()` -/
def Point.«hash» : MethodDef where
  name := "hash"
  params := []
  body := (.send .nil "%conv" [(.str "%hash"), (.arr [(.ivar "@x"), (.ivar "@y")])])

/-- `class Point` -/
def «Point» : ClassDef where
  name := "Point"
  members := [.reader "x", .reader "y", .defn Point.«initialize», .defn Point.«eql?», .defn Point.«hash», .writer "%frozen"]

/-- `def remember(memo, x, y, v)` -/
def «remember» : MethodDef where
  name := "remember"
  params := ["memo", "x", "y", "v"]
  body := (.seq (.send (.var "memo") "store" [(.new "Point" [(.var "x"), (.var "y")]), (.var "v")]) (.send (.var "memo") "[]" [(.new "Point" [(.var "x"), (.var "y")])]))

/-- `tests/programs/point_memo.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Point»,
  .defn «remember»,
  .expr (.assign "memo" (.hash [.nil])),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 1), (.int 2), (.str "a")])]),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 2), (.int 1), (.str "b")])]),
  .expr (.puts [(.call "remember" [(.var "memo"), (.int 1), (.int 2), (.str "c")])]),
  .expr (.puts [(.send (.var "memo") "size" [])])]

end SpinelSem.FromRuby.PointMemo

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PointMemo.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Point` の `def initialize(x, y)` を翻訳した Lean のコード。 -/
def Point.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@x" (← var "x")
  ivarSet "@y" (← var "y")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Point.«initialize_eq» (call : Callee) : denote call PointMemo.Point.«initialize».body = Point.«initialize» call := by
  simp only [PointMemo.Point.«initialize», Point.«initialize», denote_unfold] <;> rfl

/-- `class Point` の `def eql?(other)` を翻訳した Lean のコード。 -/
def Point.«eql?» (call : Callee) : RubyM Value := do
  andM (do binop .eq (← ivar "@x") (← dispatch call (← var "other") "x" [])) (do binop .eq (← ivar "@y") (← dispatch call (← var "other") "y" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Point.«eql?_eq» (call : Callee) : denote call PointMemo.Point.«eql?».body = Point.«eql?» call := by
  simp only [PointMemo.Point.«eql?», Point.«eql?», denote_unfold] <;> rfl

/-- `class Point` の `def hash()` を翻訳した Lean のコード。 -/
def Point.«hash» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%hash", ← arrLit [← ivar "@x", ← ivar "@y"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Point.«hash_eq» (call : Callee) : denote call PointMemo.Point.«hash».body = Point.«hash» call := by
  simp only [PointMemo.Point.«hash», Point.«hash», denote_unfold] <;> rfl

/-- `def remember(memo, x, y, v)` を翻訳した Lean のコード（引数はローカル変数 `memo`, `x`, `y`, `v`）。 -/
def «remember» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "memo") "store" [← newObj call "Point" [← var "x", ← var "y"], ← var "v"]
  dispatch call (← var "memo") "[]" [← newObj call "Point" [← var "x", ← var "y"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «remember_eq» (call : Callee) : denote call PointMemo.«remember».body = «remember» call := by
  simp only [PointMemo.«remember», «remember», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PointMemo.Code
