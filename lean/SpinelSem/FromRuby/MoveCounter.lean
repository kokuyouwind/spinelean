-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/move_counter.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MoveCounter

open SpinelSem

/-- `class Counter` の `def initialize(n)` -/
def Counter.«initialize» : MethodDef where
  name := "initialize"
  params := ["n"]
  body := (.ivarSet "@n" (.var "n"))

/-- `class Counter` の `def up(k)` -/
def Counter.«up» : MethodDef where
  name := "up"
  params := ["k"]
  body := (.binop .add (.ivar "@n") (.var "k"))

/-- `class Counter` の `def down(k)` -/
def Counter.«down» : MethodDef where
  name := "down"
  params := ["k"]
  body := (.binop .sub (.ivar "@n") (.var "k"))

/-- `class Counter` -/
def «Counter» : ClassDef where
  name := "Counter"
  members := [.defn Counter.«initialize», .defn Counter.«up», .defn Counter.«down»]

/-- `def move(counter, way, k)` -/
def «move» : MethodDef where
  name := "move"
  params := ["counter", "way", "k"]
  body := (.seq (.assign "__sr_1" (.var "counter")) (.seq (.assign "__sr_2" (.var "way")) (.seq (.assign "__sr_3" (.ite (.isA (.var "__sr_2") "Symbol") (.send (.var "__sr_2") "to_s" []) (.ite (.isA (.var "__sr_2") "String") (.var "__sr_2") .nil))) (.ite (.binop .eq (.var "__sr_3") (.str "up")) (.send (.var "__sr_1") "up" [(.var "k")]) (.ite (.binop .eq (.var "__sr_3") (.str "down")) (.send (.var "__sr_1") "down" [(.var "k")]) (.send (.var "__sr_1") "send" [(.var "__sr_2"), (.var "k")]))))))

/-- `tests/programs/move_counter.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Counter»,
  .defn «move»,
  .expr (.assign "c" (.new "Counter" [(.int 10)])),
  .expr (.sendBlock (.arr [(.sym "up"), (.sym "down")]) "each" [] ["way"] ["way"] (.pOut [(.call "move" [(.var "c"), (.var "way"), (.int 3)])])),
  .expr (.pOut [(.call "move" [(.var "c"), (.str "up"), (.int 5)])])]

end SpinelSem.FromRuby.MoveCounter

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MoveCounter.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Counter` の `def initialize(n)` を翻訳した Lean のコード。 -/
def Counter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@n" (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«initialize_eq» (call : Callee) : denote call MoveCounter.Counter.«initialize».body = Counter.«initialize» call := by
  simp only [MoveCounter.Counter.«initialize», Counter.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def up(k)` を翻訳した Lean のコード。 -/
def Counter.«up» (call : Callee) : RubyM Value := do
  binop .add (← ivar "@n") (← var "k")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«up_eq» (call : Callee) : denote call MoveCounter.Counter.«up».body = Counter.«up» call := by
  simp only [MoveCounter.Counter.«up», Counter.«up», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Counter` の `def down(k)` を翻訳した Lean のコード。 -/
def Counter.«down» (call : Callee) : RubyM Value := do
  binop .sub (← ivar "@n") (← var "k")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Counter.«down_eq» (call : Callee) : denote call MoveCounter.Counter.«down».body = Counter.«down» call := by
  simp only [MoveCounter.Counter.«down», Counter.«down», denote_unfold] <;> rfl

/-- `def move(counter, way, k)` を翻訳した Lean のコード（引数はローカル変数 `counter`, `way`, `k`）。 -/
def «move» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← var "counter")
  let _ ← assign "__sr_2" (← var "way")
  let _ ← assign "__sr_3" (← (if (← isAM "Symbol" (← var "__sr_2")).truthy then (do dispatch call (← var "__sr_2") "to_s" []) else (do (if (← isAM "String" (← var "__sr_2")).truthy then (do var "__sr_2") else (do pure .nil)))))
  if (← binop .eq (← var "__sr_3") (← strLit "up")).truthy then
    dispatch call (← var "__sr_1") "up" [← var "k"]
  else
    if (← binop .eq (← var "__sr_3") (← strLit "down")).truthy then
      dispatch call (← var "__sr_1") "down" [← var "k"]
    else
      dispatch call (← var "__sr_1") "send" [← var "__sr_2", ← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «move_eq» (call : Callee) : denote call MoveCounter.«move».body = «move» call := by
  simp only [MoveCounter.«move», «move», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MoveCounter.Code
