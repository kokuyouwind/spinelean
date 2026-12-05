-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/group_tally_enum.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.GroupTallyEnum

open SpinelSem

/-- `def batch_groups(xs, k)` -/
def «batch_groups» : MethodDef where
  name := "batch_groups"
  params := ["xs", "k"]
  body := (.seq (.assign "i" (.int 0)) (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.binop .div (.binop .sub (.var "i") (.int 1)) (.var "k")))))

/-- `def group_logged(xs)` -/
def «group_logged» : MethodDef where
  name := "group_logged"
  params := ["xs"]
  body := (.seq (.assign "seen" (.arr [])) (.seq (.assign "g" (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.seq (.send (.var "seen") "<<" [(.var "x")]) (.binop .mod (.var "x") (.int 2))))) (.arr [(.var "g"), (.var "seen")])))

/-- `def range_tally(lo, hi)` -/
def «range_tally» : MethodDef where
  name := "range_tally"
  params := ["lo", "hi"]
  body := (.send (.range (.var "lo") (.var "hi") false) "tally" [])

/-- `def range_group_count(lo, hi)` -/
def «range_group_count» : MethodDef where
  name := "range_group_count"
  params := ["lo", "hi"]
  body := (.seq (.assign "calls" (.int 0)) (.seq (.assign "g" (.sendBlock (.range (.var "lo") (.var "hi") true) "group_by" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .mod (.var "x") (.int 2))))) (.arr [(.var "g"), (.var "calls")])))

/-- `def hash_group_by_value(h)` -/
def «hash_group_by_value» : MethodDef where
  name := "hash_group_by_value"
  params := ["h"]
  body := (.sendBlock (.var "h") "group_by" [] ["k", "v"] ["k", "v"] (.var "v"))

/-- `class Trio` の `def initialize(a, b, c)` -/
def Trio.«initialize» : MethodDef where
  name := "initialize"
  params := ["a", "b", "c"]
  body := (.seq (.ivarSet "@a" (.var "a")) (.seq (.ivarSet "@b" (.var "b")) (.ivarSet "@c" (.var "c"))))

/-- `class Trio` の `def each()` -/
def Trio.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@a")]) (.seq (.yield [(.ivar "@b")]) (.yield [(.ivar "@c")])))

/-- `class Trio` -/
def «Trio» : ClassDef where
  name := "Trio"
  members := [.defn Trio.«initialize», .defn Trio.«each»]
  includes := ["Enumerable"]

/-- `def trio_tally(t)` -/
def «trio_tally» : MethodDef where
  name := "trio_tally"
  params := ["t"]
  body := (.send (.var "t") "tally" [])

/-- `def trio_group_count(t)` -/
def «trio_group_count» : MethodDef where
  name := "trio_group_count"
  params := ["t"]
  body := (.seq (.assign "calls" (.int 0)) (.seq (.assign "g" (.sendBlock (.var "t") "group_by" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .mod (.var "x") (.int 2))))) (.arr [(.var "g"), (.var "calls")])))

/-- `tests/programs/group_tally_enum.rb` のプログラム全体。 -/
def program : Program := [
  .defn «batch_groups»,
  .defn «group_logged»,
  .defn «range_tally»,
  .defn «range_group_count»,
  .defn «hash_group_by_value»,
  .classDef «Trio»,
  .defn «trio_tally»,
  .defn «trio_group_count»,
  .expr (.pOut [(.call "batch_groups" [(.arr [(.int 5), (.int 6), (.int 7), (.int 8), (.int 9)]), (.int 2)])]),
  .expr (.pOut [(.call "batch_groups" [(.arr []), (.int 3)])]),
  .expr (.pOut [(.call "batch_groups" [(.arr [(.int 1), (.int 1), (.int 1)]), (.int 1)])]),
  .expr (.pOut [(.call "group_logged" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5)])])]),
  .expr (.pOut [(.call "group_logged" [(.arr [])])]),
  .expr (.pOut [(.call "range_tally" [(.int 3), (.int 6)])]),
  .expr (.pOut [(.call "range_tally" [(.int 5), (.int 4)])]),
  .expr (.pOut [(.call "range_group_count" [(.int 4), (.int 10)])]),
  .expr (.pOut [(.call "range_group_count" [(.int 3), (.int 3)])]),
  .expr (.pOut [(.call "hash_group_by_value" [(.hash [.nil, (.int 1), (.str "a"), (.int 2), (.str "b"), (.int 3), (.str "a")])])]),
  .expr (.pOut [(.call "trio_tally" [(.new "Trio" [(.int 2), (.int 1), (.int 2)])])]),
  .expr (.pOut [(.call "trio_tally" [(.new "Trio" [(.float 15 (-1)), (.neg (.float 0 (-1))), (.float 0 (-1))])])]),
  .expr (.pOut [(.call "trio_group_count" [(.new "Trio" [(.int 3), (.int 5), (.int 4)])])]),
  .expr (.pOut [(.call "trio_group_count" [(.new "Trio" [(.int (-1)), (.int 0), (.int 2)])])])]

end SpinelSem.FromRuby.GroupTallyEnum

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.GroupTallyEnum.Code

open SpinelSem

/-- `def batch_groups(xs, k)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `k`）。 -/
def «batch_groups» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    binop .div (← binop .sub (← var "i") (← lit 1)) (← var "k")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «batch_groups_eq» (call : Callee) : denote call GroupTallyEnum.«batch_groups».body = «batch_groups» call := by
  simp only [GroupTallyEnum.«batch_groups», «batch_groups», denote_unfold] <;> rfl

/-- `def group_logged(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «group_logged» (call : Callee) : RubyM Value := do
  let _ ← assign "seen" (← arrLit [])
  let _ ← assign "g" (← sendBlock call (← var "xs") "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "seen") "<<" [← var "x"]
    binop .mod (← var "x") (← lit 2)
  )))
  arrLit [← var "g", ← var "seen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_logged_eq» (call : Callee) : denote call GroupTallyEnum.«group_logged».body = «group_logged» call := by
  simp only [GroupTallyEnum.«group_logged», «group_logged», denote_unfold] <;> rfl

/-- `def range_tally(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_tally» (call : Callee) : RubyM Value := do
  dispatch call (← rangeM false (← var "lo") (← var "hi")) "tally" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_tally_eq» (call : Callee) : denote call GroupTallyEnum.«range_tally».body = «range_tally» call := by
  simp only [GroupTallyEnum.«range_tally», «range_tally», denote_unfold] <;> rfl

/-- `def range_group_count(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_group_count» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  let _ ← assign "g" (← sendBlock call (← rangeM true (← var "lo") (← var "hi")) "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
    binop .mod (← var "x") (← lit 2)
  )))
  arrLit [← var "g", ← var "calls"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_group_count_eq» (call : Callee) : denote call GroupTallyEnum.«range_group_count».body = «range_group_count» call := by
  simp only [GroupTallyEnum.«range_group_count», «range_group_count», denote_unfold] <;> rfl

/-- `def hash_group_by_value(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_group_by_value» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "group_by" [] (blockM ["k", "v"] ["k", "v"] (do
    var "v"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_group_by_value_eq» (call : Callee) : denote call GroupTallyEnum.«hash_group_by_value».body = «hash_group_by_value» call := by
  simp only [GroupTallyEnum.«hash_group_by_value», «hash_group_by_value», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Trio` の `def initialize(a, b, c)` を翻訳した Lean のコード。 -/
def Trio.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@a" (← var "a")
  let _ ← ivarSet "@b" (← var "b")
  ivarSet "@c" (← var "c")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«initialize_eq» (call : Callee) : denote call GroupTallyEnum.Trio.«initialize».body = Trio.«initialize» call := by
  simp only [GroupTallyEnum.Trio.«initialize», Trio.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Trio` の `def each()` を翻訳した Lean のコード。 -/
def Trio.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@a"]
  let _ ← yieldM [← ivar "@b"]
  yieldM [← ivar "@c"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«each_eq» (call : Callee) : denote call GroupTallyEnum.Trio.«each».body = Trio.«each» call := by
  simp only [GroupTallyEnum.Trio.«each», Trio.«each», denote_unfold] <;> rfl

/-- `def trio_tally(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «trio_tally» (call : Callee) : RubyM Value := do
  dispatch call (← var "t") "tally" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «trio_tally_eq» (call : Callee) : denote call GroupTallyEnum.«trio_tally».body = «trio_tally» call := by
  simp only [GroupTallyEnum.«trio_tally», «trio_tally», denote_unfold] <;> rfl

/-- `def trio_group_count(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «trio_group_count» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  let _ ← assign "g" (← sendBlock call (← var "t") "group_by" [] (blockM ["x"] ["x"] (do
    let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
    binop .mod (← var "x") (← lit 2)
  )))
  arrLit [← var "g", ← var "calls"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «trio_group_count_eq» (call : Callee) : denote call GroupTallyEnum.«trio_group_count».body = «trio_group_count» call := by
  simp only [GroupTallyEnum.«trio_group_count», «trio_group_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.GroupTallyEnum.Code
