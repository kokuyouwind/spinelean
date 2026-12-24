-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/range_ends_each.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RangeEndsEach

open SpinelSem

/-- `class Range__sr_walk` の `def initialize(r)` -/
def Range__sr_walk.«initialize» : MethodDef where
  name := "initialize"
  params := ["r"]
  body := (.ivarSet "@r" (.var "r"))

/-- `class Range__sr_walk` の `def __sr_range()` -/
def Range__sr_walk.«__sr_range» : MethodDef where
  name := "__sr_range"
  params := []
  body := (.ivar "@r")

/-- `class Range__sr_walk` の `def each()` -/
def Range__sr_walk.«each» : MethodDef where
  name := "each"
  params := []
  body := (.ite (.send .nil "%conv" [(.str "%same"), (.send (.const "$__sr_walk") "[]" [(.int 0)]), (.int 0)]) (.seq (.sendBlock (.ivar "@r") "each" [] ["x"] ["x"] (.yield [(.var "x")])) (.ivar "@r")) (.ite (.send .nil "%conv" [(.str "%same"), (.send (.const "$__sr_walk") "[]" [(.int 0)]), (.int 1)]) (.seq (.yield [(.send (.ivar "@r") "first" [])]) (.seq (.yield [(.send (.ivar "@r") "last" [])]) (.ivar "@r"))) .nil))

/-- `class Range__sr_walk` -/
def «Range__sr_walk» : ClassDef where
  name := "Range__sr_walk"
  members := [.defn Range__sr_walk.«initialize», .defn Range__sr_walk.«__sr_range», .defn Range__sr_walk.«each», .writer "%frozen"]
  includes := ["Enumerable"]

/-- `def __sr_walk(r)` -/
def «__sr_walk» : MethodDef where
  name := "__sr_walk"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Range") (.new "Range__sr_walk" [(.var "r")]) (.var "r"))

/-- `def __sr_walk_sum(r, v, f)` -/
def «__sr_walk_sum» : MethodDef where
  name := "__sr_walk_sum"
  params := ["r", "v", "f"]
  body := (.seq (.ite (.orOp (.notOp (.isA (.var "r") "Range")) (.andOp (.andOp (.andOp (.isA (.var "f") "NilClass") (.isA (.send (.var "r") "begin" []) "Integer")) (.isA (.send (.var "r") "end" []) "Integer")) (.notOp (.isA (.var "v") "Float")))) (.ret (.ite (.isA (.var "f") "NilClass") (.send (.var "r") "sum" [(.var "v")]) (.sendBlock (.var "r") "sum" [(.var "v")] ["x"] ["x"] (.send (.var "f") "call" [(.var "x")])))) .nil) (.seq (.assign "on" (.isA (.var "v") "Float")) (.seq (.assign "c" (.float 0 (-1))) (.seq (.sendBlock (.call "__sr_walk" [(.var "r")]) "each" [] ["x"] ["x", "t"] (.seq (.ite (.isA (.var "f") "NilClass") .nil (.assign "x" (.send (.var "f") "call" [(.var "x")]))) (.seq (.ite (.andOp (.isA (.var "x") "Float") (.isA (.var "v") "Integer")) (.seq (.assign "v" (.send (.var "v") "to_f" [])) (.assign "on" (.bool true))) .nil) (.seq (.ite (.andOp (.var "on") (.orOp (.isA (.var "x") "Float") (.isA (.var "x") "Integer"))) (.seq (.assign "x" (.send (.var "x") "to_f" [])) (.seq (.ite (.andOp (.send (.var "v") "finite?" []) (.send (.var "x") "finite?" [])) .nil (.send .nil "%oom:sum of a value that is not finite" [])) (.seq (.assign "t" (.opCall .add (.var "v") (.var "x"))) (.seq (.assign "c" (.opCall .add (.var "c") (.ite (.opCall .ge (.send (.var "v") "abs" []) (.send (.var "x") "abs" [])) (.opCall .add (.opCall .sub (.var "v") (.var "t")) (.var "x")) (.opCall .add (.opCall .sub (.var "x") (.var "t")) (.var "v"))))) (.assign "v" (.var "t")))))) (.seq (.ite (.andOp (.var "on") (.isA (.var "x") "Rational")) (.send .nil "%oom:sum of a Float and a Rational" []) .nil) (.seq (.assign "v" (.opCall .add (.var "v") (.var "x"))) (.assign "on" (.bool false))))) .nil)))) (.ite (.var "on") (.opCall .add (.var "v") (.var "c")) (.var "v"))))))

/-- `def __sr_walk_to_a(r, f)` -/
def «__sr_walk_to_a» : MethodDef where
  name := "__sr_walk_to_a"
  params := ["r", "f"]
  body := (.seq (.ite (.andOp (.isA (.var "r") "Range") (.isA (.send (.var "r") "end" []) "NilClass")) (.raiseC "RangeError" (.str "cannot convert endless range to an array")) .nil) (.call "__sr_walk" [(.var "r")]))

/-- `def __sr_Range_width_r0(__sr_self)` -/
def «__sr_Range_width_r0» : MethodDef where
  name := "__sr_Range_width_r0"
  params := ["__sr_self"]
  body := (.opCall .sub (.send (.var "__sr_self") "end" []) (.send (.var "__sr_self") "begin" []))

/-- `def __sr_Range_width(__sr_self)` -/
def «__sr_Range_width» : MethodDef where
  name := "__sr_Range_width"
  params := ["__sr_self"]
  body := (.opCall .add (.opCall .sub (.send (.var "__sr_self") "end" []) (.send (.var "__sr_self") "begin" [])) (.int 1))

/-- `tests/programs/range_ends_each.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_walk" (.arr [.nil])) (.send (.const "$__sr_walk") "[]=" [(.int 0), (.int 0)])),
  .classDef «Range__sr_walk»,
  .defn «__sr_walk»,
  .defn «__sr_walk_sum»,
  .defn «__sr_walk_to_a»,
  .defn «__sr_Range_width_r0»,
  .expr (.puts [(.call "__sr_walk_sum" [(.range (.int 1) (.int 3) false), (.int 0), .nil])]),
  .expr (.puts [(.call "__sr_Range_width_r0" [(.range (.int 2) (.int 9) false)])]),
  .defn «__sr_Range_width»,
  .expr (.send (.const "$__sr_walk") "[]=" [(.int 0), (.int 1)]),
  .expr (.assign "ends" (.int 0)),
  .expr (.sendBlock (.call "__sr_walk" [(.range (.int 2) (.int 9) false)]) "each" [] ["x"] ["x"] (.assign "ends" (.opCall .add (.var "ends") (.var "x")))),
  .expr (.puts [(.var "ends")]),
  .expr (.puts [(.call "__sr_Range_width" [(.range (.int 2) (.int 9) false)])]),
  .expr (.pOut [(.send (.call "__sr_walk_to_a" [(.range (.int 2) (.int 9) false), (.bool false)]) "to_a" [])])]

end SpinelSem.FromRuby.RangeEndsEach

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RangeEndsEach.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Range__sr_walk` の `def initialize(r)` を翻訳した Lean のコード。 -/
def Range__sr_walk.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@r" (← var "r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_walk.«initialize_eq» (call : Callee) : denote call RangeEndsEach.Range__sr_walk.«initialize».body = Range__sr_walk.«initialize» call := by
  simp only [RangeEndsEach.Range__sr_walk.«initialize», Range__sr_walk.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_walk` の `def __sr_range()` を翻訳した Lean のコード。 -/
def Range__sr_walk.«__sr_range» (call : Callee) : RubyM Value := do
  ivar "@r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_walk.«__sr_range_eq» (call : Callee) : denote call RangeEndsEach.Range__sr_walk.«__sr_range».body = Range__sr_walk.«__sr_range» call := by
  simp only [RangeEndsEach.Range__sr_walk.«__sr_range», Range__sr_walk.«__sr_range», denote_unfold] <;> rfl

/-- `class Range__sr_walk` の `def each()` を翻訳した Lean のコード。 -/
def Range__sr_walk.«each» (call : Callee) : RubyM Value := do
  if (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← constM "$__sr_walk") "[]" [← lit 0], ← lit 0]).truthy then
    let _ ← sendBlock call (← ivar "@r") "each" [] (blockM ["x"] ["x"] (do
      yieldM [← var "x"]
    ))
    ivar "@r"
  else
    if (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← constM "$__sr_walk") "[]" [← lit 0], ← lit 1]).truthy then
      let _ ← yieldM [← dispatch call (← ivar "@r") "first" []]
      let _ ← yieldM [← dispatch call (← ivar "@r") "last" []]
      ivar "@r"
    else
      pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_walk.«each_eq» (call : Callee) : denote call RangeEndsEach.Range__sr_walk.«each».body = Range__sr_walk.«each» call := by
  simp only [RangeEndsEach.Range__sr_walk.«each», Range__sr_walk.«each», denote_unfold] <;> rfl

/-- `def __sr_walk(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_walk» (call : Callee) : RubyM Value := do
  if (← isAM "Range" (← var "r")).truthy then
    newObj call "Range__sr_walk" [← var "r"]
  else
    var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_walk_eq» (call : Callee) : denote call RangeEndsEach.«__sr_walk».body = «__sr_walk» call := by
  simp only [RangeEndsEach.«__sr_walk», «__sr_walk», denote_unfold] <;> rfl

/-- `def __sr_walk_sum(r, v, f)` を翻訳した Lean のコード（引数はローカル変数 `r`, `v`, `f`）。 -/
def «__sr_walk_sum» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do notM (← isAM "Range" (← var "r"))) (do andM (do andM (do andM (do isAM "NilClass" (← var "f")) (do isAM "Integer" (← dispatch call (← var "r") "begin" []))) (do isAM "Integer" (← dispatch call (← var "r") "end" []))) (do notM (← isAM "Float" (← var "v"))))).truthy then (do
      returnM (← (if (← isAM "NilClass" (← var "f")).truthy then (do dispatch call (← var "r") "sum" [← var "v"]) else (do sendBlock call (← var "r") "sum" [← var "v"] (blockM ["x"] ["x"] (do
        dispatch call (← var "f") "call" [← var "x"]
      )))))
    ) else (do
      pure .nil
    )
  let _ ← assign "on" (← isAM "Float" (← var "v"))
  let _ ← assign "c" (← floatLitM 0 (-1))
  let _ ← sendBlock call (← call "__sr_walk" [← var "r"]) "each" [] (blockM ["x"] ["x", "t"] (do
    let _ ← if (← isAM "NilClass" (← var "f")).truthy then (do
        pure .nil
      ) else (do
        assign "x" (← dispatch call (← var "f") "call" [← var "x"])
      )
    let _ ← if (← andM (do isAM "Float" (← var "x")) (do isAM "Integer" (← var "v"))).truthy then (do
        let _ ← assign "v" (← dispatch call (← var "v") "to_f" [])
        assign "on" (.bool true)
      ) else (do
        pure .nil
      )
    let _ ← if (← andM (do var "on") (do orM (do isAM "Float" (← var "x")) (do isAM "Integer" (← var "x")))).truthy then (do
        let _ ← assign "x" (← dispatch call (← var "x") "to_f" [])
        let _ ← if (← andM (do dispatch call (← var "v") "finite?" []) (do dispatch call (← var "x") "finite?" [])).truthy then (do
            pure .nil
          ) else (do
            dispatch call .nil "%oom:sum of a value that is not finite" []
          )
        let _ ← assign "t" (← binopM call .add (← var "v") (← var "x"))
        let _ ← assign "c" (← binopM call .add (← var "c") (← (if (← binopM call .ge (← dispatch call (← var "v") "abs" []) (← dispatch call (← var "x") "abs" [])).truthy then (do binopM call .add (← binopM call .sub (← var "v") (← var "t")) (← var "x")) else (do binopM call .add (← binopM call .sub (← var "x") (← var "t")) (← var "v")))))
        assign "v" (← var "t")
      ) else (do
        let _ ← if (← andM (do var "on") (do isAM "Rational" (← var "x"))).truthy then (do
            dispatch call .nil "%oom:sum of a Float and a Rational" []
          ) else (do
            pure .nil
          )
        let _ ← assign "v" (← binopM call .add (← var "v") (← var "x"))
        assign "on" (.bool false)
      )
    pure .nil
  ))
  if (← var "on").truthy then
    binopM call .add (← var "v") (← var "c")
  else
    var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_walk_sum_eq» (call : Callee) : denote call RangeEndsEach.«__sr_walk_sum».body = «__sr_walk_sum» call := by
  simp only [RangeEndsEach.«__sr_walk_sum», «__sr_walk_sum», denote_unfold] <;> rfl

/-- `def __sr_walk_to_a(r, f)` を翻訳した Lean のコード（引数はローカル変数 `r`, `f`）。 -/
def «__sr_walk_to_a» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do isAM "Range" (← var "r")) (do isAM "NilClass" (← dispatch call (← var "r") "end" []))).truthy then (do
      raiseCM "RangeError" (← strLit "cannot convert endless range to an array")
    ) else (do
      pure .nil
    )
  call "__sr_walk" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_walk_to_a_eq» (call : Callee) : denote call RangeEndsEach.«__sr_walk_to_a».body = «__sr_walk_to_a» call := by
  simp only [RangeEndsEach.«__sr_walk_to_a», «__sr_walk_to_a», denote_unfold] <;> rfl

/-- `def __sr_Range_width_r0(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Range_width_r0» (call : Callee) : RubyM Value := do
  binopM call .sub (← dispatch call (← var "__sr_self") "end" []) (← dispatch call (← var "__sr_self") "begin" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Range_width_r0_eq» (call : Callee) : denote call RangeEndsEach.«__sr_Range_width_r0».body = «__sr_Range_width_r0» call := by
  simp only [RangeEndsEach.«__sr_Range_width_r0», «__sr_Range_width_r0», denote_unfold] <;> rfl

/-- `def __sr_Range_width(__sr_self)` を翻訳した Lean のコード（引数はローカル変数 `__sr_self`）。 -/
def «__sr_Range_width» (call : Callee) : RubyM Value := do
  binopM call .add (← binopM call .sub (← dispatch call (← var "__sr_self") "end" []) (← dispatch call (← var "__sr_self") "begin" [])) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_Range_width_eq» (call : Callee) : denote call RangeEndsEach.«__sr_Range_width».body = «__sr_Range_width» call := by
  simp only [RangeEndsEach.«__sr_Range_width», «__sr_Range_width», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RangeEndsEach.Code
