-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/output_port.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.OutputPort

open SpinelSem

/-- `class IO` の `def __sr_library()` -/
def IO.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class IO` の `def initialize(out)` -/
def IO.«initialize» : MethodDef where
  name := "initialize"
  params := ["out"]
  body := (.seq (.ivarSet "@out" (.var "out")) (.ivarSet "@sync" (.notOp (.var "out"))))

/-- `class IO` の `def write(*xs)` -/
def IO.«write» : MethodDef where
  name := "write"
  params := []
  body := (.seq (.assign "ss" (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.send (.interp [(.var "x")]) "%str_new" []))) (.seq (.ite (.ivar "@out") (.sendBlock (.var "ss") "each" [] ["s"] ["s"] (.printOut [(.var "s")])) .nil) (.sendBlock (.var "ss") "sum" [] ["s"] ["s"] (.send (.var "s") "bytesize" []))))
  rest := some "xs"

/-- `class IO` の `def __sr_op_shl(x)` -/
def IO.«__sr_op_shl» : MethodDef where
  name := "__sr_op_shl"
  params := ["x"]
  body := (.seq (.send .self "write" [(.var "x")]) .self)

/-- `class IO` の `def putc(x)` -/
def IO.«putc» : MethodDef where
  name := "putc"
  params := ["x"]
  body := (.seq (.send .self "write" [(.call "Port__sr.char" [(.var "x")])]) (.var "x"))

/-- `class IO` の `def __sr_op_eq(other)` -/
def IO.«__sr_op_eq» : MethodDef where
  name := "__sr_op_eq"
  params := ["other"]
  body := (.andOp (.isA (.var "other") "IO") (.send (.binop .sub (.send (.var "other") "fileno" []) (.send .self "fileno" [])) "zero?" []))

/-- `class IO` の `def fileno()` -/
def IO.«fileno» : MethodDef where
  name := "fileno"
  params := []
  body := (.ite (.ivar "@out") (.int 1) (.int 2))

/-- `class IO` の `def to_i()` -/
def IO.«to_i» : MethodDef where
  name := "to_i"
  params := []
  body := (.send .self "fileno" [])

/-- `class IO` の `def inspect()` -/
def IO.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.ite (.ivar "@out") (.str "#<IO:<STDOUT>>") (.str "#<IO:<STDERR>>"))

/-- `class IO` の `def each(*xs)` -/
def IO.«each» : MethodDef where
  name := "each"
  params := []
  body := (.send .nil "%oom:IO#each" [])
  rest := some "xs"

/-- `class IO` -/
def «IO» : ClassDef where
  name := "IO"
  members := [.defn IO.«__sr_library», .defn IO.«initialize», .defn IO.«write», .defn IO.«__sr_op_shl», .defn IO.«putc», .defn IO.«__sr_op_eq», .defn IO.«fileno», .defn IO.«to_i», .defn IO.«inspect», .defn IO.«each», .writer "%frozen"]

/-- `def __sr_shl(r, a)` -/
def «__sr_shl» : MethodDef where
  name := "__sr_shl"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "IO") (.send (.var "r") "__sr_op_shl" [(.var "a")]) (.send (.var "r") "<<" [(.var "a")]))

/-- `class Port__sr_text` の `def initialize()` -/
def Port__sr_text.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@text" (.send (.str "") "%str_new" []))

/-- `class Port__sr_text` の `def write(*xs)` -/
def Port__sr_text.«write» : MethodDef where
  name := "write"
  params := []
  body := (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.call "__sr_shl" [(.ivar "@text"), (.var "x")])) (.int 0))
  rest := some "xs"

/-- `class Port__sr_text` の `def text()` -/
def Port__sr_text.«text» : MethodDef where
  name := "text"
  params := []
  body := (.ivar "@text")

/-- `class Port__sr_text` -/
def «Port__sr_text» : ClassDef where
  name := "Port__sr_text"
  members := [.defn Port__sr_text.«initialize», .defn Port__sr_text.«write», .defn Port__sr_text.«text», .writer "%frozen"]

/-- `module Port__sr` の `def self.two(o, s, t)` -/
def Port__sr.«self.two» : MethodDef where
  name := "two"
  params := ["o", "s", "t"]
  body := (.send (.var "o") "write" [(.var "s"), (.var "t")])

/-- `module Port__sr` の `def self.line(o, s)` -/
def Port__sr.«self.line» : MethodDef where
  name := "line"
  params := ["o", "s"]
  body := (.ite (.send (.var "s") "empty?" []) (.send (.var "o") "write" [(.str "\n")]) (.ite (.send (.var "s") "end_with?" [(.str "\n")]) (.send (.var "o") "write" [(.var "s")]) (.call "Port__sr.two" [(.var "o"), (.var "s"), (.str "\n")])))

/-- `module Port__sr` の `def self.lines(o, xs)` -/
def Port__sr.«self.lines» : MethodDef where
  name := "lines"
  params := ["o", "xs"]
  body := (.seq (.ite (.send (.var "xs") "empty?" []) (.send (.var "o") "write" [(.str "\n")]) .nil) (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.call "Port__sr.item" [(.var "o"), (.var "x"), (.arr [])])))

/-- `module Port__sr` の `def self.item(o, x, outer)` -/
def Port__sr.«self.item» : MethodDef where
  name := "item"
  params := ["o", "x", "outer"]
  body := (.seq (.ite (.binop .gt (.send (.var "outer") "size" []) (.int 100)) (.send .nil "%oom:puts of a deeply nested Array" []) .nil) (.ite (.isA (.var "x") "Array") (.seq (.ite (.sendBlock (.var "outer") "any?" [] ["y"] ["y"] (.send .nil "%conv" [(.str "%same"), (.var "y"), (.var "x")])) (.ret (.call "Port__sr.line" [(.var "o"), (.str "[...]")])) .nil) (.sendBlock (.var "x") "each" [] ["y"] ["y"] (.call "Port__sr.item" [(.var "o"), (.var "y"), (.binop .add (.var "outer") (.arr [(.var "x")]))]))) (.call "Port__sr.line" [(.var "o"), (.send (.interp [(.var "x")]) "%str_new" [])])))

/-- `module Port__sr` の `def self.char(x)` -/
def Port__sr.«self.char» : MethodDef where
  name := "char"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "String") (.ret (.orOp (.send (.var "x") "[]" [(.int 0)]) (.str ""))) .nil) (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.orOp (.isA (.var "x") "TrueClass") (.isA (.var "x") "FalseClass")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.var "x"), (.str " into Integer")])) .nil) (.seq (.ite (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) .nil (.send .nil "%oom:putc of this value" [])) (.send (.send (.send (.var "x") "to_i" []) "&" [(.int 255)]) "%fresh" [(.str "chr")])))))

/-- `module Port__sr` の `def self.give(o, x)` -/
def Port__sr.«self.give» : MethodDef where
  name := "give"
  params := ["o", "x"]
  body := (.send (.var "o") "write" [(.var "x")])

/-- `module Port__sr` の `def self.check(o, name)` -/
def Port__sr.«self.check» : MethodDef where
  name := "check"
  params := ["o", "name"]
  body := (.seq (.ite (.orOp (.isA (.var "o") "IO") (.send (.var "o") "respond_to?" [(.sym "write")])) (.ret (.var "o")) .nil) (.raiseC "TypeError" (.interp [(.var "name"), (.str " must have write method, "), (.send .nil "%conv" [(.str "%class"), (.var "o")]), (.str " given")])))

/-- `module Port__sr` の `def self.puts_on(o, xs)` -/
def Port__sr.«self.puts_on» : MethodDef where
  name := "puts_on"
  params := ["o", "xs"]
  body := (.seq (.ite (.isA (.var "o") "IO") (.seq (.call "Port__sr.lines" [(.var "o"), (.var "xs")]) (.ret .nil)) .nil) (.seq (.ite (.send (.var "xs") "empty?" []) (.ret (.send (.var "o") "puts" [])) .nil) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.send (.var "o") "puts" [(.var "x")])) .nil)))

/-- `module Port__sr` の `def self.puts_to(o, xs)` -/
def Port__sr.«self.puts_to» : MethodDef where
  name := "puts_to"
  params := ["o", "xs"]
  body := (.seq (.call "Port__sr.lines" [(.var "o"), (.var "xs")]) .nil)

/-- `module Port__sr` の `def self.print_to(o, xs)` -/
def Port__sr.«self.print_to» : MethodDef where
  name := "print_to"
  params := ["o", "xs"]
  body := (.seq (.ite (.send (.var "xs") "empty?" []) (.ret .nil) .nil) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.call "Port__sr.give" [(.var "o"), (.var "x")])) .nil))

/-- `module Port__sr` の `def self.putc_to(o, x)` -/
def Port__sr.«self.putc_to» : MethodDef where
  name := "putc_to"
  params := ["o", "x"]
  body := (.seq (.ite (.isA (.var "o") "IO") (.ret (.send (.var "o") "putc" [(.var "x")])) .nil) (.seq (.send (.var "o") "write" [(.call "Port__sr.char" [(.var "x")])]) (.var "x")))

/-- `module Port__sr` の `def self.p_to(o, xs)` -/
def Port__sr.«self.p_to» : MethodDef where
  name := "p_to"
  params := ["o", "xs"]
  body := (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.call "Port__sr.two" [(.var "o"), (.send (.var "x") "inspect" []), (.str "\n")])) (.ite (.binop .gt (.send (.var "xs") "size" []) (.int 1)) (.var "xs") (.send (.var "xs") "[]" [(.int 0)])))

/-- `module Port__sr` の `def self.show(x, o)` -/
def Port__sr.«self.show» : MethodDef where
  name := "show"
  params := ["x", "o"]
  body := (.seq (.call "Port__sr.give" [(.var "o"), (.var "x")]) .nil)

/-- `module Port__sr` の `def self.caution(o, xs)` -/
def Port__sr.«self.caution» : MethodDef where
  name := "caution"
  params := ["o", "xs"]
  body := (.seq (.ite (.send (.var "xs") "empty?" []) (.ret .nil) .nil) (.seq (.assign "b" (.new "Port__sr_text" [])) (.seq (.call "Port__sr.lines" [(.var "b"), (.var "xs")]) (.seq (.send (.var "o") "write" [(.send (.var "b") "text" [])]) .nil))))

/-- `module Port__sr` -/
def «Port__sr» : ClassDef where
  name := "Port__sr"
  members := []
  isModule := true
  smethods := [Port__sr.«self.two», Port__sr.«self.line», Port__sr.«self.lines», Port__sr.«self.item», Port__sr.«self.char», Port__sr.«self.give», Port__sr.«self.check», Port__sr.«self.puts_on», Port__sr.«self.puts_to», Port__sr.«self.print_to», Port__sr.«self.putc_to», Port__sr.«self.p_to», Port__sr.«self.show», Port__sr.«self.caution»]

/-- `class Tee` の `def initialize(port)` -/
def Tee.«initialize» : MethodDef where
  name := "initialize"
  params := ["port"]
  body := (.seq (.ivarSet "@port" (.var "port")) (.ivarSet "@log" (.arr [])))

/-- `class Tee` の `def log()` -/
def Tee.«log» : MethodDef where
  name := "log"
  params := []
  body := (.ivar "@log")

/-- `class Tee` の `def write(*xs)` -/
def Tee.«write» : MethodDef where
  name := "write"
  params := []
  body := (.seq (.call "__sr_shl" [(.ivar "@log"), (.send (.var "xs") "size" [])]) (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.send (.ivar "@port") "write" [(.var "x")])))
  rest := some "xs"

/-- `class Tee` -/
def «Tee» : ClassDef where
  name := "Tee"
  members := [.defn Tee.«initialize», .defn Tee.«log», .defn Tee.«write», .writer "%frozen"]

/-- `def report(io, total)` -/
def «report» : MethodDef where
  name := "report"
  params := ["io", "total"]
  body := (.seq (.call "Port__sr.puts_on" [(.var "io"), (.arr [(.str "total"), (.arr [(.var "total"), (.arr [.nil])])])]) (.seq (.call "__sr_shl" [(.call "__sr_shl" [(.var "io"), (.str "done")]), (.str "\n")]) (.send (.var "io") "write" [(.str "a"), (.int 1)])))

/-- `tests/programs/output_port.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «IO»,
  .defn «__sr_shl»,
  .classDef «Port__sr_text»,
  .classDef «Port__sr»,
  .expr (.seq (.constSet "$__sr_stdout" (.arr [.nil])) (.seq (.constSet "$__sr_stderr" (.arr [.nil])) (.seq (.constSet "$__sr_out" (.arr [.nil])) (.send (.const "$__sr_stdout") "[]=" [(.int 0), (.new "IO" [(.bool true)])])))),
  .expr (.send (.const "$__sr_stderr") "[]=" [(.int 0), (.new "IO" [(.bool false)])]),
  .expr (.send (.const "$__sr_out") "[]=" [(.int 0), (.send (.const "$__sr_stdout") "[]" [(.int 0)])]),
  .classDef «Tee»,
  .defn «report»,
  .expr (.call "Port__sr.p_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.arr [(.call "report" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.int 3)]), (.send (.const "$__sr_out") "[]" [(.int 0)]), (.isA (.send (.const "$__sr_out") "[]" [(.int 0)]) "IO")])]),
  .expr (.call "Port__sr.p_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.arr [(.call "report" [(.send (.const "$__sr_stderr") "[]" [(.int 0)]), (.int 4)])])]),
  .expr (.call "Port__sr.puts_on" [(.send (.const "$__sr_stderr") "[]" [(.int 0)]), (.arr [(.str "not in the output")])]),
  .expr (.call "Port__sr.caution" [(.send (.const "$__sr_stderr") "[]" [(.int 0)]), (.arr [(.str "nor this")])]),
  .expr (.assign "tee" (.new "Tee" [(.send (.const "$__sr_stdout") "[]" [(.int 0)])])),
  .expr (.send (.const "$__sr_out") "[]=" [(.int 0), (.call "Port__sr.check" [(.var "tee"), (.str "$stdout")])]),
  .expr (.call "Port__sr.puts_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.arr [(.str "x"), (.int 2)])]),
  .expr (.call "Port__sr.print_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.arr [(.str "y"), (.str "\n")])]),
  .expr (.call "Port__sr.show" [(.int 5), (.send (.const "$__sr_out") "[]" [(.int 0)])]),
  .expr (.call "Port__sr.putc_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.str "\n")]),
  .expr (.send (.const "$__sr_out") "[]=" [(.int 0), (.send (.const "$__sr_stdout") "[]" [(.int 0)])]),
  .expr (.call "Port__sr.p_to" [(.send (.const "$__sr_out") "[]" [(.int 0)]), (.arr [(.send (.var "tee") "log" []), (.send (.str "a\n") "%fresh" [(.str "chomp"), (.str "\n")])])])]

end SpinelSem.FromRuby.OutputPort

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.OutputPort.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_library()` を翻訳した Lean のコード。 -/
def IO.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_library_eq» (call : Callee) : denote call OutputPort.IO.«__sr_library».body = IO.«__sr_library» call := by
  simp only [OutputPort.IO.«__sr_library», IO.«__sr_library», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def initialize(out)` を翻訳した Lean のコード。 -/
def IO.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@out" (← var "out")
  ivarSet "@sync" (← notM (← var "out"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«initialize_eq» (call : Callee) : denote call OutputPort.IO.«initialize».body = IO.«initialize» call := by
  simp only [OutputPort.IO.«initialize», IO.«initialize», denote_unfold] <;> rfl

/-- `class IO` の `def write(*xs)` を翻訳した Lean のコード。 -/
def IO.«write» (call : Callee) : RubyM Value := do
  let _ ← assign "ss" (← sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    dispatch call (← interp [← var "x"]) "%str_new" []
  )))
  let _ ← if (← ivar "@out").truthy then (do
      sendBlock call (← var "ss") "each" [] (blockM ["s"] ["s"] (do
        printM [← var "s"]
      ))
    ) else (do
      pure .nil
    )
  sendBlock call (← var "ss") "sum" [] (blockM ["s"] ["s"] (do
    dispatch call (← var "s") "bytesize" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«write_eq» (call : Callee) : denote call OutputPort.IO.«write».body = IO.«write» call := by
  simp only [OutputPort.IO.«write», IO.«write», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_op_shl(x)` を翻訳した Lean のコード。 -/
def IO.«__sr_op_shl» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "write" [← var "x"]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_op_shl_eq» (call : Callee) : denote call OutputPort.IO.«__sr_op_shl».body = IO.«__sr_op_shl» call := by
  simp only [OutputPort.IO.«__sr_op_shl», IO.«__sr_op_shl», denote_unfold] <;> rfl

/-- `class IO` の `def putc(x)` を翻訳した Lean のコード。 -/
def IO.«putc» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "write" [← call "Port__sr.char" [← var "x"]]
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«putc_eq» (call : Callee) : denote call OutputPort.IO.«putc».body = IO.«putc» call := by
  simp only [OutputPort.IO.«putc», IO.«putc», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_op_eq(other)` を翻訳した Lean のコード。 -/
def IO.«__sr_op_eq» (call : Callee) : RubyM Value := do
  andM (do isAM "IO" (← var "other")) (do dispatch call (← binop .sub (← dispatch call (← var "other") "fileno" []) (← dispatch call (← selfVal) "fileno" [])) "zero?" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_op_eq_eq» (call : Callee) : denote call OutputPort.IO.«__sr_op_eq».body = IO.«__sr_op_eq» call := by
  simp only [OutputPort.IO.«__sr_op_eq», IO.«__sr_op_eq», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def fileno()` を翻訳した Lean のコード。 -/
def IO.«fileno» (call : Callee) : RubyM Value := do
  if (← ivar "@out").truthy then
    lit 1
  else
    lit 2

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«fileno_eq» (call : Callee) : denote call OutputPort.IO.«fileno».body = IO.«fileno» call := by
  simp only [OutputPort.IO.«fileno», IO.«fileno», denote_unfold] <;> rfl

/-- `class IO` の `def to_i()` を翻訳した Lean のコード。 -/
def IO.«to_i» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "fileno" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«to_i_eq» (call : Callee) : denote call OutputPort.IO.«to_i».body = IO.«to_i» call := by
  simp only [OutputPort.IO.«to_i», IO.«to_i», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def inspect()` を翻訳した Lean のコード。 -/
def IO.«inspect» (call : Callee) : RubyM Value := do
  if (← ivar "@out").truthy then
    strLit "#<IO:<STDOUT>>"
  else
    strLit "#<IO:<STDERR>>"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«inspect_eq» (call : Callee) : denote call OutputPort.IO.«inspect».body = IO.«inspect» call := by
  simp only [OutputPort.IO.«inspect», IO.«inspect», denote_unfold] <;> rfl

/-- `class IO` の `def each(*xs)` を翻訳した Lean のコード。 -/
def IO.«each» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:IO#each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«each_eq» (call : Callee) : denote call OutputPort.IO.«each».body = IO.«each» call := by
  simp only [OutputPort.IO.«each», IO.«each», denote_unfold] <;> rfl

/-- `def __sr_shl(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_shl» (call : Callee) : RubyM Value := do
  if (← isAM "IO" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_shl" [← var "a"]
  else
    dispatch call (← var "r") "<<" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_shl_eq» (call : Callee) : denote call OutputPort.«__sr_shl».body = «__sr_shl» call := by
  simp only [OutputPort.«__sr_shl», «__sr_shl», denote_unfold] <;> rfl

/-- `class Port__sr_text` の `def initialize()` を翻訳した Lean のコード。 -/
def Port__sr_text.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← dispatch call (← strLit "") "%str_new" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr_text.«initialize_eq» (call : Callee) : denote call OutputPort.Port__sr_text.«initialize».body = Port__sr_text.«initialize» call := by
  simp only [OutputPort.Port__sr_text.«initialize», Port__sr_text.«initialize», denote_unfold] <;> rfl

/-- `class Port__sr_text` の `def write(*xs)` を翻訳した Lean のコード。 -/
def Port__sr_text.«write» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    call "__sr_shl" [← ivar "@text", ← var "x"]
  ))
  lit 0

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr_text.«write_eq» (call : Callee) : denote call OutputPort.Port__sr_text.«write».body = Port__sr_text.«write» call := by
  simp only [OutputPort.Port__sr_text.«write», Port__sr_text.«write», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Port__sr_text` の `def text()` を翻訳した Lean のコード。 -/
def Port__sr_text.«text» (call : Callee) : RubyM Value := do
  ivar "@text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr_text.«text_eq» (call : Callee) : denote call OutputPort.Port__sr_text.«text».body = Port__sr_text.«text» call := by
  simp only [OutputPort.Port__sr_text.«text», Port__sr_text.«text», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.two(o, s, t)` を翻訳した Lean のコード。 -/
def Port__sr.«self.two» (call : Callee) : RubyM Value := do
  dispatch call (← var "o") "write" [← var "s", ← var "t"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.two_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.two».body = Port__sr.«self.two» call := by
  simp only [OutputPort.Port__sr.«self.two», Port__sr.«self.two», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.line(o, s)` を翻訳した Lean のコード。 -/
def Port__sr.«self.line» (call : Callee) : RubyM Value := do
  if (← dispatch call (← var "s") "empty?" []).truthy then
    dispatch call (← var "o") "write" [← strLit "\n"]
  else
    if (← dispatch call (← var "s") "end_with?" [← strLit "\n"]).truthy then
      dispatch call (← var "o") "write" [← var "s"]
    else
      call "Port__sr.two" [← var "o", ← var "s", ← strLit "\n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.line_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.line».body = Port__sr.«self.line» call := by
  simp only [OutputPort.Port__sr.«self.line», Port__sr.«self.line», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.lines(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.lines» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "xs") "empty?" []).truthy then (do
      dispatch call (← var "o") "write" [← strLit "\n"]
    ) else (do
      pure .nil
    )
  sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    call "Port__sr.item" [← var "o", ← var "x", ← arrLit []]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.lines_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.lines».body = Port__sr.«self.lines» call := by
  simp only [OutputPort.Port__sr.«self.lines», Port__sr.«self.lines», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.item(o, x, outer)` を翻訳した Lean のコード。 -/
def Port__sr.«self.item» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← dispatch call (← var "outer") "size" []) (← lit 100)).truthy then (do
      dispatch call .nil "%oom:puts of a deeply nested Array" []
    ) else (do
      pure .nil
    )
  if (← isAM "Array" (← var "x")).truthy then
    let _ ← if (← sendBlock call (← var "outer") "any?" [] (blockM ["y"] ["y"] (do
      dispatch call .nil "%conv" [← strLit "%same", ← var "y", ← var "x"]
    ))).truthy then (do
        returnM (← call "Port__sr.line" [← var "o", ← strLit "[...]"])
      ) else (do
        pure .nil
      )
    sendBlock call (← var "x") "each" [] (blockM ["y"] ["y"] (do
      call "Port__sr.item" [← var "o", ← var "y", ← binop .add (← var "outer") (← arrLit [← var "x"])]
    ))
  else
    call "Port__sr.line" [← var "o", ← dispatch call (← interp [← var "x"]) "%str_new" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.item_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.item».body = Port__sr.«self.item» call := by
  simp only [OutputPort.Port__sr.«self.item», Port__sr.«self.item», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.char(x)` を翻訳した Lean のコード。 -/
def Port__sr.«self.char» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "x")).truthy then (do
      returnM (← orM (do dispatch call (← var "x") "[]" [← lit 0]) (do strLit ""))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "TrueClass" (← var "x")) (do isAM "FalseClass" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← var "x", ← strLit " into Integer"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:putc of this value" []
    )
  dispatch call (← dispatch call (← dispatch call (← var "x") "to_i" []) "&" [← lit 255]) "%fresh" [← strLit "chr"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.char_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.char».body = Port__sr.«self.char» call := by
  simp only [OutputPort.Port__sr.«self.char», Port__sr.«self.char», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.give(o, x)` を翻訳した Lean のコード。 -/
def Port__sr.«self.give» (call : Callee) : RubyM Value := do
  dispatch call (← var "o") "write" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.give_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.give».body = Port__sr.«self.give» call := by
  simp only [OutputPort.Port__sr.«self.give», Port__sr.«self.give», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.check(o, name)` を翻訳した Lean のコード。 -/
def Port__sr.«self.check» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "IO" (← var "o")) (do dispatch call (← var "o") "respond_to?" [← symLit "write"])).truthy then (do
      returnM (← var "o")
    ) else (do
      pure .nil
    )
  raiseCM "TypeError" (← interp [← var "name", ← strLit " must have write method, ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "o"], ← strLit " given"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.check_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.check».body = Port__sr.«self.check» call := by
  simp only [OutputPort.Port__sr.«self.check», Port__sr.«self.check», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.puts_on(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.puts_on» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "IO" (← var "o")).truthy then (do
      let _ ← call "Port__sr.lines" [← var "o", ← var "xs"]
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "xs") "empty?" []).truthy then (do
      returnM (← dispatch call (← var "o") "puts" [])
    ) else (do
      pure .nil
    )
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← var "o") "puts" [← var "x"]
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.puts_on_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.puts_on».body = Port__sr.«self.puts_on» call := by
  simp only [OutputPort.Port__sr.«self.puts_on», Port__sr.«self.puts_on», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.puts_to(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.puts_to» (call : Callee) : RubyM Value := do
  let _ ← call "Port__sr.lines" [← var "o", ← var "xs"]
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.puts_to_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.puts_to».body = Port__sr.«self.puts_to» call := by
  simp only [OutputPort.Port__sr.«self.puts_to», Port__sr.«self.puts_to», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.print_to(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.print_to» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "xs") "empty?" []).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    call "Port__sr.give" [← var "o", ← var "x"]
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.print_to_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.print_to».body = Port__sr.«self.print_to» call := by
  simp only [OutputPort.Port__sr.«self.print_to», Port__sr.«self.print_to», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.putc_to(o, x)` を翻訳した Lean のコード。 -/
def Port__sr.«self.putc_to» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "IO" (← var "o")).truthy then (do
      returnM (← dispatch call (← var "o") "putc" [← var "x"])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "o") "write" [← call "Port__sr.char" [← var "x"]]
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.putc_to_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.putc_to».body = Port__sr.«self.putc_to» call := by
  simp only [OutputPort.Port__sr.«self.putc_to», Port__sr.«self.putc_to», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.p_to(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.p_to» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    call "Port__sr.two" [← var "o", ← dispatch call (← var "x") "inspect" [], ← strLit "\n"]
  ))
  if (← binop .gt (← dispatch call (← var "xs") "size" []) (← lit 1)).truthy then
    var "xs"
  else
    dispatch call (← var "xs") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.p_to_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.p_to».body = Port__sr.«self.p_to» call := by
  simp only [OutputPort.Port__sr.«self.p_to», Port__sr.«self.p_to», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.show(x, o)` を翻訳した Lean のコード。 -/
def Port__sr.«self.show» (call : Callee) : RubyM Value := do
  let _ ← call "Port__sr.give" [← var "o", ← var "x"]
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.show_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.show».body = Port__sr.«self.show» call := by
  simp only [OutputPort.Port__sr.«self.show», Port__sr.«self.show», denote_unfold] <;> rfl

/-- `module Port__sr` の `def self.caution(o, xs)` を翻訳した Lean のコード。 -/
def Port__sr.«self.caution» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "xs") "empty?" []).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "b" (← newObj call "Port__sr_text" [])
  let _ ← call "Port__sr.lines" [← var "b", ← var "xs"]
  let _ ← dispatch call (← var "o") "write" [← dispatch call (← var "b") "text" []]
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Port__sr.«self.caution_eq» (call : Callee) : denote call OutputPort.Port__sr.«self.caution».body = Port__sr.«self.caution» call := by
  simp only [OutputPort.Port__sr.«self.caution», Port__sr.«self.caution», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Tee` の `def initialize(port)` を翻訳した Lean のコード。 -/
def Tee.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@port" (← var "port")
  ivarSet "@log" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tee.«initialize_eq» (call : Callee) : denote call OutputPort.Tee.«initialize».body = Tee.«initialize» call := by
  simp only [OutputPort.Tee.«initialize», Tee.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Tee` の `def log()` を翻訳した Lean のコード。 -/
def Tee.«log» (call : Callee) : RubyM Value := do
  ivar "@log"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tee.«log_eq» (call : Callee) : denote call OutputPort.Tee.«log».body = Tee.«log» call := by
  simp only [OutputPort.Tee.«log», Tee.«log», denote_unfold] <;> rfl

/-- `class Tee` の `def write(*xs)` を翻訳した Lean のコード。 -/
def Tee.«write» (call : Callee) : RubyM Value := do
  let _ ← call "__sr_shl" [← ivar "@log", ← dispatch call (← var "xs") "size" []]
  sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    dispatch call (← ivar "@port") "write" [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tee.«write_eq» (call : Callee) : denote call OutputPort.Tee.«write».body = Tee.«write» call := by
  simp only [OutputPort.Tee.«write», Tee.«write», denote_unfold] <;> rfl

/-- `def report(io, total)` を翻訳した Lean のコード（引数はローカル変数 `io`, `total`）。 -/
def «report» (call : Callee) : RubyM Value := do
  let _ ← call "Port__sr.puts_on" [← var "io", ← arrLit [← strLit "total", ← arrLit [← var "total", ← arrLit [.nil]]]]
  let _ ← call "__sr_shl" [← call "__sr_shl" [← var "io", ← strLit "done"], ← strLit "\n"]
  dispatch call (← var "io") "write" [← strLit "a", ← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «report_eq» (call : Callee) : denote call OutputPort.«report».body = «report» call := by
  simp only [OutputPort.«report», «report», denote_unfold] <;> rfl

end SpinelSem.FromRuby.OutputPort.Code
