-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/search_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SearchBreak

open SpinelSem

/-- `def each_below(n)` -/
def «each_below» : MethodDef where
  name := "each_below"
  params := ["n"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.var "n")) (.seq (.yield [(.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "n")))

/-- `def index_of(xs, t)` -/
def «index_of» : MethodDef where
  name := "index_of"
  params := ["xs", "t"]
  body := (.seq (.assign "found" .nil) (.seq (.callBlock "each_below" [(.send (.var "xs") "size" [])] ["i"] ["i"] (.ite (.binop .eq (.send (.var "xs") "[]" [(.var "i")]) (.var "t")) (.seq (.assign "found" (.var "i")) (.brk .nil)) .nil)) (.var "found")))

/-- `def sum_below(n)` -/
def «sum_below» : MethodDef where
  name := "sum_below"
  params := ["n"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.callBlock "each_below" [(.var "n")] ["i"] ["i"] (.ite .blockGiven (.assign "s" (.binop .add (.var "s") (.yield [(.var "i")]))) (.assign "s" (.binop .add (.var "s") (.var "i"))))) (.var "s")))

/-- `def odd_sum(n)` -/
def «odd_sum» : MethodDef where
  name := "odd_sum"
  params := ["n"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.callBlock "each_below" [(.var "n")] ["i"] ["i"] (.seq (.ite (.binop .eq (.binop .mod (.var "i") (.int 2)) (.int 0)) (.next .nil) .nil) (.assign "s" (.binop .add (.var "s") (.var "i"))))) (.var "s")))

/-- `tests/programs/search_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «each_below»,
  .defn «index_of»,
  .defn «sum_below»,
  .defn «odd_sum»,
  .expr (.assign "xs" (.arr [(.int 4), (.int 8), (.int 15), (.int 16), (.int 23), (.int 42)])),
  .expr (.puts [(.call "index_of" [(.var "xs"), (.int 16)])]),
  .expr (.puts [(.call "index_of" [(.var "xs"), (.int 5)])]),
  .expr (.puts [(.call "sum_below" [(.int 5)])]),
  .expr (.puts [(.callBlock "sum_below" [(.int 5)] ["i"] ["i"] (.binop .mul (.var "i") (.var "i")))]),
  .expr (.puts [(.call "odd_sum" [(.int 10)])]),
  .expr (.puts [(.callBlock "each_below" [(.int 3)] ["i"] ["i"] (.ite (.binop .eq (.var "i") (.int 2)) (.brk (.binop .mul (.var "i") (.int 100))) .nil))])]

end SpinelSem.FromRuby.SearchBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SearchBreak.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def each_below(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «each_below» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← var "n")) (do
    let _ ← yieldM [← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «each_below_eq» (call : Callee) : denote call SearchBreak.«each_below».body = «each_below» call := by
  simp only [SearchBreak.«each_below», «each_below», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def index_of(xs, t)` を翻訳した Lean のコード（引数はローカル変数 `xs`, `t`）。 -/
def «index_of» (call : Callee) : RubyM Value := do
  let _ ← assign "found" .nil
  let _ ← callBlockM call "each_below" [← dispatch call (← var "xs") "size" []] (blockM ["i"] ["i"] (do
    if (← binop .eq (← dispatch call (← var "xs") "[]" [← var "i"]) (← var "t")).truthy then
      let _ ← assign "found" (← var "i")
      breakM .nil
    else
      pure .nil
  ))
  var "found"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «index_of_eq» (call : Callee) : denote call SearchBreak.«index_of».body = «index_of» call := by
  simp only [SearchBreak.«index_of», «index_of», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def sum_below(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «sum_below» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← callBlockM call "each_below" [← var "n"] (blockM ["i"] ["i"] (do
    if (← blockGivenM).truthy then
      assign "s" (← binop .add (← var "s") (← yieldM [← var "i"]))
    else
      assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_below_eq» (call : Callee) : denote call SearchBreak.«sum_below».body = «sum_below» call := by
  simp only [SearchBreak.«sum_below», «sum_below», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def odd_sum(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «odd_sum» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← callBlockM call "each_below" [← var "n"] (blockM ["i"] ["i"] (do
    let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    assign "s" (← binop .add (← var "s") (← var "i"))
  ))
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «odd_sum_eq» (call : Callee) : denote call SearchBreak.«odd_sum».body = «odd_sum» call := by
  simp only [SearchBreak.«odd_sum», «odd_sum», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.SearchBreak.Code
