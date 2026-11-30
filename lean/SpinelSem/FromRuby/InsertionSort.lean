-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/insertion_sort.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.InsertionSort

open SpinelSem

/-- `def insert(a, j)` -/
def «insert» : MethodDef where
  name := "insert"
  params := ["a", "j"]
  body := (.ite (.binop .gt (.var "j") (.int 0)) (.ite (.binop .gt (.send (.var "a") "[]" [(.binop .sub (.var "j") (.int 1))]) (.send (.var "a") "[]" [(.var "j")])) (.seq (.assign "t" (.send (.var "a") "[]" [(.var "j")])) (.seq (.send (.var "a") "[]=" [(.var "j"), (.send (.var "a") "[]" [(.binop .sub (.var "j") (.int 1))])]) (.seq (.send (.var "a") "[]=" [(.binop .sub (.var "j") (.int 1)), (.var "t")]) (.call "insert" [(.var "a"), (.binop .sub (.var "j") (.int 1))])))) .nil) .nil)

/-- `def insertion_sort(a)` -/
def «insertion_sort» : MethodDef where
  name := "insertion_sort"
  params := ["a"]
  body := (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "a") "size" [])) (.seq (.call "insert" [(.var "a"), (.var "i")]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "a")))

/-- `tests/programs/insertion_sort.rb` のプログラム全体。 -/
def program : Program := [
  .defn «insert»,
  .defn «insertion_sort»,
  .expr (.assign "a" (.arr [(.int 5), (.int 2), (.int 9), (.int 1), (.int 5), (.int 6)])),
  .expr (.assign "b" (.var "a")),
  .expr (.call "insertion_sort" [(.var "a")]),
  .expr (.sendBlock (.var "b") "each" [] ["x"] ["x"] (.puts [(.var "x")])),
  .expr (.assign "c" (.sendBlock (.arr [(.int 3), (.int (-1)), (.int 2), (.int 0)]) "map" [] ["x"] ["x"] (.binop .mul (.var "x") (.int 10)))),
  .expr (.sendBlock (.call "insertion_sort" [(.var "c")]) "each" [] ["x"] ["x"] (.puts [(.var "x")]))]

end SpinelSem.FromRuby.InsertionSort

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.InsertionSort.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def insert(a, j)` を翻訳した Lean のコード（引数はローカル変数 `a`, `j`）。 -/
def «insert» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "j") (← lit 0)).truthy then
    if (← binop .gt (← dispatch call (← var "a") "[]" [← binop .sub (← var "j") (← lit 1)]) (← dispatch call (← var "a") "[]" [← var "j"])).truthy then
      let _ ← assign "t" (← dispatch call (← var "a") "[]" [← var "j"])
      let _ ← dispatch call (← var "a") "[]=" [← var "j", ← dispatch call (← var "a") "[]" [← binop .sub (← var "j") (← lit 1)]]
      let _ ← dispatch call (← var "a") "[]=" [← binop .sub (← var "j") (← lit 1), ← var "t"]
      call "insert" [← var "a", ← binop .sub (← var "j") (← lit 1)]
    else
      pure .nil
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «insert_eq» (call : Callee) : denote call InsertionSort.«insert».body = «insert» call := by
  simp only [InsertionSort.«insert», «insert», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def insertion_sort(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «insertion_sort» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "a") "size" [])) (do
    let _ ← call "insert" [← var "a", ← var "i"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «insertion_sort_eq» (call : Callee) : denote call InsertionSort.«insertion_sort».body = «insertion_sort» call := by
  simp only [InsertionSort.«insertion_sort», «insertion_sort», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.InsertionSort.Code
