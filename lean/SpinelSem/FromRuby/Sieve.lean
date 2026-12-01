-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/sieve.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Sieve

open SpinelSem

/-- `def sieve(n)` -/
def «sieve» : MethodDef where
  name := "sieve"
  params := ["n"]
  body := (.seq (.assign "is_prime" (.arr [])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .le (.var "i") (.var "n")) (.seq (.send (.var "is_prime") "push" [(.binop .ge (.var "i") (.int 2))]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.seq (.assign "p" (.int 2)) (.seq (.whileLoop (.binop .le (.binop .mul (.var "p") (.var "p")) (.var "n")) (.seq (.ite (.send (.var "is_prime") "[]" [(.var "p")]) (.seq (.assign "m" (.binop .mul (.var "p") (.var "p"))) (.whileLoop (.binop .le (.var "m") (.var "n")) (.seq (.send (.var "is_prime") "[]=" [(.var "m"), (.bool false)]) (.assign "m" (.binop .add (.var "m") (.var "p")))))) .nil) (.assign "p" (.binop .add (.var "p") (.int 1))))) (.seq (.assign "primes" (.arr [])) (.seq (.sendBlock (.var "is_prime") "each_with_index" [] ["b", "k"] ["b", "k"] (.ite (.var "b") (.send (.var "primes") "push" [(.var "k")]) .nil)) (.var "primes"))))))))

/-- `def twin_pairs(ps)` -/
def «twin_pairs» : MethodDef where
  name := "twin_pairs"
  params := ["ps"]
  body := (.seq (.assign "count" (.int 0)) (.seq (.sendBlock (.var "ps") "each_with_index" [] ["x", "k"] ["x", "k"] (.ite (.andOp (.binop .lt (.binop .add (.var "k") (.int 1)) (.send (.var "ps") "size" [])) (.binop .eq (.binop .sub (.send (.var "ps") "[]" [(.binop .add (.var "k") (.int 1))]) (.var "x")) (.int 2))) (.assign "count" (.binop .add (.var "count") (.int 1))) .nil)) (.var "count")))

/-- `tests/programs/sieve.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sieve»,
  .defn «twin_pairs»,
  .expr (.assign "ps" (.call "sieve" [(.int 50)])),
  .expr (.puts [(.send (.var "ps") "to_s" [])]),
  .expr (.puts [(.interp [(.send (.var "ps") "size" []), (.str " primes, "), (.call "twin_pairs" [(.var "ps")]), (.str " twin pairs")])]),
  .expr (.puts [(.send (.sendBlock (.var "ps") "select" [] ["x"] ["x"] (.binop .eq (.binop .mod (.var "x") (.int 4)) (.int 1))) "sum" [])]),
  .expr (.puts [(.send (.call "sieve" [(.int 1)]) "to_s" [])])]

end SpinelSem.FromRuby.Sieve

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Sieve.Code

open SpinelSem

-- 呼び出しのないメソッドでも `call` を引数に取る。一致の証明は全メソッドで同じ `simp` の集合を使う
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- `def sieve(n)` を翻訳した Lean のコード（引数はローカル変数 `n`）。 -/
def «sieve» (call : Callee) : RubyM Value := do
  let _ ← assign "is_prime" (← arrLit [])
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .le (← var "i") (← var "n")) (do
    let _ ← dispatch call (← var "is_prime") "push" [← binop .ge (← var "i") (← lit 2)]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  let _ ← assign "p" (← lit 2)
  let _ ← whileM (do binop .le (← binop .mul (← var "p") (← var "p")) (← var "n")) (do
    let _ ← if (← dispatch call (← var "is_prime") "[]" [← var "p"]).truthy then (do
        let _ ← assign "m" (← binop .mul (← var "p") (← var "p"))
        whileM (do binop .le (← var "m") (← var "n")) (do
          let _ ← dispatch call (← var "is_prime") "[]=" [← var "m", (.bool false)]
          assign "m" (← binop .add (← var "m") (← var "p"))
        )
      ) else (do
        pure .nil
      )
    assign "p" (← binop .add (← var "p") (← lit 1))
  )
  let _ ← assign "primes" (← arrLit [])
  let _ ← sendBlock call (← var "is_prime") "each_with_index" [] (blockM ["b", "k"] ["b", "k"] (do
    if (← var "b").truthy then
      dispatch call (← var "primes") "push" [← var "k"]
    else
      pure .nil
  ))
  var "primes"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sieve_eq» (call : Callee) : denote call Sieve.«sieve».body = «sieve» call := by
  simp only [Sieve.«sieve», «sieve», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

/-- `def twin_pairs(ps)` を翻訳した Lean のコード（引数はローカル変数 `ps`）。 -/
def «twin_pairs» (call : Callee) : RubyM Value := do
  let _ ← assign "count" (← lit 0)
  let _ ← sendBlock call (← var "ps") "each_with_index" [] (blockM ["x", "k"] ["x", "k"] (do
    if (← andM (do binop .lt (← binop .add (← var "k") (← lit 1)) (← dispatch call (← var "ps") "size" [])) (do binop .eq (← binop .sub (← dispatch call (← var "ps") "[]" [← binop .add (← var "k") (← lit 1)]) (← var "x")) (← lit 2))).truthy then
      assign "count" (← binop .add (← var "count") (← lit 1))
    else
      pure .nil
  ))
  var "count"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twin_pairs_eq» (call : Callee) : denote call Sieve.«twin_pairs».body = «twin_pairs» call := by
  simp only [Sieve.«twin_pairs», «twin_pairs», denote, denoteArgs, denoteList, bind_assoc, pure_bind,
    RubyM.ite_bind] <;> rfl

end SpinelSem.FromRuby.Sieve.Code
