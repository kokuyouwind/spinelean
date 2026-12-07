-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/times_stops.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TimesStops

open SpinelSem

/-- `def twsum(n, m)` -/
def «twsum» : MethodDef where
  name := "twsum"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.rescue (.sendBlock (.send (.var "n") "times" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.raiseC "IndexError" (.str "IndexError")) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) [{ classes := ["IndexError"], var := none }] [.nil]) (.var "t")))

/-- `def rev_wsum(n, m)` -/
def «rev_wsum» : MethodDef where
  name := "rev_wsum"
  params := ["n", "m"]
  body := (.seq (.assign "t" (.int 0)) (.seq (.sendBlock (.send (.send (.var "n") "times" []) "reverse_each" []) "with_index" [(.int 1)] ["x", "i"] ["x", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "m")) (.brk .nil) .nil) (.assign "t" (.binop .add (.var "t") (.binop .mul (.var "x") (.var "i")))))) (.var "t")))

/-- `tests/programs/times_stops.rb` のプログラム全体。 -/
def program : Program := [
  .defn «twsum»,
  .defn «rev_wsum»,
  .expr (.pOut [(.call "twsum" [(.int 5), (.int 10)])]),
  .expr (.pOut [(.call "twsum" [(.int 5), (.int 3)])]),
  .expr (.pOut [(.call "twsum" [(.int 0), (.int 2)])]),
  .expr (.pOut [(.call "twsum" [(.int 4), (.int 0)])]),
  .expr (.pOut [(.call "rev_wsum" [(.int 5), (.int 10)])]),
  .expr (.pOut [(.call "rev_wsum" [(.int 5), (.int 2)])]),
  .expr (.pOut [(.call "rev_wsum" [(.int 0), (.int 1)])])]

end SpinelSem.FromRuby.TimesStops

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TimesStops.Code

open SpinelSem

/-- `def twsum(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «twsum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← rescueM (do
    sendBlock call (← dispatch call (← var "n") "times" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
      let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
          raiseCM "IndexError" (← strLit "IndexError")
        ) else (do
          pure .nil
        )
      assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
    ))
  ) [{ classes := ["IndexError"], var := none }] [
    (do
      pure .nil
    )]
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «twsum_eq» (call : Callee) : denote call TimesStops.«twsum».body = «twsum» call := by
  simp only [TimesStops.«twsum», «twsum», denote_unfold] <;> rfl

/-- `def rev_wsum(n, m)` を翻訳した Lean のコード（引数はローカル変数 `n`, `m`）。 -/
def «rev_wsum» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← lit 0)
  let _ ← sendBlock call (← dispatch call (← dispatch call (← var "n") "times" []) "reverse_each" []) "with_index" [← lit 1] (blockM ["x", "i"] ["x", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "t" (← binop .add (← var "t") (← binop .mul (← var "x") (← var "i")))
  ))
  var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «rev_wsum_eq» (call : Callee) : denote call TimesStops.«rev_wsum».body = «rev_wsum» call := by
  simp only [TimesStops.«rev_wsum», «rev_wsum», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TimesStops.Code
