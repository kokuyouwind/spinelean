-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_slice_cons_ewi_index.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrSliceConsEwiIndex

open SpinelSem

/-- `def arr_cons_wio_index(a, n, o, t, u)` -/
def «arr_cons_wio_index» : MethodDef where
  name := "arr_cons_wio_index"
  params := ["a", "n", "o", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "with_index" [(.var "o")]) "find_index" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .ge (.var "i") (.var "u"))))

/-- `def arr_cons_ewi_index(a, n, t, u)` -/
def «arr_cons_ewi_index» : MethodDef where
  name := "arr_cons_ewi_index"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_cons" [(.var "n")]) "each_with_index" []) "find_index" [] ["w", "i"] ["w", "i"] (.seq (.ite (.binop .gt (.var "i") (.var "t")) (.brk .nil) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `def arr_slice_ewi_index(a, n, t, u)` -/
def «arr_slice_ewi_index» : MethodDef where
  name := "arr_slice_ewi_index"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.send (.var "a") "each_slice" [(.var "n")]) "each_with_index" []) "find_index" [] ["s", "i"] ["s", "i"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk .nil) .nil) (.binop .eq (.var "i") (.var "u"))))

/-- `tests/programs/arr_slice_cons_ewi_index.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_wio_index»,
  .defn «arr_cons_ewi_index»,
  .defn «arr_slice_ewi_index»,
  .expr (.pOut [(.call "arr_cons_wio_index" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9)]), (.int 2), (.int 10), (.int 20), (.int 12)])]),
  .expr (.pOut [(.call "arr_cons_wio_index" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9)]), (.int 2), (.int 10), (.int 20), (.int 30)])]),
  .expr (.pOut [(.call "arr_cons_wio_index" [(.arr [(.int 3), (.int 1), (.int 40), (.int 1), (.int 5), (.int 9)]), (.int 3), (.int (-3)), (.int 20), (.int 0)])]),
  .expr (.pOut [(.call "arr_cons_ewi_index" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2), (.int 8)]), (.int 2), (.int 10), (.int 8)])]),
  .expr (.pOut [(.call "arr_cons_ewi_index" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2), (.int 8)]), (.int 2), (.int 10), (.int 5)])]),
  .expr (.pOut [(.call "arr_cons_ewi_index" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2), (.int 8)]), (.int 2), (.int 1), (.int 2)])]),
  .expr (.pOut [(.call "arr_cons_ewi_index" [(.arr [(.int 2), (.int 7), (.int 1), (.int 8), (.int 2), (.int 8)]), (.int 2), (.int 1), (.int 8)])]),
  .expr (.pOut [(.call "arr_slice_ewi_index" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 20), (.int 2)])]),
  .expr (.pOut [(.call "arr_slice_ewi_index" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 20), (.int 5)])]),
  .expr (.pOut [(.call "arr_slice_ewi_index" [(.arr [(.int 1), (.int 2), (.int 30), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 2), (.int 20), (.int 3)])])]

end SpinelSem.FromRuby.ArrSliceConsEwiIndex

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrSliceConsEwiIndex.Code

open SpinelSem

/-- `def arr_cons_wio_index(a, n, o, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `o`, `t`, `u`）。 -/
def «arr_cons_wio_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "with_index" [← var "o"]) "find_index" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .ge (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_wio_index_eq» (call : Callee) : denote call ArrSliceConsEwiIndex.«arr_cons_wio_index».body = «arr_cons_wio_index» call := by
  simp only [ArrSliceConsEwiIndex.«arr_cons_wio_index», «arr_cons_wio_index», denote_unfold] <;> rfl

/-- `def arr_cons_ewi_index(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_cons_ewi_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_cons" [← var "n"]) "each_with_index" []) "find_index" [] (blockM ["w", "i"] ["w", "i"] (do
    let _ ← if (← binop .gt (← var "i") (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_ewi_index_eq» (call : Callee) : denote call ArrSliceConsEwiIndex.«arr_cons_ewi_index».body = «arr_cons_ewi_index» call := by
  simp only [ArrSliceConsEwiIndex.«arr_cons_ewi_index», «arr_cons_ewi_index», denote_unfold] <;> rfl

/-- `def arr_slice_ewi_index(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_slice_ewi_index» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← dispatch call (← var "a") "each_slice" [← var "n"]) "each_with_index" []) "find_index" [] (blockM ["s", "i"] ["s", "i"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← var "i") (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_ewi_index_eq» (call : Callee) : denote call ArrSliceConsEwiIndex.«arr_slice_ewi_index».body = «arr_slice_ewi_index» call := by
  simp only [ArrSliceConsEwiIndex.«arr_slice_ewi_index», «arr_slice_ewi_index», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrSliceConsEwiIndex.Code
