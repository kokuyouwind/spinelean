-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_hash_slice_cons_find_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrHashSliceConsFindBreak

open SpinelSem

/-- `def arr_cons_find_gt(a, n, t)` -/
def «arr_cons_find_gt» : MethodDef where
  name := "arr_cons_find_gt"
  params := ["a", "n", "t"]
  body := (.sendBlock (.send (.var "a") "each_cons" [(.var "n")]) "find" [] ["w"] ["w"] (.seq (.ite (.binop .lt (.send (.var "w") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t"))))

/-- `def arr_slice_find_eq(a, n, u)` -/
def «arr_slice_find_eq» : MethodDef where
  name := "arr_slice_find_eq"
  params := ["a", "n", "u"]
  body := (.sendBlock (.send (.var "a") "each_slice" [(.var "n")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.var "s") "[]" [(.int 0)]) (.int 0)) (.brk .nil) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `def hash_cons_find_break_add(h, n, k)` -/
def «hash_cons_find_break_add» : MethodDef where
  name := "hash_cons_find_break_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_cons" [(.var "n")]) "find" [] ["w"] ["w"] (.seq (.ite (.binop .lt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `tests/programs/arr_hash_slice_cons_find_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_find_gt»,
  .defn «arr_slice_find_eq»,
  .defn «hash_cons_find_break_add»,
  .expr (.pOut [(.call "arr_cons_find_gt" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "arr_cons_find_gt" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 3), (.int 8)])]),
  .expr (.pOut [(.call "arr_cons_find_gt" [(.arr [(.int 3), (.int 1), (.int (-4)), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 3)])]),
  .expr (.pOut [(.call "arr_cons_find_gt" [(.arr [(.int 3), (.int 1)]), (.int 3), (.int 0)])]),
  .expr (.pOut [(.call "arr_cons_find_gt" [(.arr []), (.int 1), (.int 0)])]),
  .expr (.pOut [(.call "arr_slice_find_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "arr_slice_find_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 4)])]),
  .expr (.pOut [(.call "arr_slice_find_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int (-4)), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "arr_slice_find_eq" [(.arr [(.int 1), (.int 2), (.int 3)]), (.int 2), (.int 2)])]),
  .expr (.pOut [(.call "arr_slice_find_eq" [(.arr []), (.int 2), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7), (.int 4), (.int 2)])),
  .expr (.pOut [(.call "hash_cons_find_break_add" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "hash_cons_find_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "hash_cons_find_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "hash_cons_find_break_add" [(.hash [.nil, (.int 1), (.int 5)]), (.int 2), (.int 0)])])]

end SpinelSem.FromRuby.ArrHashSliceConsFindBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrHashSliceConsFindBreak.Code

open SpinelSem

/-- `def arr_cons_find_gt(a, n, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`）。 -/
def «arr_cons_find_gt» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "each_cons" [← var "n"]) "find" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "w") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_find_gt_eq» (call : Callee) : denote call ArrHashSliceConsFindBreak.«arr_cons_find_gt».body = «arr_cons_find_gt» call := by
  simp only [ArrHashSliceConsFindBreak.«arr_cons_find_gt», «arr_cons_find_gt», denote_unfold] <;> rfl

/-- `def arr_slice_find_eq(a, n, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `u`）。 -/
def «arr_slice_find_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "each_slice" [← var "n"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← var "s") "[]" [← lit 0]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_find_eq_eq» (call : Callee) : denote call ArrHashSliceConsFindBreak.«arr_slice_find_eq».body = «arr_slice_find_eq» call := by
  simp only [ArrHashSliceConsFindBreak.«arr_slice_find_eq», «arr_slice_find_eq», denote_unfold] <;> rfl

/-- `def hash_cons_find_break_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «hash_cons_find_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_cons" [← var "n"]) "find" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_find_break_add_eq» (call : Callee) : denote call ArrHashSliceConsFindBreak.«hash_cons_find_break_add».body = «hash_cons_find_break_add» call := by
  simp only [ArrHashSliceConsFindBreak.«hash_cons_find_break_add», «hash_cons_find_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrHashSliceConsFindBreak.Code
