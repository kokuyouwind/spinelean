-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/arr_hash_slice_cons_any_break.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrHashSliceConsAnyBreak

open SpinelSem

/-- `def arr_cons_any_eq(a, n, t, u)` -/
def «arr_cons_any_eq» : MethodDef where
  name := "arr_cons_any_eq"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.var "a") "each_cons" [(.var "n")]) "any?" [] ["w"] ["w"] (.seq (.ite (.binop .gt (.send (.var "w") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "w") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "w") "[]" [(.int 0)]) (.var "u"))))

/-- `def arr_slice_any_eq(a, n, t, u)` -/
def «arr_slice_any_eq» : MethodDef where
  name := "arr_slice_any_eq"
  params := ["a", "n", "t", "u"]
  body := (.sendBlock (.send (.var "a") "each_slice" [(.var "n")]) "any?" [] ["s"] ["s"] (.seq (.ite (.binop .gt (.send (.var "s") "[]" [(.int 0)]) (.var "t")) (.brk (.send (.var "s") "[]" [(.int 0)])) .nil) (.binop .eq (.send (.var "s") "[]" [(.int 0)]) (.var "u"))))

/-- `def hash_slice_find_break_add(h, n, k)` -/
def «hash_slice_find_break_add» : MethodDef where
  name := "hash_slice_find_break_add"
  params := ["h", "n", "k"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_slice" [(.var "n")]) "find" [] ["s"] ["s"] (.seq (.ite (.binop .lt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk .nil) .nil) (.binop .gt (.send (.send (.var "s") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "k"))))) (.seq (.send (.var "h") "[]=" [(.var "k"), (.int 0)]) (.var "r")))

/-- `def hash_cons_any_break_add(h, n, u)` -/
def «hash_cons_any_break_add» : MethodDef where
  name := "hash_cons_any_break_add"
  params := ["h", "n", "u"]
  body := (.seq (.assign "r" (.sendBlock (.send (.var "h") "each_cons" [(.var "n")]) "any?" [] ["w"] ["w"] (.seq (.ite (.binop .lt (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.int 0)) (.brk (.bool false)) .nil) (.binop .eq (.send (.send (.var "w") "[]" [(.int 0)]) "[]" [(.int 1)]) (.var "u"))))) (.seq (.send (.var "h") "[]=" [(.var "u"), (.int 0)]) (.var "r")))

/-- `tests/programs/arr_hash_slice_cons_any_break.rb` のプログラム全体。 -/
def program : Program := [
  .defn «arr_cons_any_eq»,
  .defn «arr_slice_any_eq»,
  .defn «hash_slice_find_break_add»,
  .defn «hash_cons_any_break_add»,
  .expr (.pOut [(.call "arr_cons_any_eq" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 8), (.int 4)])]),
  .expr (.pOut [(.call "arr_cons_any_eq" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 3), (.int 4), (.int 7)])]),
  .expr (.pOut [(.call "arr_cons_any_eq" [(.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2)]), (.int 2), (.int 8), (.int 7)])]),
  .expr (.pOut [(.call "arr_cons_any_eq" [(.arr [(.int 3), (.int 1)]), (.int 3), (.int 0), (.int 3)])]),
  .expr (.pOut [(.call "arr_cons_any_eq" [(.arr []), (.int 1), (.int 0), (.int 0)])]),
  .expr (.pOut [(.call "arr_slice_any_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 9), (.int 4)])]),
  .expr (.pOut [(.call "arr_slice_any_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 3), (.int 7)])]),
  .expr (.pOut [(.call "arr_slice_any_eq" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4), (.int 5), (.int 6), (.int 7)]), (.int 3), (.int 9), (.int 2)])]),
  .expr (.pOut [(.call "arr_slice_any_eq" [(.arr []), (.int 2), (.int 0), (.int 0)])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int 7), (.int 4), (.int 2), (.int 5), (.int 9)])),
  .expr (.pOut [(.call "hash_slice_find_break_add" [(.var "h"), (.int 2), (.int 6)])]),
  .expr (.pOut [(.var "h")]),
  .expr (.pOut [(.call "hash_slice_find_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 1), (.int 3), (.int (-1)), (.int 4), (.int 9)]), (.int 2), (.int 6)])]),
  .expr (.pOut [(.call "hash_slice_find_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9)]), (.int 1), (.int 6)])]),
  .expr (.pOut [(.call "hash_slice_find_break_add" [(.hash [.nil]), (.int 2), (.int 0)])]),
  .expr (.assign "g" (.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 7), (.int 3), (.int 2)])),
  .expr (.pOut [(.call "hash_cons_any_break_add" [(.var "g"), (.int 2), (.int 7)])]),
  .expr (.pOut [(.var "g")]),
  .expr (.pOut [(.call "hash_cons_any_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int (-1)), (.int 3), (.int 9)]), (.int 1), (.int 9)])]),
  .expr (.pOut [(.call "hash_cons_any_break_add" [(.hash [.nil, (.int 1), (.int 5), (.int 2), (.int 9)]), (.int 2), (.int 9)])])]

end SpinelSem.FromRuby.ArrHashSliceConsAnyBreak

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrHashSliceConsAnyBreak.Code

open SpinelSem

/-- `def arr_cons_any_eq(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_cons_any_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "each_cons" [← var "n"]) "any?" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "w") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "w") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "w") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_cons_any_eq_eq» (call : Callee) : denote call ArrHashSliceConsAnyBreak.«arr_cons_any_eq».body = «arr_cons_any_eq» call := by
  simp only [ArrHashSliceConsAnyBreak.«arr_cons_any_eq», «arr_cons_any_eq», denote_unfold] <;> rfl

/-- `def arr_slice_any_eq(a, n, t, u)` を翻訳した Lean のコード（引数はローカル変数 `a`, `n`, `t`, `u`）。 -/
def «arr_slice_any_eq» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← var "a") "each_slice" [← var "n"]) "any?" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .gt (← dispatch call (← var "s") "[]" [← lit 0]) (← var "t")).truthy then (do
        breakM (← dispatch call (← var "s") "[]" [← lit 0])
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "u")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «arr_slice_any_eq_eq» (call : Callee) : denote call ArrHashSliceConsAnyBreak.«arr_slice_any_eq».body = «arr_slice_any_eq» call := by
  simp only [ArrHashSliceConsAnyBreak.«arr_slice_any_eq», «arr_slice_any_eq», denote_unfold] <;> rfl

/-- `def hash_slice_find_break_add(h, n, k)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `k`）。 -/
def «hash_slice_find_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_slice" [← var "n"]) "find" [] (blockM ["s"] ["s"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    binop .gt (← dispatch call (← dispatch call (← var "s") "[]" [← lit 0]) "[]" [← lit 1]) (← var "k")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "k", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_slice_find_break_add_eq» (call : Callee) : denote call ArrHashSliceConsAnyBreak.«hash_slice_find_break_add».body = «hash_slice_find_break_add» call := by
  simp only [ArrHashSliceConsAnyBreak.«hash_slice_find_break_add», «hash_slice_find_break_add», denote_unfold] <;> rfl

/-- `def hash_cons_any_break_add(h, n, u)` を翻訳した Lean のコード（引数はローカル変数 `h`, `n`, `u`）。 -/
def «hash_cons_any_break_add» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← dispatch call (← var "h") "each_cons" [← var "n"]) "any?" [] (blockM ["w"] ["w"] (do
    let _ ← if (← binop .lt (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← lit 0)).truthy then (do
        breakM (.bool false)
      ) else (do
        pure .nil
      )
    binop .eq (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "[]" [← lit 1]) (← var "u")
  )))
  let _ ← dispatch call (← var "h") "[]=" [← var "u", ← lit 0]
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_cons_any_break_add_eq» (call : Callee) : denote call ArrHashSliceConsAnyBreak.«hash_cons_any_break_add».body = «hash_cons_any_break_add» call := by
  simp only [ArrHashSliceConsAnyBreak.«hash_cons_any_break_add», «hash_cons_any_break_add», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrHashSliceConsAnyBreak.Code
