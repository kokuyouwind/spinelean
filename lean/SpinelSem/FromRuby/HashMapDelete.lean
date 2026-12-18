-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/hash_map_delete.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.HashMapDelete

open SpinelSem

/-- `def pairs(h)` -/
def «pairs» : MethodDef where
  name := "pairs"
  params := ["h"]
  body := (.sendBlock (.var "h") "map" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.var "v")]) (.arr [(.var "k"), (.var "v")])))

/-- `def pair_keys(h)` -/
def «pair_keys» : MethodDef where
  name := "pair_keys"
  params := ["h"]
  body := (.sendBlock (.var "h") "map" [] ["e"] ["e"] (.seq (.send (.var "h") "delete" [(.send (.var "e") "[]" [(.int 1)])]) (.send (.var "e") "[]" [(.int 0)])))

/-- `def pairs_m(h)` -/
def «pairs_m» : MethodDef where
  name := "pairs_m"
  params := ["h"]
  body := (.sendBlock (.var "h") "map" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.var "v")]) (.arr [(.var "k"), (.var "v")]))))

/-- `def pair_count(h)` -/
def «pair_count» : MethodDef where
  name := "pair_count"
  params := ["h"]
  body := (.sendBlock (.var "h") "count" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.var "v")]) (.bool true)))

/-- `def pair_sum(h)` -/
def «pair_sum» : MethodDef where
  name := "pair_sum"
  params := ["h"]
  body := (.sendBlock (.var "h") "sum" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.var "v")]) (.var "k")))

/-- `def pair_count_m(h)` -/
def «pair_count_m» : MethodDef where
  name := "pair_count_m"
  params := ["h"]
  body := (.sendBlock (.var "h") "count" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.var "v")]) (.bool true))))

/-- `def pair_sum_m(h)` -/
def «pair_sum_m» : MethodDef where
  name := "pair_sum_m"
  params := ["h"]
  body := (.sendBlock (.var "h") "sum" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.var "v")]) (.var "k"))))

/-- `tests/programs/hash_map_delete.rb` のプログラム全体。 -/
def program : Program := [
  .defn «pairs»,
  .defn «pair_keys»,
  .defn «pairs_m»,
  .defn «pair_count»,
  .defn «pair_sum»,
  .defn «pair_count_m»,
  .defn «pair_sum_m»,
  .expr (.pOut [(.call "pairs" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pairs" [(.hash [.nil, (.int 5), (.int 7), (.int 6), (.int 8), (.int 7), (.int 5), (.int 8), (.int 6)])])]),
  .expr (.pOut [(.call "pairs" [(.hash [.nil])])]),
  .expr (.pOut [(.call "pair_keys" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pair_keys" [(.hash [.nil, (.int 5), (.int 7), (.int 6), (.int 8), (.int 7), (.int 5), (.int 8), (.int 6), (.int 9), (.int 9)])])]),
  .expr (.pOut [(.call "pairs_m" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pair_count" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pair_count" [(.hash [.nil, (.int 5), (.int 7), (.int 6), (.int 8), (.int 7), (.int 5), (.int 8), (.int 6), (.int 9), (.int 10)])])]),
  .expr (.pOut [(.call "pair_sum" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pair_sum" [(.hash [.nil, (.int 5), (.int 7), (.int 6), (.int 8), (.int 7), (.int 5), (.int 8), (.int 6), (.int 9), (.int 10)])])]),
  .expr (.pOut [(.call "pair_count_m" [(.hash [.nil, (.int 1), (.int 2), (.int 2), (.int 1), (.int 3), (.int 4), (.int 4), (.int 3)])])]),
  .expr (.pOut [(.call "pair_sum_m" [(.hash [.nil, (.int 5), (.int 7), (.int 6), (.int 8), (.int 7), (.int 5), (.int 8), (.int 6), (.int 9), (.int 10)])])]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40), (.int 5), (.int 50)])),
  .expr (.pOut [(.sendBlock (.var "h") "map" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.binop .add (.var "k") (.int 1))]) (.binop .add (.binop .mul (.var "k") (.int 100)) (.var "v")))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])),
  .expr (.pOut [(.sendBlock (.var "h") "sum" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.int 3)]) (.var "v"))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])),
  .expr (.pOut [(.sendBlock (.var "h") "sum" [(.int 5)] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.int 4)]) (.var "k"))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])),
  .expr (.pOut [(.sendBlock (.var "h") "count" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.binop .add (.var "k") (.int 2))]) (.binop .gt (.var "v") (.int 15)))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "map" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.int 2)]) (.var "k")))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "count" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.int 3)]) (.bool true)))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])),
  .expr (.pOut [(.sendBlock (.var "h") "find" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.int 2)]) (.binop .gt (.var "k") (.int 1)))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "any?" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.int 2)]) (.binop .eq (.var "k") (.int 2)))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])),
  .expr (.pOut [(.sendBlock (.var "h") "each_with_object" [(.arr [])] ["%d0", "acc"] ["k", "v", "acc", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.binop .add (.var "k") (.int 1))]) (.send (.var "acc") "<<" [(.var "v")])))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "min_by" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "delete" [(.int 2)]) (.neg (.var "v")))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "sum" [] ["%d0"] ["k", "v", "%d0"] (.seq (.masgn [(.var "k"), (.var "v")] [(.var "%d0")]) (.seq (.send (.var "h") "delete" [(.int 3)]) (.var "k")))), (.var "h")]),
  .expr (.assign "h" (.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30)])),
  .expr (.pOut [(.sendBlock (.var "h") "sum" [(.int 5)] ["e"] ["e"] (.seq (.send (.var "h") "delete" [(.int 3)]) (.send (.var "e") "[]" [(.int 1)]))), (.var "h")])]

end SpinelSem.FromRuby.HashMapDelete

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.HashMapDelete.Code

open SpinelSem

/-- `def pairs(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pairs» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "map" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    arrLit [← var "k", ← var "v"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pairs_eq» (call : Callee) : denote call HashMapDelete.«pairs».body = «pairs» call := by
  simp only [HashMapDelete.«pairs», «pairs», denote_unfold] <;> rfl

/-- `def pair_keys(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pair_keys» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "map" [] (blockM ["e"] ["e"] (do
    let _ ← dispatch call (← var "h") "delete" [← dispatch call (← var "e") "[]" [← lit 1]]
    dispatch call (← var "e") "[]" [← lit 0]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_keys_eq» (call : Callee) : denote call HashMapDelete.«pair_keys».body = «pair_keys» call := by
  simp only [HashMapDelete.«pair_keys», «pair_keys», denote_unfold] <;> rfl

/-- `def pairs_m(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pairs_m» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "map" [] (blockM ["%d0"] ["k", "v", "%d0"] (do
    let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    arrLit [← var "k", ← var "v"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pairs_m_eq» (call : Callee) : denote call HashMapDelete.«pairs_m».body = «pairs_m» call := by
  simp only [HashMapDelete.«pairs_m», «pairs_m», denote_unfold] <;> rfl

/-- `def pair_count(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pair_count» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "count" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    pure (.bool true)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_count_eq» (call : Callee) : denote call HashMapDelete.«pair_count».body = «pair_count» call := by
  simp only [HashMapDelete.«pair_count», «pair_count», denote_unfold] <;> rfl

/-- `def pair_sum(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pair_sum» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "sum" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_sum_eq» (call : Callee) : denote call HashMapDelete.«pair_sum».body = «pair_sum» call := by
  simp only [HashMapDelete.«pair_sum», «pair_sum», denote_unfold] <;> rfl

/-- `def pair_count_m(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pair_count_m» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "count" [] (blockM ["%d0"] ["k", "v", "%d0"] (do
    let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    pure (.bool true)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_count_m_eq» (call : Callee) : denote call HashMapDelete.«pair_count_m».body = «pair_count_m» call := by
  simp only [HashMapDelete.«pair_count_m», «pair_count_m», denote_unfold] <;> rfl

/-- `def pair_sum_m(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «pair_sum_m» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "sum" [] (blockM ["%d0"] ["k", "v", "%d0"] (do
    let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    var "k"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «pair_sum_m_eq» (call : Callee) : denote call HashMapDelete.«pair_sum_m».body = «pair_sum_m» call := by
  simp only [HashMapDelete.«pair_sum_m», «pair_sum_m», denote_unfold] <;> rfl

end SpinelSem.FromRuby.HashMapDelete.Code
