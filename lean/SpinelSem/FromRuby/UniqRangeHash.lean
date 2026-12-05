-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/uniq_range_hash.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UniqRangeHash

open SpinelSem

/-- `def range_batch_heads(lo, hi, k)` -/
def «range_batch_heads» : MethodDef where
  name := "range_batch_heads"
  params := ["lo", "hi", "k"]
  body := (.seq (.assign "i" (.int 0)) (.sendBlock (.range (.var "lo") (.var "hi") false) "uniq" [] ["x"] ["x"] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.binop .div (.binop .sub (.var "i") (.int 1)) (.var "k")))))

/-- `def range_uniq_mod_count(lo, hi)` -/
def «range_uniq_mod_count» : MethodDef where
  name := "range_uniq_mod_count"
  params := ["lo", "hi"]
  body := (.seq (.assign "calls" (.int 0)) (.seq (.assign "r" (.sendBlock (.range (.var "lo") (.var "hi") true) "uniq" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .mod (.var "x") (.int 3))))) (.arr [(.var "r"), (.var "calls")])))

/-- `def hash_uniq_seen(h)` -/
def «hash_uniq_seen» : MethodDef where
  name := "hash_uniq_seen"
  params := ["h"]
  body := (.seq (.assign "seen" (.arr [])) (.seq (.assign "r" (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "seen") "<<" [(.var "k")]) (.var "v")))) (.arr [(.var "r"), (.var "seen")])))

/-- `def hash_uniq_logged(h)` -/
def «hash_uniq_logged» : MethodDef where
  name := "hash_uniq_logged"
  params := ["h"]
  body := (.seq (.assign "n" (.int 0)) (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.puts [(.interp [(.var "k"), (.str "="), (.var "v")])]) (.seq (.assign "n" (.binop .add (.var "n") (.int 1))) (.binop .div (.var "n") (.int 2))))))

/-- `class Trio` の `def initialize(a, b, c)` -/
def Trio.«initialize» : MethodDef where
  name := "initialize"
  params := ["a", "b", "c"]
  body := (.seq (.ivarSet "@a" (.var "a")) (.seq (.ivarSet "@b" (.var "b")) (.ivarSet "@c" (.var "c"))))

/-- `class Trio` の `def each()` -/
def Trio.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.yield [(.ivar "@a")]) (.seq (.yield [(.ivar "@b")]) (.yield [(.ivar "@c")])))

/-- `class Trio` -/
def «Trio» : ClassDef where
  name := "Trio"
  members := [.defn Trio.«initialize», .defn Trio.«each»]
  includes := ["Enumerable"]

/-- `def trio_uniq_count(t)` -/
def «trio_uniq_count» : MethodDef where
  name := "trio_uniq_count"
  params := ["t"]
  body := (.seq (.assign "calls" (.int 0)) (.seq (.assign "r" (.sendBlock (.var "t") "uniq" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.binop .mod (.var "x") (.int 2))))) (.arr [(.var "r"), (.var "calls")])))

/-- `tests/programs/uniq_range_hash.rb` のプログラム全体。 -/
def program : Program := [
  .defn «range_batch_heads»,
  .defn «range_uniq_mod_count»,
  .defn «hash_uniq_seen»,
  .defn «hash_uniq_logged»,
  .classDef «Trio»,
  .defn «trio_uniq_count»,
  .expr (.pOut [(.call "range_batch_heads" [(.int 1), (.int 7), (.int 3)])]),
  .expr (.pOut [(.call "range_batch_heads" [(.int 5), (.int 6), (.int 1)])]),
  .expr (.pOut [(.call "range_uniq_mod_count" [(.int 4), (.int 10)])]),
  .expr (.pOut [(.call "range_uniq_mod_count" [(.int 3), (.int 3)])]),
  .expr (.pOut [(.call "range_uniq_mod_count" [(.int 7), (.int 8)])]),
  .expr (.pOut [(.call "hash_uniq_seen" [(.hash [.nil, (.int 1), (.str "a"), (.int 2), (.str "b"), (.int 3), (.str "a"), (.int 4), (.str "c")])])]),
  .expr (.pOut [(.call "hash_uniq_seen" [(.hash [.nil, (.str "x"), (.int 1), (.str "y"), (.int 1)])])]),
  .expr (.pOut [(.call "hash_uniq_seen" [(.hash [.nil, (.int 5), .nil])])]),
  .expr (.pOut [(.call "hash_uniq_logged" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 40)])])]),
  .expr (.pOut [(.call "trio_uniq_count" [(.new "Trio" [(.int 3), (.int 5), (.int 4)])])])]

end SpinelSem.FromRuby.UniqRangeHash

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UniqRangeHash.Code

open SpinelSem

/-- `def range_batch_heads(lo, hi, k)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`, `k`）。 -/
def «range_batch_heads» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  sendBlock call (← rangeM false (← var "lo") (← var "hi")) "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    binop .div (← binop .sub (← var "i") (← lit 1)) (← var "k")
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_batch_heads_eq» (call : Callee) : denote call UniqRangeHash.«range_batch_heads».body = «range_batch_heads» call := by
  simp only [UniqRangeHash.«range_batch_heads», «range_batch_heads», denote_unfold] <;> rfl

/-- `def range_uniq_mod_count(lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `lo`, `hi`）。 -/
def «range_uniq_mod_count» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  let _ ← assign "r" (← sendBlock call (← rangeM true (← var "lo") (← var "hi")) "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
    binop .mod (← var "x") (← lit 3)
  )))
  arrLit [← var "r", ← var "calls"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «range_uniq_mod_count_eq» (call : Callee) : denote call UniqRangeHash.«range_uniq_mod_count».body = «range_uniq_mod_count» call := by
  simp only [UniqRangeHash.«range_uniq_mod_count», «range_uniq_mod_count», denote_unfold] <;> rfl

/-- `def hash_uniq_seen(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_seen» (call : Callee) : RubyM Value := do
  let _ ← assign "seen" (← arrLit [])
  let _ ← assign "r" (← sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "seen") "<<" [← var "k"]
    var "v"
  )))
  arrLit [← var "r", ← var "seen"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_seen_eq» (call : Callee) : denote call UniqRangeHash.«hash_uniq_seen».body = «hash_uniq_seen» call := by
  simp only [UniqRangeHash.«hash_uniq_seen», «hash_uniq_seen», denote_unfold] <;> rfl

/-- `def hash_uniq_logged(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_logged» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← puts [← interp [← var "k", ← strLit "=", ← var "v"]]
    let _ ← assign "n" (← binop .add (← var "n") (← lit 1))
    binop .div (← var "n") (← lit 2)
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_logged_eq» (call : Callee) : denote call UniqRangeHash.«hash_uniq_logged».body = «hash_uniq_logged» call := by
  simp only [UniqRangeHash.«hash_uniq_logged», «hash_uniq_logged», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Trio` の `def initialize(a, b, c)` を翻訳した Lean のコード。 -/
def Trio.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@a" (← var "a")
  let _ ← ivarSet "@b" (← var "b")
  ivarSet "@c" (← var "c")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«initialize_eq» (call : Callee) : denote call UniqRangeHash.Trio.«initialize».body = Trio.«initialize» call := by
  simp only [UniqRangeHash.Trio.«initialize», Trio.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Trio` の `def each()` を翻訳した Lean のコード。 -/
def Trio.«each» (call : Callee) : RubyM Value := do
  let _ ← yieldM [← ivar "@a"]
  let _ ← yieldM [← ivar "@b"]
  yieldM [← ivar "@c"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Trio.«each_eq» (call : Callee) : denote call UniqRangeHash.Trio.«each».body = Trio.«each» call := by
  simp only [UniqRangeHash.Trio.«each», Trio.«each», denote_unfold] <;> rfl

/-- `def trio_uniq_count(t)` を翻訳した Lean のコード（引数はローカル変数 `t`）。 -/
def «trio_uniq_count» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  let _ ← assign "r" (← sendBlock call (← var "t") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
    binop .mod (← var "x") (← lit 2)
  )))
  arrLit [← var "r", ← var "calls"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «trio_uniq_count_eq» (call : Callee) : denote call UniqRangeHash.«trio_uniq_count».body = «trio_uniq_count» call := by
  simp only [UniqRangeHash.«trio_uniq_count», «trio_uniq_count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UniqRangeHash.Code
