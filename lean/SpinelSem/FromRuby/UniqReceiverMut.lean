-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/uniq_receiver_mut.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.UniqReceiverMut

open SpinelSem

/-- `def hash_uniq_zero_next(h)` -/
def «hash_uniq_zero_next» : MethodDef where
  name := "hash_uniq_zero_next"
  params := ["h"]
  body := (.seq (.assign "r" (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.ite (.send (.var "h") "key?" [(.binop .add (.var "k") (.int 1))]) (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 1)), (.int 0)]) .nil) (.var "v")))) (.arr [(.var "r"), (.var "h")]))

/-- `def hash_uniq_double(h)` -/
def «hash_uniq_double» : MethodDef where
  name := "hash_uniq_double"
  params := ["h"]
  body := (.seq (.assign "r" (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "[]=" [(.var "k"), (.binop .mul (.var "v") (.int 2))]) (.binop .mod (.var "v") (.int 3))))) (.arr [(.var "r"), (.var "h")]))

/-- `def hash_uniq_add_key(h)` -/
def «hash_uniq_add_key» : MethodDef where
  name := "hash_uniq_add_key"
  params := ["h"]
  body := (.rescue (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 100)), (.var "v")]) (.var "v"))) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.seq (.send (.var "h") "[]=" [(.int 0), (.int (-1))]) (.arr [(.send (.var "e") "message" []), (.var "h")]))])

/-- `def hash_uniq_raise(h)` -/
def «hash_uniq_raise» : MethodDef where
  name := "hash_uniq_raise"
  params := ["h"]
  body := (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.send (.var "h") "[]=" [(.binop .add (.var "k") (.int 100)), (.var "v")]) (.var "v")))

/-- `def hash_uniq_add_first(h)` -/
def «hash_uniq_add_first» : MethodDef where
  name := "hash_uniq_add_first"
  params := ["h"]
  body := (.seq (.assign "calls" (.int 0)) (.rescue (.sendBlock (.var "h") "uniq" [] ["k", "v"] ["k", "v"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.seq (.ite (.binop .eq (.var "calls") (.int 2)) (.send (.var "h") "[]=" [(.str "new"), (.int 1)]) .nil) (.var "v")))) [{ classes := ["RuntimeError"], var := none }] [(.var "calls")]))

/-- `class Bag` の `def initialize(xs)` -/
def Bag.«initialize» : MethodDef where
  name := "initialize"
  params := ["xs"]
  body := (.ivarSet "@xs" (.var "xs"))

/-- `class Bag` の `def each()` -/
def Bag.«each» : MethodDef where
  name := "each"
  params := []
  body := (.sendBlock (.ivar "@xs") "each" [] ["x"] ["x"] (.yield [(.var "x")]))

/-- `class Bag` の `def push(x)` -/
def Bag.«push» : MethodDef where
  name := "push"
  params := ["x"]
  body := (.send (.ivar "@xs") "<<" [(.var "x")])

/-- `class Bag` の `def pop()` -/
def Bag.«pop» : MethodDef where
  name := "pop"
  params := []
  body := (.send (.ivar "@xs") "pop" [])

/-- `class Bag` の `def items()` -/
def Bag.«items» : MethodDef where
  name := "items"
  params := []
  body := (.ivar "@xs")

/-- `class Bag` -/
def «Bag» : ClassDef where
  name := "Bag"
  members := [.defn Bag.«initialize», .defn Bag.«each», .defn Bag.«push», .defn Bag.«pop», .defn Bag.«items»]
  includes := ["Enumerable"]

/-- `def bag_uniq_pop(b)` -/
def «bag_uniq_pop» : MethodDef where
  name := "bag_uniq_pop"
  params := ["b"]
  body := (.seq (.assign "r" (.sendBlock (.var "b") "uniq" [] ["x"] ["x"] (.seq (.send (.var "b") "pop" []) (.var "x")))) (.arr [(.var "r"), (.send (.var "b") "items" [])]))

/-- `def bag_uniq_grow(b)` -/
def «bag_uniq_grow» : MethodDef where
  name := "bag_uniq_grow"
  params := ["b"]
  body := (.seq (.assign "r" (.sendBlock (.var "b") "uniq" [] ["x"] ["x"] (.seq (.ite (.binop .lt (.var "x") (.int 10)) (.send (.var "b") "push" [(.binop .mul (.var "x") (.int 10))]) .nil) (.binop .mod (.var "x") (.int 4))))) (.arr [(.var "r"), (.send (.var "b") "items" [])]))

/-- `def bag_uniq_raise(b)` -/
def «bag_uniq_raise» : MethodDef where
  name := "bag_uniq_raise"
  params := ["b"]
  body := (.seq (.assign "calls" (.int 0)) (.rescue (.sendBlock (.var "b") "uniq" [] ["x"] ["x"] (.seq (.assign "calls" (.binop .add (.var "calls") (.int 1))) (.seq (.ite (.binop .gt (.var "x") (.int 2)) (.raiseV (.str "stop")) .nil) (.var "x")))) [{ classes := ["RuntimeError"], var := none }] [(.var "calls")]))

/-- `tests/programs/uniq_receiver_mut.rb` のプログラム全体。 -/
def program : Program := [
  .defn «hash_uniq_zero_next»,
  .defn «hash_uniq_double»,
  .defn «hash_uniq_add_key»,
  .defn «hash_uniq_raise»,
  .defn «hash_uniq_add_first»,
  .classDef «Bag»,
  .defn «bag_uniq_pop»,
  .defn «bag_uniq_grow»,
  .defn «bag_uniq_raise»,
  .expr (.pOut [(.call "hash_uniq_zero_next" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20), (.int 3), (.int 30), (.int 4), (.int 0)])])]),
  .expr (.pOut [(.call "hash_uniq_zero_next" [(.hash [.nil, (.int 7), (.int 1)])])]),
  .expr (.pOut [(.call "hash_uniq_double" [(.hash [.nil, (.int 1), (.int 3), (.int 2), (.int 4), (.int 3), (.int 6), (.int 4), (.int 7)])])]),
  .expr (.pOut [(.call "hash_uniq_add_key" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20)])])]),
  .expr (.rescue (.call "hash_uniq_raise" [(.hash [.nil, (.int 1), (.int 10), (.int 2), (.int 20)])]) [{ classes := ["RuntimeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.call "hash_uniq_add_first" [(.hash [.nil, (.int 1), (.int 1), (.int 2), (.int 2), (.int 3), (.int 3)])])]),
  .expr (.pOut [(.call "hash_uniq_add_first" [(.hash [.nil, (.int 1), (.int 1)])])]),
  .expr (.pOut [(.call "bag_uniq_pop" [(.new "Bag" [(.arr [(.int 1), (.int 2), (.int 1), (.int 3), (.int 2)])])])]),
  .expr (.pOut [(.call "bag_uniq_grow" [(.new "Bag" [(.arr [(.int 1), (.int 5), (.int 12)])])])]),
  .expr (.pOut [(.call "bag_uniq_raise" [(.new "Bag" [(.arr [(.int 1), (.int 2), (.int 3), (.int 1)])])])])]

end SpinelSem.FromRuby.UniqReceiverMut

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.UniqReceiverMut.Code

open SpinelSem

/-- `def hash_uniq_zero_next(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_zero_next» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← if (← dispatch call (← var "h") "key?" [← binop .add (← var "k") (← lit 1)]).truthy then (do
        dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 1), ← lit 0]
      ) else (do
        pure .nil
      )
    var "v"
  )))
  arrLit [← var "r", ← var "h"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_zero_next_eq» (call : Callee) : denote call UniqReceiverMut.«hash_uniq_zero_next».body = «hash_uniq_zero_next» call := by
  simp only [UniqReceiverMut.«hash_uniq_zero_next», «hash_uniq_zero_next», denote_unfold] <;> rfl

/-- `def hash_uniq_double(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_double» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "[]=" [← var "k", ← binop .mul (← var "v") (← lit 2)]
    binop .mod (← var "v") (← lit 3)
  )))
  arrLit [← var "r", ← var "h"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_double_eq» (call : Callee) : denote call UniqReceiverMut.«hash_uniq_double».body = «hash_uniq_double» call := by
  simp only [UniqReceiverMut.«hash_uniq_double», «hash_uniq_double», denote_unfold] <;> rfl

/-- `def hash_uniq_add_key(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_add_key» (call : Callee) : RubyM Value := do
  rescueM (do
    sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
      let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
      var "v"
    ))
  ) [{ classes := ["RuntimeError"], var := some (.var "e") }] [
    (do
      let _ ← dispatch call (← var "h") "[]=" [← lit 0, ← lit (-1)]
      arrLit [← dispatch call (← var "e") "message" [], ← var "h"]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_add_key_eq» (call : Callee) : denote call UniqReceiverMut.«hash_uniq_add_key».body = «hash_uniq_add_key» call := by
  simp only [UniqReceiverMut.«hash_uniq_add_key», «hash_uniq_add_key», denote_unfold] <;> rfl

/-- `def hash_uniq_raise(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_raise» (call : Callee) : RubyM Value := do
  sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
    var "v"
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_raise_eq» (call : Callee) : denote call UniqReceiverMut.«hash_uniq_raise».body = «hash_uniq_raise» call := by
  simp only [UniqReceiverMut.«hash_uniq_raise», «hash_uniq_raise», denote_unfold] <;> rfl

/-- `def hash_uniq_add_first(h)` を翻訳した Lean のコード（引数はローカル変数 `h`）。 -/
def «hash_uniq_add_first» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  rescueM (do
    sendBlock call (← var "h") "uniq" [] (blockM ["k", "v"] ["k", "v"] (do
      let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
      let _ ← if (← binop .eq (← var "calls") (← lit 2)).truthy then (do
          dispatch call (← var "h") "[]=" [← strLit "new", ← lit 1]
        ) else (do
          pure .nil
        )
      var "v"
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      var "calls"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «hash_uniq_add_first_eq» (call : Callee) : denote call UniqReceiverMut.«hash_uniq_add_first».body = «hash_uniq_add_first» call := by
  simp only [UniqReceiverMut.«hash_uniq_add_first», «hash_uniq_add_first», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Bag` の `def initialize(xs)` を翻訳した Lean のコード。 -/
def Bag.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@xs" (← var "xs")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«initialize_eq» (call : Callee) : denote call UniqReceiverMut.Bag.«initialize».body = Bag.«initialize» call := by
  simp only [UniqReceiverMut.Bag.«initialize», Bag.«initialize», denote_unfold] <;> rfl

/-- `class Bag` の `def each()` を翻訳した Lean のコード。 -/
def Bag.«each» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@xs") "each" [] (blockM ["x"] ["x"] (do
    yieldM [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«each_eq» (call : Callee) : denote call UniqReceiverMut.Bag.«each».body = Bag.«each» call := by
  simp only [UniqReceiverMut.Bag.«each», Bag.«each», denote_unfold] <;> rfl

/-- `class Bag` の `def push(x)` を翻訳した Lean のコード。 -/
def Bag.«push» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@xs") "<<" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«push_eq» (call : Callee) : denote call UniqReceiverMut.Bag.«push».body = Bag.«push» call := by
  simp only [UniqReceiverMut.Bag.«push», Bag.«push», denote_unfold] <;> rfl

/-- `class Bag` の `def pop()` を翻訳した Lean のコード。 -/
def Bag.«pop» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@xs") "pop" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«pop_eq» (call : Callee) : denote call UniqReceiverMut.Bag.«pop».body = Bag.«pop» call := by
  simp only [UniqReceiverMut.Bag.«pop», Bag.«pop», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Bag` の `def items()` を翻訳した Lean のコード。 -/
def Bag.«items» (call : Callee) : RubyM Value := do
  ivar "@xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Bag.«items_eq» (call : Callee) : denote call UniqReceiverMut.Bag.«items».body = Bag.«items» call := by
  simp only [UniqReceiverMut.Bag.«items», Bag.«items», denote_unfold] <;> rfl

/-- `def bag_uniq_pop(b)` を翻訳した Lean のコード（引数はローカル変数 `b`）。 -/
def «bag_uniq_pop» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "b") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "b") "pop" []
    var "x"
  )))
  arrLit [← var "r", ← dispatch call (← var "b") "items" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bag_uniq_pop_eq» (call : Callee) : denote call UniqReceiverMut.«bag_uniq_pop».body = «bag_uniq_pop» call := by
  simp only [UniqReceiverMut.«bag_uniq_pop», «bag_uniq_pop», denote_unfold] <;> rfl

/-- `def bag_uniq_grow(b)` を翻訳した Lean のコード（引数はローカル変数 `b`）。 -/
def «bag_uniq_grow» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← sendBlock call (← var "b") "uniq" [] (blockM ["x"] ["x"] (do
    let _ ← if (← binop .lt (← var "x") (← lit 10)).truthy then (do
        dispatch call (← var "b") "push" [← binop .mul (← var "x") (← lit 10)]
      ) else (do
        pure .nil
      )
    binop .mod (← var "x") (← lit 4)
  )))
  arrLit [← var "r", ← dispatch call (← var "b") "items" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bag_uniq_grow_eq» (call : Callee) : denote call UniqReceiverMut.«bag_uniq_grow».body = «bag_uniq_grow» call := by
  simp only [UniqReceiverMut.«bag_uniq_grow», «bag_uniq_grow», denote_unfold] <;> rfl

/-- `def bag_uniq_raise(b)` を翻訳した Lean のコード（引数はローカル変数 `b`）。 -/
def «bag_uniq_raise» (call : Callee) : RubyM Value := do
  let _ ← assign "calls" (← lit 0)
  rescueM (do
    sendBlock call (← var "b") "uniq" [] (blockM ["x"] ["x"] (do
      let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
      let _ ← if (← binop .gt (← var "x") (← lit 2)).truthy then (do
          raiseVM (← strLit "stop")
        ) else (do
          pure .nil
        )
      var "x"
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      var "calls"
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «bag_uniq_raise_eq» (call : Callee) : denote call UniqReceiverMut.«bag_uniq_raise».body = «bag_uniq_raise» call := by
  simp only [UniqReceiverMut.«bag_uniq_raise», «bag_uniq_raise», denote_unfold] <;> rfl

end SpinelSem.FromRuby.UniqReceiverMut.Code
