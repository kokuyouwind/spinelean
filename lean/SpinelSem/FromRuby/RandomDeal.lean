-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/random_deal.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.RandomDeal

open SpinelSem

/-- `class Random__sr_v` の `def initialize(seed = :none)` -/
def Random__sr_v.«initialize» : MethodDef where
  name := "initialize"
  params := ["seed"]
  body := (.seq (.ivarSet "@seed" (.call "Random__sr.whole" [(.var "seed")])) (.ivarSet "@at" (.ite (.binop .eq (.var "seed") (.sym "none")) (.hash [.nil]) (.call "Random__sr.start" [(.ivar "@seed")]))))
  defaults := [(.sym "none")]

/-- `class Random__sr_v` の `def __sr_random_take(way, count)` -/
def Random__sr_v.«__sr_random_take» : MethodDef where
  name := "__sr_random_take"
  params := ["way", "count"]
  body := (.seq (.ite (.binop .eq (.var "count") (.int 0)) (.ret (.arr [])) .nil) (.seq (.ite (.send (.ivar "@at") "key?" [(.var "way")]) .nil (.send (.ivar "@at") "[]=" [(.var "way"), (.arr [(.sendBlock (.range (.int 0) (.send .nil "%conv" [(.str "%array_size"), (.var "count")]) true) "map" [] [] [] (.call "Random__sr.draw" [])), (.hash [.nil])])])) (.seq (.assign "e" (.send (.ivar "@at") "[]" [(.var "way")])) (.seq (.ivarSet "@at" (.send (.var "e") "[]" [(.int 1)])) (.send (.var "e") "[]" [(.int 0)])))))

/-- `class Random__sr_v` の `def __sr_op_to_s()` -/
def Random__sr_v.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := []
  body := (.send .nil "%oom:to_s with the address of an object" [])

/-- `class Random__sr_v` の `def inspect()` -/
def Random__sr_v.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send .nil "%oom:inspect with the address of an object" [])

/-- `class Random__sr_v` -/
def «Random__sr_v» : ClassDef where
  name := "Random__sr_v"
  members := [.defn Random__sr_v.«initialize», .defn Random__sr_v.«__sr_random_take», .defn Random__sr_v.«__sr_op_to_s», .defn Random__sr_v.«inspect»]

/-- `def __sr_text(r)` -/
def «__sr_text» : MethodDef where
  name := "__sr_text"
  params := ["r"]
  body := (.seq (.ite (.isA (.var "r") "Random__sr_v") .nil (.ret (.var "r"))) (.seq (.assign "s" (.send (.var "r") "__sr_op_to_s" [])) (.ite (.isA (.var "s") "String") (.var "s") (.send .nil "%oom:a to_s that does not return a String" []))))

/-- `def __sr_to_s(r)` -/
def «__sr_to_s» : MethodDef where
  name := "__sr_to_s"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Random__sr_v") (.send (.var "r") "__sr_op_to_s" []) (.send (.var "r") "to_s" []))

/-- `def __sr_show(r)` -/
def «__sr_show» : MethodDef where
  name := "__sr_show"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.sendBlock (.var "r") "map" [] ["v"] ["v"] (.call "__sr_show" [(.var "v")])) (.call "__sr_text" [(.var "r")]))

/-- `module Random__sr` の `def self.draw()` -/
def Random__sr.«self.draw» : MethodDef where
  name := "draw"
  params := []
  body := (.seq (.assign "x" (.send (.const "$%random") "shift" [])) (.seq (.ite (.isA (.var "x") "NilClass") (.send .nil "%oom:more random numbers than the input has" []) .nil) (.var "x")))

/-- `module Random__sr` の `def self.whole(seed)` -/
def Random__sr.«self.whole» : MethodDef where
  name := "whole"
  params := ["seed"]
  body := (.seq (.ite (.orOp (.binop .eq (.var "seed") (.sym "none")) (.isA (.var "seed") "Integer")) (.ret (.var "seed")) .nil) (.seq (.ite (.isA (.var "seed") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "seed") "Float") (.send (.var "seed") "finite?" [])) .nil (.send .nil "%oom:a random seed that is not an Integer" [])) (.rescue (.send (.var "seed") "to_i" []) [{ classes := ["RangeError"], var := none }] [(.send .nil "%oom:a random seed that is a Float outside 64 bits" [])]))))

/-- `module Random__sr` の `def self.start(seed)` -/
def Random__sr.«self.start» : MethodDef where
  name := "start"
  params := ["seed"]
  body := (.seq (.ite (.send (.send (.const "$__sr_random_seeds") "[]" [(.int 0)]) "key?" [(.var "seed")]) .nil (.send (.send (.const "$__sr_random_seeds") "[]" [(.int 0)]) "[]=" [(.var "seed"), (.hash [.nil])])) (.send (.send (.const "$__sr_random_seeds") "[]" [(.int 0)]) "[]" [(.var "seed")]))

/-- `module Random__sr` の `def self.main()` -/
def Random__sr.«self.main» : MethodDef where
  name := "main"
  params := []
  body := (.send (.const "$__sr_random_main") "[]" [(.int 0)])

/-- `module Random__sr` の `def self.array(xs, name)` -/
def Random__sr.«self.array» : MethodDef where
  name := "array"
  params := ["xs", "name"]
  body := (.seq (.ite (.isA (.var "xs") "NilClass") (.raiseC "NoMethodError" (.interp [(.str "undefined method '"), (.call "__sr_text" [(.var "name")]), (.str "' for nil")])) .nil) (.seq (.ite (.binop .eq (.call "__sr_to_s" [(.send .nil "%conv" [(.str "%class"), (.var "xs")])]) (.binop .add (.str "Enum") (.str "erator"))) (.raiseC "NoMethodError" (.interp [(.str "undefined method '"), (.call "__sr_text" [(.var "name")]), (.str "' for an instance of "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "xs")])])])) .nil) (.seq (.ite (.isA (.var "xs") "Array") .nil (.send .nil "%oom:a random choice from a value that is not an Array" [])) (.var "xs"))))

/-- `module Random__sr` の `def self.source(g)` -/
def Random__sr.«self.source» : MethodDef where
  name := "source"
  params := ["g"]
  body := (.seq (.ite (.isA (.var "g") "Random__sr_v") .nil (.send .nil "%oom:random: with a value that is not a Random" [])) (.var "g"))

/-- `module Random__sr` の `def self.order(g, way, n, k)` -/
def Random__sr.«self.order» : MethodDef where
  name := "order"
  params := ["g", "way", "n", "k"]
  body := (.seq (.assign "xs" (.sendBlock (.range (.int 0) (.send .nil "%conv" [(.str "%array_size"), (.var "n")]) true) "map" [] ["i"] ["i"] (.var "i"))) (.seq (.assign "at" (.send (.var "g") "__sr_random_take" [(.var "way"), (.ite (.binop .lt (.var "k") (.var "n")) (.var "k") (.send (.arr [(.binop .sub (.var "n") (.int 1)), (.int 0)]) "%lit_max" []))])) (.seq (.sendBlock (.var "at") "each_with_index" [] ["x", "i"] ["x", "i", "j", "v"] (.seq (.assign "j" (.binop .add (.var "i") (.binop .mod (.var "x") (.binop .sub (.var "n") (.var "i"))))) (.seq (.assign "v" (.send (.var "xs") "[]" [(.var "i")])) (.seq (.send (.var "xs") "[]=" [(.var "i"), (.send (.var "xs") "[]" [(.var "j")])]) (.send (.var "xs") "[]=" [(.var "j"), (.var "v")]))))) (.send (.var "xs") "take" [(.var "k")]))))

/-- `module Random__sr` の `def self.shuffle(list, g)` -/
def Random__sr.«self.shuffle» : MethodDef where
  name := "shuffle"
  params := ["list", "g"]
  body := (.seq (.assign "xs" (.call "Random__sr.array" [(.var "list"), (.str "shuffle")])) (.sendBlock (.call "Random__sr.order" [(.call "Random__sr.source" [(.var "g")]), (.interp [(.str "s"), (.call "__sr_text" [(.send (.var "xs") "size" [])])]), (.send (.var "xs") "size" []), (.send (.var "xs") "size" [])]) "map" [] ["i"] ["i"] (.send (.var "xs") "[]" [(.var "i")])))

/-- `module Random__sr` -/
def «Random__sr» : ClassDef where
  name := "Random__sr"
  members := []
  isModule := true
  smethods := [Random__sr.«self.draw», Random__sr.«self.whole», Random__sr.«self.start», Random__sr.«self.main», Random__sr.«self.array», Random__sr.«self.source», Random__sr.«self.order», Random__sr.«self.shuffle»]

/-- `def deal(cards, size)` -/
def «deal» : MethodDef where
  name := "deal"
  params := ["cards", "size"]
  body := (.send (.send (.call "Random__sr.shuffle" [(.var "cards"), (.call "Random__sr.main" [])]) "each_slice" [(.var "size")]) "to_a" [])

/-- `tests/programs/random_deal.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数・乱数を作る整数の列）。 -/
def programWith (input : ProgramInput) : Program := [
  .classDef «Random__sr_v»,
  .defn «__sr_text»,
  .defn «__sr_to_s»,
  .defn «__sr_show»,
  .classDef «Random__sr»,
  .expr (.seq (.constSet "$__sr_random_seeds" (.arr [.nil])) (.seq (.constSet "$__sr_random_main" (.arr [.nil])) (.seq (.constSet "ARGV" (.arr (input.args.map .str))) (.seq (.constSet "$%random" (.arr (input.random.map fun (n : Nat) => .int n))) (.send (.const "$__sr_random_seeds") "[]=" [(.int 0), (.hash [.nil])]))))),
  .expr (.send (.const "$__sr_random_main") "[]=" [(.int 0), (.new "Random__sr_v" [])]),
  .defn «deal»,
  .expr (.ite (.send (.const "ARGV") "empty?" []) (.puts [(.str "usage: random_deal SIZE")]) (.seq (.assign "hands" (.call "deal" [(.arr [(.int 1), (.int 2), (.int 3), (.int 4)]), (.send (.send (.const "ARGV") "[]" [(.int 0)]) "to_i" [])])) (.seq (.pOut [(.sendBlock (.ite (.isA (.assign "%sym0" (.var "hands")) "Enumerator") (.send (.var "%sym0") "%sym_ok" []) (.var "%sym0")) "map" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "size" []))]) (.pOut [(.send (.send (.var "hands") "flatten" []) "sort" [])]))))]

/-- `tests/programs/random_deal.rb` を、引数も標準入力も環境変数もなしで、乱数の列を渡さずに起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.RandomDeal

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RandomDeal.Code

open SpinelSem

/-- `class Random__sr_v` の `def initialize(seed = :none)` を翻訳した Lean のコード。 -/
def Random__sr_v.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@seed" (← call "Random__sr.whole" [← var "seed"])
  ivarSet "@at" (← (if (← binop .eq (← var "seed") (← symLit "none")).truthy then (do hashLit [.nil]) else (do call "Random__sr.start" [← ivar "@seed"])))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr_v.«initialize_eq» (call : Callee) : denote call RandomDeal.Random__sr_v.«initialize».body = Random__sr_v.«initialize» call := by
  simp only [RandomDeal.Random__sr_v.«initialize», Random__sr_v.«initialize», denote_unfold] <;> rfl

/-- `class Random__sr_v` の `def __sr_random_take(way, count)` を翻訳した Lean のコード。 -/
def Random__sr_v.«__sr_random_take» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .eq (← var "count") (← lit 0)).truthy then (do
      returnM (← arrLit [])
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← ivar "@at") "key?" [← var "way"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@at") "[]=" [← var "way", ← arrLit [← sendBlock call (← rangeM true (← lit 0) (← dispatch call .nil "%conv" [← strLit "%array_size", ← var "count"])) "map" [] (blockM [] [] (do
        call "Random__sr.draw" []
      )), ← hashLit [.nil]]]
    )
  let _ ← assign "e" (← dispatch call (← ivar "@at") "[]" [← var "way"])
  let _ ← ivarSet "@at" (← dispatch call (← var "e") "[]" [← lit 1])
  dispatch call (← var "e") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr_v.«__sr_random_take_eq» (call : Callee) : denote call RandomDeal.Random__sr_v.«__sr_random_take».body = Random__sr_v.«__sr_random_take» call := by
  simp only [RandomDeal.Random__sr_v.«__sr_random_take», Random__sr_v.«__sr_random_take», denote_unfold] <;> rfl

/-- `class Random__sr_v` の `def __sr_op_to_s()` を翻訳した Lean のコード。 -/
def Random__sr_v.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:to_s with the address of an object" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr_v.«__sr_op_to_s_eq» (call : Callee) : denote call RandomDeal.Random__sr_v.«__sr_op_to_s».body = Random__sr_v.«__sr_op_to_s» call := by
  simp only [RandomDeal.Random__sr_v.«__sr_op_to_s», Random__sr_v.«__sr_op_to_s», denote_unfold] <;> rfl

/-- `class Random__sr_v` の `def inspect()` を翻訳した Lean のコード。 -/
def Random__sr_v.«inspect» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:inspect with the address of an object" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr_v.«inspect_eq» (call : Callee) : denote call RandomDeal.Random__sr_v.«inspect».body = Random__sr_v.«inspect» call := by
  simp only [RandomDeal.Random__sr_v.«inspect», Random__sr_v.«inspect», denote_unfold] <;> rfl

/-- `def __sr_text(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_text» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Random__sr_v" (← var "r")).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "r")
    )
  let _ ← assign "s" (← dispatch call (← var "r") "__sr_op_to_s" [])
  if (← isAM "String" (← var "s")).truthy then
    var "s"
  else
    dispatch call .nil "%oom:a to_s that does not return a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_text_eq» (call : Callee) : denote call RandomDeal.«__sr_text».body = «__sr_text» call := by
  simp only [RandomDeal.«__sr_text», «__sr_text», denote_unfold] <;> rfl

/-- `def __sr_to_s(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_to_s» (call : Callee) : RubyM Value := do
  if (← isAM "Random__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_to_s" []
  else
    dispatch call (← var "r") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_to_s_eq» (call : Callee) : denote call RandomDeal.«__sr_to_s».body = «__sr_to_s» call := by
  simp only [RandomDeal.«__sr_to_s», «__sr_to_s», denote_unfold] <;> rfl

/-- `def __sr_show(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_show» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    sendBlock call (← var "r") "map" [] (blockM ["v"] ["v"] (do
      call "__sr_show" [← var "v"]
    ))
  else
    call "__sr_text" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_show_eq» (call : Callee) : denote call RandomDeal.«__sr_show».body = «__sr_show» call := by
  simp only [RandomDeal.«__sr_show», «__sr_show», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.draw()` を翻訳した Lean のコード。 -/
def Random__sr.«self.draw» (call : Callee) : RubyM Value := do
  let _ ← assign "x" (← dispatch call (← constM "$%random") "shift" [])
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      dispatch call .nil "%oom:more random numbers than the input has" []
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.draw_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.draw».body = Random__sr.«self.draw» call := by
  simp only [RandomDeal.Random__sr.«self.draw», Random__sr.«self.draw», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.whole(seed)` を翻訳した Lean のコード。 -/
def Random__sr.«self.whole» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binop .eq (← var "seed") (← symLit "none")) (do isAM "Integer" (← var "seed"))).truthy then (do
      returnM (← var "seed")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "seed")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of String into Integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Float" (← var "seed")) (do dispatch call (← var "seed") "finite?" [])).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a random seed that is not an Integer" []
    )
  rescueM (do
    dispatch call (← var "seed") "to_i" []
  ) [{ classes := ["RangeError"], var := none }] [
    (do
      dispatch call .nil "%oom:a random seed that is a Float outside 64 bits" []
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.whole_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.whole».body = Random__sr.«self.whole» call := by
  simp only [RandomDeal.Random__sr.«self.whole», Random__sr.«self.whole», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.start(seed)` を翻訳した Lean のコード。 -/
def Random__sr.«self.start» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← dispatch call (← constM "$__sr_random_seeds") "[]" [← lit 0]) "key?" [← var "seed"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← dispatch call (← constM "$__sr_random_seeds") "[]" [← lit 0]) "[]=" [← var "seed", ← hashLit [.nil]]
    )
  dispatch call (← dispatch call (← constM "$__sr_random_seeds") "[]" [← lit 0]) "[]" [← var "seed"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.start_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.start».body = Random__sr.«self.start» call := by
  simp only [RandomDeal.Random__sr.«self.start», Random__sr.«self.start», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.main()` を翻訳した Lean のコード。 -/
def Random__sr.«self.main» (call : Callee) : RubyM Value := do
  dispatch call (← constM "$__sr_random_main") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.main_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.main».body = Random__sr.«self.main» call := by
  simp only [RandomDeal.Random__sr.«self.main», Random__sr.«self.main», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.array(xs, name)` を翻訳した Lean のコード。 -/
def Random__sr.«self.array» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "xs")).truthy then (do
      raiseCM "NoMethodError" (← interp [← strLit "undefined method '", ← call "__sr_text" [← var "name"], ← strLit "' for nil"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← call "__sr_to_s" [← dispatch call .nil "%conv" [← strLit "%class", ← var "xs"]]) (← binop .add (← strLit "Enum") (← strLit "erator"))).truthy then (do
      raiseCM "NoMethodError" (← interp [← strLit "undefined method '", ← call "__sr_text" [← var "name"], ← strLit "' for an instance of ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "xs"]]])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Array" (← var "xs")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a random choice from a value that is not an Array" []
    )
  var "xs"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.array_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.array».body = Random__sr.«self.array» call := by
  simp only [RandomDeal.Random__sr.«self.array», Random__sr.«self.array», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.source(g)` を翻訳した Lean のコード。 -/
def Random__sr.«self.source» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Random__sr_v" (← var "g")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:random: with a value that is not a Random" []
    )
  var "g"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.source_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.source».body = Random__sr.«self.source» call := by
  simp only [RandomDeal.Random__sr.«self.source», Random__sr.«self.source», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.order(g, way, n, k)` を翻訳した Lean のコード。 -/
def Random__sr.«self.order» (call : Callee) : RubyM Value := do
  let _ ← assign "xs" (← sendBlock call (← rangeM true (← lit 0) (← dispatch call .nil "%conv" [← strLit "%array_size", ← var "n"])) "map" [] (blockM ["i"] ["i"] (do
    var "i"
  )))
  let _ ← assign "at" (← dispatch call (← var "g") "__sr_random_take" [← var "way", ← (if (← binop .lt (← var "k") (← var "n")).truthy then (do var "k") else (do dispatch call (← arrLit [← binop .sub (← var "n") (← lit 1), ← lit 0]) "%lit_max" []))])
  let _ ← sendBlock call (← var "at") "each_with_index" [] (blockM ["x", "i"] ["x", "i", "j", "v"] (do
    let _ ← assign "j" (← binop .add (← var "i") (← binop .mod (← var "x") (← binop .sub (← var "n") (← var "i"))))
    let _ ← assign "v" (← dispatch call (← var "xs") "[]" [← var "i"])
    let _ ← dispatch call (← var "xs") "[]=" [← var "i", ← dispatch call (← var "xs") "[]" [← var "j"]]
    dispatch call (← var "xs") "[]=" [← var "j", ← var "v"]
  ))
  dispatch call (← var "xs") "take" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.order_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.order».body = Random__sr.«self.order» call := by
  simp only [RandomDeal.Random__sr.«self.order», Random__sr.«self.order», denote_unfold] <;> rfl

/-- `module Random__sr` の `def self.shuffle(list, g)` を翻訳した Lean のコード。 -/
def Random__sr.«self.shuffle» (call : Callee) : RubyM Value := do
  let _ ← assign "xs" (← call "Random__sr.array" [← var "list", ← strLit "shuffle"])
  sendBlock call (← call "Random__sr.order" [← call "Random__sr.source" [← var "g"], ← interp [← strLit "s", ← call "__sr_text" [← dispatch call (← var "xs") "size" []]], ← dispatch call (← var "xs") "size" [], ← dispatch call (← var "xs") "size" []]) "map" [] (blockM ["i"] ["i"] (do
    dispatch call (← var "xs") "[]" [← var "i"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Random__sr.«self.shuffle_eq» (call : Callee) : denote call RandomDeal.Random__sr.«self.shuffle».body = Random__sr.«self.shuffle» call := by
  simp only [RandomDeal.Random__sr.«self.shuffle», Random__sr.«self.shuffle», denote_unfold] <;> rfl

/-- `def deal(cards, size)` を翻訳した Lean のコード（引数はローカル変数 `cards`, `size`）。 -/
def «deal» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← call "Random__sr.shuffle" [← var "cards", ← call "Random__sr.main" []]) "each_slice" [← var "size"]) "to_a" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «deal_eq» (call : Callee) : denote call RandomDeal.«deal».body = «deal» call := by
  simp only [RandomDeal.«deal», «deal», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RandomDeal.Code
