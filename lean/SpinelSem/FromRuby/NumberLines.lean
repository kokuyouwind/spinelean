-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/number_lines.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.NumberLines

open SpinelSem

/-- `def __sr_stored_map_bang(r)` -/
def «__sr_stored_map_bang» : MethodDef where
  name := "__sr_stored_map_bang"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.new "Stored__sr_v" [(.var "r"), (.str "map!"), .nil]) (.send (.var "r") "map!" []))

/-- `class Stored__sr_v` の `def initialize(from, name, n)` -/
def Stored__sr_v.«initialize» : MethodDef where
  name := "initialize"
  params := ["from", "name", "n"]
  body := (.seq (.ivarSet "@from" (.var "from")) (.seq (.ivarSet "@name" (.var "name")) (.seq (.ivarSet "@label" (.ite (.andOp (.send (.arr [(.str "with_index"), (.str "each_slice"), (.str "each_cons")]) "include?" [(.var "name")]) (.binop .ne (.var "n") (.sym "__sr_unset"))) (.send (.var "n") "inspect" []) .nil)) (.seq (.ivarSet "@n" (.ite (.binop .eq (.var "n") (.sym "__sr_unset")) (.int 0) (.var "n"))) (.seq (.ivarSet "@at" (.int 0)) (.seq (.ivarSet "@items" .nil) (.seq (.assign "under" (.isA (.var "from") "Stored__sr_v")) (.seq (.ivarSet "@changing" (.ite (.var "under") (.send (.var "from") "changing__sr" []) (.send (.arr [(.str "map!"), (.str "collect!"), (.str "select!"), (.str "filter!"), (.str "reject!"), (.str "keep_if"), (.str "delete_if"), (.str "sort_by!"), (.str "transform_values!"), (.str "transform_keys!")]) "include?" [(.var "name")]))) (.seq (.ivarSet "@own" (.ite (.var "under") (.send (.var "from") "own__sr" []) (.notOp (.orOp (.orOp (.isA (.var "from") "Array") (.isA (.var "from") "Hash")) (.isA (.var "from") "Range"))))) (.seq (.ivarSet "@steady" (.ite (.var "under") (.andOp (.send (.var "from") "steady__sr" []) (.notOp (.send (.arr [(.str "reverse_each"), (.str "rfind"), (.str "bsearch"), (.str "bsearch_index"), (.str "each_slice"), (.str "each_cons")]) "include?" [(.var "name")]))) (.orOp (.isA (.var "from") "Range") (.andOp (.isA (.var "from") "Array") (.notOp (.send (.arr [(.str "reverse_each"), (.str "rfind"), (.str "bsearch"), (.str "bsearch_index"), (.str "each_slice"), (.str "each_cons")]) "include?" [(.var "name")])))))) (.seq (.ivarSet "@seen" .nil) (.seq (.ivarSet "@done" (.bool false)) (.seq (.ivarSet "@searches" (.ite (.var "under") (.send (.var "from") "searches__sr" []) (.send (.arr [(.str "find"), (.str "detect"), (.str "find_index"), (.str "index"), (.str "rindex"), (.str "take_while"), (.str "drop_while"), (.str "bsearch"), (.str "bsearch_index"), (.str "rfind"), (.str "sort_by"), (.str "minmax_by")]) "include?" [(.var "name")]))) (.ivarSet "@pairs" (.binop .eq (.var "name") (.str "with_index"))))))))))))))))

/-- `class Stored__sr_v` の `def changing__sr()` -/
def Stored__sr_v.«changing__sr» : MethodDef where
  name := "changing__sr"
  params := []
  body := (.ivar "@changing")

/-- `class Stored__sr_v` の `def own__sr()` -/
def Stored__sr_v.«own__sr» : MethodDef where
  name := "own__sr"
  params := []
  body := (.ivar "@own")

/-- `class Stored__sr_v` の `def steady__sr()` -/
def Stored__sr_v.«steady__sr» : MethodDef where
  name := "steady__sr"
  params := []
  body := (.ivar "@steady")

/-- `class Stored__sr_v` の `def searches__sr()` -/
def Stored__sr_v.«searches__sr» : MethodDef where
  name := "searches__sr"
  params := []
  body := (.ivar "@searches")

/-- `class Stored__sr_v` の `def inspect()` -/
def Stored__sr_v.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.binop .add (.binop .add (.binop .add (.binop .add (.binop .add (.str "#<Enumerator: ") (.send (.ivar "@from") "inspect" [])) (.str ":")) (.ivar "@name")) (.ite (.isA (.ivar "@label") "NilClass") (.str "") (.binop .add (.binop .add (.str "(") (.ivar "@label")) (.str ")")))) (.str ">"))

/-- `class Stored__sr_v` の `def each()` -/
def Stored__sr_v.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.ret .self)) (.sendBlock .self "__sr_walk" [] ["x"] ["x"] (.ite (.ivar "@pairs") (.yield [(.send (.var "x") "[]" [(.int 0)]), (.send (.var "x") "[]" [(.int 1)])]) (.yield [(.var "x")]))))

/-- `class Stored__sr_v` の `def __sr_walk()` -/
def Stored__sr_v.«__sr_walk» : MethodDef where
  name := "__sr_walk"
  params := []
  body := (.seq (.ite (.binop .eq (.ivar "@name") (.str "map!")) (.ret (.sendBlock (.ivar "@from") "map!" [] ["x"] ["x"] (.yield [(.var "x")]))) .nil) (.seq (.ite (.binop .eq (.ivar "@name") (.str "with_index")) (.ret (.sendBlock (.ivar "@from") "with_index" [(.ivar "@n")] ["x", "i"] ["x", "i"] (.yield [(.arr [(.var "x"), (.var "i")])]))) .nil) .nil))

/-- `class Stored__sr_v` の `def with_index(from = :__sr_unset)` -/
def Stored__sr_v.«with_index» : MethodDef where
  name := "with_index"
  params := ["from"]
  body := (.seq (.assign "given" (.var "from")) (.seq (.ite (.binop .eq (.var "from") (.sym "__sr_unset")) (.assign "from" (.int 0)) .nil) (.seq (.ite (.orOp (.isA (.var "from") "NilClass") (.isA (.var "from") "Integer")) .nil (.send .nil "%oom:with_index from a value other than an Integer" [])) (.seq (.ite .blockGiven .nil (.ret (.new "Stored__sr_v" [.self, (.str "with_index"), (.var "given")]))) (.seq (.assign "i" (.ite (.isA (.var "from") "NilClass") (.int (-1)) (.binop .sub (.var "from") (.int 1)))) (.sendBlock .self "__sr_walk" [] ["x"] ["x"] (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.yield [(.var "x"), (.var "i")]))))))))
  defaults := [(.sym "__sr_unset")]

/-- `class Stored__sr_v` の `def to_a()` -/
def Stored__sr_v.«to_a» : MethodDef where
  name := "to_a"
  params := []
  body := (.seq (.ite (.send (.arr [(.str "sort_by"), (.str "minmax_by")]) "include?" [(.ivar "@name")]) (.ret (.send (.send (.ivar "@from") "to_a" []) "dup" [])) .nil) (.seq (.assign "out" (.arr [])) (.seq (.sendBlock .self "__sr_walk" [] ["x"] ["x"] (.seq (.send (.var "out") "push" [(.var "x")]) .nil)) (.var "out"))))

/-- `class Stored__sr_v` の `def __sr_same(xs, v)` -/
def Stored__sr_v.«__sr_same» : MethodDef where
  name := "__sr_same"
  params := ["xs", "v"]
  body := (.seq (.ite (.send (.send .self "to_a" []) "eql?" [(.var "xs")]) .nil (.send .nil "%oom:changing the receiver of an Enumerator while iterating" [])) (.var "v"))

/-- `class Stored__sr_v` -/
def «Stored__sr_v» : ClassDef where
  name := "Stored__sr_v"
  members := [.defn Stored__sr_v.«initialize», .defn Stored__sr_v.«changing__sr», .defn Stored__sr_v.«own__sr», .defn Stored__sr_v.«steady__sr», .defn Stored__sr_v.«searches__sr», .defn Stored__sr_v.«inspect», .defn Stored__sr_v.«each», .defn Stored__sr_v.«__sr_walk», .defn Stored__sr_v.«with_index», .defn Stored__sr_v.«to_a», .defn Stored__sr_v.«__sr_same»]

/-- `def second_line(head, body)` -/
def «second_line» : MethodDef where
  name := "second_line"
  params := ["head", "body"]
  body := (.seq (.assign "lines" (.arr [(.var "head"), (.var "body")])) (.seq (.assign "numbering" (.call "__sr_stored_map_bang" [(.var "lines")])) (.seq (.sendBlock (.var "numbering") "with_index" [(.int 10)] ["line", "i"] ["line", "i"] (.interp [(.var "i"), (.str ": "), (.var "line")])) (.send (.var "lines") "[]" [(.int 1)]))))

/-- `def before_numbering(head, body)` -/
def «before_numbering» : MethodDef where
  name := "before_numbering"
  params := ["head", "body"]
  body := (.seq (.assign "lines" (.arr [(.var "head"), (.var "body")])) (.seq (.assign "numbering" (.call "__sr_stored_map_bang" [(.var "lines")])) (.seq (.assign "before" (.send (.var "lines") "[]" [(.int 1)])) (.seq (.sendBlock (.var "numbering") "with_index" [(.int 10)] ["line", "i"] ["line", "i"] (.interp [(.var "i"), (.str ": "), (.var "line")])) (.var "before")))))

/-- `tests/programs/number_lines.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_stored_map_bang»,
  .classDef «Stored__sr_v»,
  .defn «second_line»,
  .defn «before_numbering»,
  .expr (.puts [(.call "second_line" [(.str "def add(a, b)"), (.str "  a + b")])]),
  .expr (.puts [(.call "before_numbering" [(.str "def add(a, b)"), (.str "  a + b")])])]

end SpinelSem.FromRuby.NumberLines

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.NumberLines.Code

open SpinelSem

/-- `def __sr_stored_map_bang(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_stored_map_bang» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    newObj call "Stored__sr_v" [← var "r", ← strLit "map!", .nil]
  else
    dispatch call (← var "r") "map!" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_stored_map_bang_eq» (call : Callee) : denote call NumberLines.«__sr_stored_map_bang».body = «__sr_stored_map_bang» call := by
  simp only [NumberLines.«__sr_stored_map_bang», «__sr_stored_map_bang», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def initialize(from, name, n)` を翻訳した Lean のコード。 -/
def Stored__sr_v.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@from" (← var "from")
  let _ ← ivarSet "@name" (← var "name")
  let _ ← ivarSet "@label" (← (if (← andM (do dispatch call (← arrLit [← strLit "with_index", ← strLit "each_slice", ← strLit "each_cons"]) "include?" [← var "name"]) (do binop .ne (← var "n") (← symLit "__sr_unset"))).truthy then (do dispatch call (← var "n") "inspect" []) else (do pure .nil)))
  let _ ← ivarSet "@n" (← (if (← binop .eq (← var "n") (← symLit "__sr_unset")).truthy then (do lit 0) else (do var "n")))
  let _ ← ivarSet "@at" (← lit 0)
  let _ ← ivarSet "@items" .nil
  let _ ← assign "under" (← isAM "Stored__sr_v" (← var "from"))
  let _ ← ivarSet "@changing" (← (if (← var "under").truthy then (do dispatch call (← var "from") "changing__sr" []) else (do dispatch call (← arrLit [← strLit "map!", ← strLit "collect!", ← strLit "select!", ← strLit "filter!", ← strLit "reject!", ← strLit "keep_if", ← strLit "delete_if", ← strLit "sort_by!", ← strLit "transform_values!", ← strLit "transform_keys!"]) "include?" [← var "name"])))
  let _ ← ivarSet "@own" (← (if (← var "under").truthy then (do dispatch call (← var "from") "own__sr" []) else (do notM (← orM (do orM (do isAM "Array" (← var "from")) (do isAM "Hash" (← var "from"))) (do isAM "Range" (← var "from"))))))
  let _ ← ivarSet "@steady" (← (if (← var "under").truthy then (do andM (do dispatch call (← var "from") "steady__sr" []) (do notM (← dispatch call (← arrLit [← strLit "reverse_each", ← strLit "rfind", ← strLit "bsearch", ← strLit "bsearch_index", ← strLit "each_slice", ← strLit "each_cons"]) "include?" [← var "name"]))) else (do orM (do isAM "Range" (← var "from")) (do andM (do isAM "Array" (← var "from")) (do notM (← dispatch call (← arrLit [← strLit "reverse_each", ← strLit "rfind", ← strLit "bsearch", ← strLit "bsearch_index", ← strLit "each_slice", ← strLit "each_cons"]) "include?" [← var "name"]))))))
  let _ ← ivarSet "@seen" .nil
  let _ ← ivarSet "@done" (.bool false)
  let _ ← ivarSet "@searches" (← (if (← var "under").truthy then (do dispatch call (← var "from") "searches__sr" []) else (do dispatch call (← arrLit [← strLit "find", ← strLit "detect", ← strLit "find_index", ← strLit "index", ← strLit "rindex", ← strLit "take_while", ← strLit "drop_while", ← strLit "bsearch", ← strLit "bsearch_index", ← strLit "rfind", ← strLit "sort_by", ← strLit "minmax_by"]) "include?" [← var "name"])))
  ivarSet "@pairs" (← binop .eq (← var "name") (← strLit "with_index"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«initialize_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«initialize».body = Stored__sr_v.«initialize» call := by
  simp only [NumberLines.Stored__sr_v.«initialize», Stored__sr_v.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stored__sr_v` の `def changing__sr()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«changing__sr» (call : Callee) : RubyM Value := do
  ivar "@changing"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«changing__sr_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«changing__sr».body = Stored__sr_v.«changing__sr» call := by
  simp only [NumberLines.Stored__sr_v.«changing__sr», Stored__sr_v.«changing__sr», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stored__sr_v` の `def own__sr()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«own__sr» (call : Callee) : RubyM Value := do
  ivar "@own"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«own__sr_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«own__sr».body = Stored__sr_v.«own__sr» call := by
  simp only [NumberLines.Stored__sr_v.«own__sr», Stored__sr_v.«own__sr», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stored__sr_v` の `def steady__sr()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«steady__sr» (call : Callee) : RubyM Value := do
  ivar "@steady"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«steady__sr_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«steady__sr».body = Stored__sr_v.«steady__sr» call := by
  simp only [NumberLines.Stored__sr_v.«steady__sr», Stored__sr_v.«steady__sr», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Stored__sr_v` の `def searches__sr()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«searches__sr» (call : Callee) : RubyM Value := do
  ivar "@searches"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«searches__sr_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«searches__sr».body = Stored__sr_v.«searches__sr» call := by
  simp only [NumberLines.Stored__sr_v.«searches__sr», Stored__sr_v.«searches__sr», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def inspect()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«inspect» (call : Callee) : RubyM Value := do
  binop .add (← binop .add (← binop .add (← binop .add (← binop .add (← strLit "#<Enumerator: ") (← dispatch call (← ivar "@from") "inspect" [])) (← strLit ":")) (← ivar "@name")) (← (if (← isAM "NilClass" (← ivar "@label")).truthy then (do strLit "") else (do binop .add (← binop .add (← strLit "(") (← ivar "@label")) (← strLit ")"))))) (← strLit ">")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«inspect_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«inspect».body = Stored__sr_v.«inspect» call := by
  simp only [NumberLines.Stored__sr_v.«inspect», Stored__sr_v.«inspect», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def each()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← selfVal)
    )
  sendBlock call (← selfVal) "__sr_walk" [] (blockM ["x"] ["x"] (do
    if (← ivar "@pairs").truthy then
      yieldM [← dispatch call (← var "x") "[]" [← lit 0], ← dispatch call (← var "x") "[]" [← lit 1]]
    else
      yieldM [← var "x"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«each_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«each».body = Stored__sr_v.«each» call := by
  simp only [NumberLines.Stored__sr_v.«each», Stored__sr_v.«each», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def __sr_walk()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«__sr_walk» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .eq (← ivar "@name") (← strLit "map!")).truthy then (do
      returnM (← sendBlock call (← ivar "@from") "map!" [] (blockM ["x"] ["x"] (do
        yieldM [← var "x"]
      )))
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← ivar "@name") (← strLit "with_index")).truthy then (do
      returnM (← sendBlock call (← ivar "@from") "with_index" [← ivar "@n"] (blockM ["x", "i"] ["x", "i"] (do
        yieldM [← arrLit [← var "x", ← var "i"]]
      )))
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«__sr_walk_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«__sr_walk».body = Stored__sr_v.«__sr_walk» call := by
  simp only [NumberLines.Stored__sr_v.«__sr_walk», Stored__sr_v.«__sr_walk», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def with_index(from = :__sr_unset)` を翻訳した Lean のコード。 -/
def Stored__sr_v.«with_index» (call : Callee) : RubyM Value := do
  let _ ← assign "given" (← var "from")
  let _ ← if (← binop .eq (← var "from") (← symLit "__sr_unset")).truthy then (do
      assign "from" (← lit 0)
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "from")) (do isAM "Integer" (← var "from"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:with_index from a value other than an Integer" []
    )
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← newObj call "Stored__sr_v" [← selfVal, ← strLit "with_index", ← var "given"])
    )
  let _ ← assign "i" (← (if (← isAM "NilClass" (← var "from")).truthy then (do lit (-1)) else (do binop .sub (← var "from") (← lit 1))))
  sendBlock call (← selfVal) "__sr_walk" [] (blockM ["x"] ["x"] (do
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    yieldM [← var "x", ← var "i"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«with_index_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«with_index».body = Stored__sr_v.«with_index» call := by
  simp only [NumberLines.Stored__sr_v.«with_index», Stored__sr_v.«with_index», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def to_a()` を翻訳した Lean のコード。 -/
def Stored__sr_v.«to_a» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← arrLit [← strLit "sort_by", ← strLit "minmax_by"]) "include?" [← ivar "@name"]).truthy then (do
      returnM (← dispatch call (← dispatch call (← ivar "@from") "to_a" []) "dup" [])
    ) else (do
      pure .nil
    )
  let _ ← assign "out" (← arrLit [])
  let _ ← sendBlock call (← selfVal) "__sr_walk" [] (blockM ["x"] ["x"] (do
    let _ ← dispatch call (← var "out") "push" [← var "x"]
    pure .nil
  ))
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«to_a_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«to_a».body = Stored__sr_v.«to_a» call := by
  simp only [NumberLines.Stored__sr_v.«to_a», Stored__sr_v.«to_a», denote_unfold] <;> rfl

/-- `class Stored__sr_v` の `def __sr_same(xs, v)` を翻訳した Lean のコード。 -/
def Stored__sr_v.«__sr_same» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← dispatch call (← selfVal) "to_a" []) "eql?" [← var "xs"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:changing the receiver of an Enumerator while iterating" []
    )
  var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stored__sr_v.«__sr_same_eq» (call : Callee) : denote call NumberLines.Stored__sr_v.«__sr_same».body = Stored__sr_v.«__sr_same» call := by
  simp only [NumberLines.Stored__sr_v.«__sr_same», Stored__sr_v.«__sr_same», denote_unfold] <;> rfl

/-- `def second_line(head, body)` を翻訳した Lean のコード（引数はローカル変数 `head`, `body`）。 -/
def «second_line» (call : Callee) : RubyM Value := do
  let _ ← assign "lines" (← arrLit [← var "head", ← var "body"])
  let _ ← assign "numbering" (← call "__sr_stored_map_bang" [← var "lines"])
  let _ ← sendBlock call (← var "numbering") "with_index" [← lit 10] (blockM ["line", "i"] ["line", "i"] (do
    interp [← var "i", ← strLit ": ", ← var "line"]
  ))
  dispatch call (← var "lines") "[]" [← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «second_line_eq» (call : Callee) : denote call NumberLines.«second_line».body = «second_line» call := by
  simp only [NumberLines.«second_line», «second_line», denote_unfold] <;> rfl

/-- `def before_numbering(head, body)` を翻訳した Lean のコード（引数はローカル変数 `head`, `body`）。 -/
def «before_numbering» (call : Callee) : RubyM Value := do
  let _ ← assign "lines" (← arrLit [← var "head", ← var "body"])
  let _ ← assign "numbering" (← call "__sr_stored_map_bang" [← var "lines"])
  let _ ← assign "before" (← dispatch call (← var "lines") "[]" [← lit 1])
  let _ ← sendBlock call (← var "numbering") "with_index" [← lit 10] (blockM ["line", "i"] ["line", "i"] (do
    interp [← var "i", ← strLit ": ", ← var "line"]
  ))
  var "before"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «before_numbering_eq» (call : Callee) : denote call NumberLines.«before_numbering».body = «before_numbering» call := by
  simp only [NumberLines.«before_numbering», «before_numbering», denote_unfold] <;> rfl

end SpinelSem.FromRuby.NumberLines.Code
