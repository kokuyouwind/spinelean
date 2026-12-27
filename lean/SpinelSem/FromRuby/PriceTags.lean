-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/price_tags.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.PriceTags

open SpinelSem

/-- `def __sr_merge_all(h, os)` -/
def «__sr_merge_all» : MethodDef where
  name := "__sr_merge_all"
  params := ["h", "os"]
  body := (.seq (.sendBlock (.var "os") "each" [] ["o"] ["o"] (.sendBlock (.ite (.isA (.var "o") "Hash") (.var "o") (.send (.hash [.nil]) "merge" [(.var "o")])) "each" [] ["k", "v"] ["k", "v", "a", "r"] (.ite (.send (.var "h") "key?" [(.var "k")]) (.seq (.assign "k" (.orOp (.sendBlock (.send (.var "h") "keys" []) "find" [] ["x"] ["x"] (.send (.var "x") "eql?" [(.var "k")])) (.var "k"))) (.seq (.assign "a" (.send (.var "h") "[]" [(.var "k")])) (.seq (.assign "r" .nil) (.seq (.sendBlock (.var "h") "each_key" [] [] [] (.seq (.assign "r" (.yield [(.var "k"), (.var "a"), (.var "v")])) (.brk .nil))) (.ite (.send (.var "h") "key?" [(.var "k")]) (.send (.var "h") "[]=" [(.var "k"), (.var "r")]) .nil))))) (.send (.var "h") "[]=" [(.var "k"), (.var "v")])))) (.var "h"))

/-- `def __sr_merge(h, os)` -/
def «__sr_merge» : MethodDef where
  name := "__sr_merge"
  params := ["h", "os"]
  body := (.callBlock "__sr_merge_all" [(.send (.var "h") "merge" [(.hash [.nil])]), (.var "os")] ["k", "a", "b"] ["k", "a", "b"] (.yield [(.var "k"), (.var "a"), (.var "b")]))

/-- `class Tag` の `def __sr_init(price)` -/
def Tag.«__sr_init» : MethodDef where
  name := "__sr_init"
  params := ["price"]
  body := (.ivarSet "@text" (.yield [(.var "price")]))

/-- `class Tag` -/
def «Tag» : ClassDef where
  name := "Tag"
  members := [.reader "text", .defn Tag.«__sr_init»]

/-- `class Blank` の `def __sr_init(price)` -/
def Blank.«__sr_init» : MethodDef where
  name := "__sr_init"
  params := ["price"]
  body := (.ivarSet "@text" (.arr [(.sym "blank")]))

/-- `class Blank` -/
def «Blank» : ClassDef where
  name := "Blank"
  members := [.reader "text", .defn Blank.«__sr_init»]

/-- `def latest(old, new)` -/
def «latest» : MethodDef where
  name := "latest"
  params := ["old", "new"]
  body := (.send (.callBlock "__sr_merge" [(.hash [.nil, (.sym "tea"), (.var "old")]), (.arr [(.hash [.nil, (.sym "tea"), (.var "new")])])] ["_", "before", "after"] ["_", "before", "after"] (.var "after")) "[]" [(.sym "tea")])

/-- `def untouched(old, new)` -/
def «untouched» : MethodDef where
  name := "untouched"
  params := ["old", "new"]
  body := (.send (.callBlock "__sr_merge" [(.hash [.nil, (.sym "tea"), (.var "old")]), (.arr [(.hash [.nil, (.sym "milk"), (.var "new")])])] [] [] (.raiseV (.str "not called"))) "[]" [(.sym "tea")])

/-- `def tagged(kind, price)` -/
def «tagged» : MethodDef where
  name := "tagged"
  params := ["kind", "price"]
  body := (.send (.seq (.assign "__sr_1" (.var "kind")) (.ite (.orOp (.binop .eq (.var "__sr_1") (.send .nil "%conv" [(.str "%class_const"), (.str "Tag")])) (.binop .eq (.var "__sr_1") (.send .nil "%conv" [(.str "%class_const"), (.str "Blank")]))) (.seq (.assign "__sr_2" (.send .nil "%conv" [(.str "%class_new"), (.var "__sr_1")])) (.seq (.sendBlock (.var "__sr_2") "__sr_init" [(.var "price")] ["x"] ["x"] (.arr [(.var "x"), (.sym "yen")])) (.var "__sr_2"))) (.send .nil "%oom:new with a block on another class value" []))) "text" [])

/-- `tests/programs/price_tags.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_merge_all»,
  .defn «__sr_merge»,
  .classDef «Tag»,
  .classDef «Blank»,
  .defn «latest»,
  .defn «untouched»,
  .defn «tagged»,
  .expr (.pOut [(.call "latest" [(.int 120), (.int 150)]), (.call "untouched" [(.int 120), (.int 80)])]),
  .expr (.sendBlock (.arr [(.send .nil "%conv" [(.str "%class_const"), (.str "Tag")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Blank")])]) "each" [] ["kind"] ["kind"] (.pOut [(.call "tagged" [(.var "kind"), (.int 200)])]))]

end SpinelSem.FromRuby.PriceTags

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PriceTags.Code

open SpinelSem

/-- `def __sr_merge_all(h, os)` を翻訳した Lean のコード（引数はローカル変数 `h`, `os`）。 -/
def «__sr_merge_all» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "os") "each" [] (blockM ["o"] ["o"] (do
    sendBlock call (← (if (← isAM "Hash" (← var "o")).truthy then (do var "o") else (do dispatch call (← hashLit [.nil]) "merge" [← var "o"]))) "each" [] (blockM ["k", "v"] ["k", "v", "a", "r"] (do
      if (← dispatch call (← var "h") "key?" [← var "k"]).truthy then
        let _ ← assign "k" (← orM (do sendBlock call (← dispatch call (← var "h") "keys" []) "find" [] (blockM ["x"] ["x"] (do
          dispatch call (← var "x") "eql?" [← var "k"]
        ))) (do var "k"))
        let _ ← assign "a" (← dispatch call (← var "h") "[]" [← var "k"])
        let _ ← assign "r" .nil
        let _ ← sendBlock call (← var "h") "each_key" [] (blockM [] [] (do
          let _ ← assign "r" (← yieldM [← var "k", ← var "a", ← var "v"])
          breakM .nil
        ))
        if (← dispatch call (← var "h") "key?" [← var "k"]).truthy then
          dispatch call (← var "h") "[]=" [← var "k", ← var "r"]
        else
          pure .nil
      else
        dispatch call (← var "h") "[]=" [← var "k", ← var "v"]
    ))
  ))
  var "h"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_merge_all_eq» (call : Callee) : denote call PriceTags.«__sr_merge_all».body = «__sr_merge_all» call := by
  simp only [PriceTags.«__sr_merge_all», «__sr_merge_all», denote_unfold] <;> rfl

/-- `def __sr_merge(h, os)` を翻訳した Lean のコード（引数はローカル変数 `h`, `os`）。 -/
def «__sr_merge» (call : Callee) : RubyM Value := do
  callBlockM call "__sr_merge_all" [← dispatch call (← var "h") "merge" [← hashLit [.nil]], ← var "os"] (blockM ["k", "a", "b"] ["k", "a", "b"] (do
    yieldM [← var "k", ← var "a", ← var "b"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_merge_eq» (call : Callee) : denote call PriceTags.«__sr_merge».body = «__sr_merge» call := by
  simp only [PriceTags.«__sr_merge», «__sr_merge», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Tag` の `def __sr_init(price)` を翻訳した Lean のコード。 -/
def Tag.«__sr_init» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← yieldM [← var "price"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Tag.«__sr_init_eq» (call : Callee) : denote call PriceTags.Tag.«__sr_init».body = Tag.«__sr_init» call := by
  simp only [PriceTags.Tag.«__sr_init», Tag.«__sr_init», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Blank` の `def __sr_init(price)` を翻訳した Lean のコード。 -/
def Blank.«__sr_init» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← arrLit [← symLit "blank"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Blank.«__sr_init_eq» (call : Callee) : denote call PriceTags.Blank.«__sr_init».body = Blank.«__sr_init» call := by
  simp only [PriceTags.Blank.«__sr_init», Blank.«__sr_init», denote_unfold] <;> rfl

/-- `def latest(old, new)` を翻訳した Lean のコード（引数はローカル変数 `old`, `new`）。 -/
def «latest» (call : Callee) : RubyM Value := do
  dispatch call (← callBlockM call "__sr_merge" [← hashLit [.nil, ← symLit "tea", ← var "old"], ← arrLit [← hashLit [.nil, ← symLit "tea", ← var "new"]]] (blockM ["_", "before", "after"] ["_", "before", "after"] (do
    var "after"
  ))) "[]" [← symLit "tea"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «latest_eq» (call : Callee) : denote call PriceTags.«latest».body = «latest» call := by
  simp only [PriceTags.«latest», «latest», denote_unfold] <;> rfl

/-- `def untouched(old, new)` を翻訳した Lean のコード（引数はローカル変数 `old`, `new`）。 -/
def «untouched» (call : Callee) : RubyM Value := do
  dispatch call (← callBlockM call "__sr_merge" [← hashLit [.nil, ← symLit "tea", ← var "old"], ← arrLit [← hashLit [.nil, ← symLit "milk", ← var "new"]]] (blockM [] [] (do
    raiseVM (← strLit "not called")
  ))) "[]" [← symLit "tea"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «untouched_eq» (call : Callee) : denote call PriceTags.«untouched».body = «untouched» call := by
  simp only [PriceTags.«untouched», «untouched», denote_unfold] <;> rfl

/-- `def tagged(kind, price)` を翻訳した Lean のコード（引数はローカル変数 `kind`, `price`）。 -/
def «tagged» (call : Callee) : RubyM Value := do
  dispatch call (← (do
    let _ ← assign "__sr_1" (← var "kind")
    (if (← orM (do binop .eq (← var "__sr_1") (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Tag"])) (do binop .eq (← var "__sr_1") (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Blank"]))).truthy then (do (do
      let _ ← assign "__sr_2" (← dispatch call .nil "%conv" [← strLit "%class_new", ← var "__sr_1"])
      let _ ← sendBlock call (← var "__sr_2") "__sr_init" [← var "price"] (blockM ["x"] ["x"] (do
        arrLit [← var "x", ← symLit "yen"]
      ))
      var "__sr_2"
    )) else (do dispatch call .nil "%oom:new with a block on another class value" []))
  )) "text" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tagged_eq» (call : Callee) : denote call PriceTags.«tagged».body = «tagged» call := by
  simp only [PriceTags.«tagged», «tagged», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PriceTags.Code
