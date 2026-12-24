-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/last_match_writers.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.LastMatchWriters

open SpinelSem

/-- `def __sr_lm_text(x)` -/
def «__sr_lm_text» : MethodDef where
  name := "__sr_lm_text"
  params := ["x"]
  body := (.orOp (.isA (.var "x") "String") (.isA (.var "x") "Symbol"))

/-- `def __sr_lm_sets(x, a)` -/
def «__sr_lm_sets» : MethodDef where
  name := "__sr_lm_sets"
  params := ["x", "a"]
  body := (.andOp (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "a")]) (.orOp (.isA (.var "x") "String") (.isA (.var "x") "Symbol")))

/-- `def __sr_lm_index(x, a)` -/
def «__sr_lm_index» : MethodDef where
  name := "__sr_lm_index"
  params := ["x", "a"]
  body := (.send (.var "x") "[]" [(.var "a")])

/-- `def __sr_lm_regexp(x)` -/
def «__sr_lm_regexp» : MethodDef where
  name := "__sr_lm_regexp"
  params := ["x"]
  body := (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "x")])

/-- `def __sr_lm_eqq(x, a)` -/
def «__sr_lm_eqq» : MethodDef where
  name := "__sr_lm_eqq"
  params := ["x", "a"]
  body := (.send (.var "x") "===" [(.var "a")])

/-- `def __sr_lm_partition(x, a)` -/
def «__sr_lm_partition» : MethodDef where
  name := "__sr_lm_partition"
  params := ["x", "a"]
  body := (.send (.var "x") "partition" [(.var "a")])

/-- `def __sr_lm_rpartition(x, a)` -/
def «__sr_lm_rpartition» : MethodDef where
  name := "__sr_lm_rpartition"
  params := ["x", "a"]
  body := (.send (.var "x") "%fresh" [(.str "rpartition"), (.var "a")])

/-- `def __sr_lm_start(x, a)` -/
def «__sr_lm_start» : MethodDef where
  name := "__sr_lm_start"
  params := ["x", "a"]
  body := (.send (.ite (.isA (.var "x") "Symbol") (.send (.var "x") "to_s" []) (.var "x")) "start_with?" [(.var "a")])

/-- `def __sr_lm_start2(x, a1, a2)` -/
def «__sr_lm_start2» : MethodDef where
  name := "__sr_lm_start2"
  params := ["x", "a1", "a2"]
  body := (.send (.ite (.isA (.var "x") "Symbol") (.send (.var "x") "to_s" []) (.var "x")) "start_with?" [(.var "a1"), (.var "a2")])

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def field(line, key)` -/
def «field» : MethodDef where
  name := "field"
  params := ["line", "key"]
  body := (.seq (.assign "$~" .nil) (.seq (.ite (.assign "$~" (.send (.str "seed") "%tilde" [(.send (.str "s(.)") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil) (.seq (.assign "value" (.seq (.andOp (.call "__sr_lm_sets" [(.var "line"), (.var "key")]) (.assign "$~" (.send (.var "line") "%match_md" [(.var "key")]))) (.call "__sr_lm_index" [(.var "line"), (.var "key")]))) (.arr [(.var "value"), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]))))

/-- `def kind(word)` -/
def «kind» : MethodDef where
  name := "kind"
  params := ["word"]
  body := (.seq (.assign "$~" .nil) (.seq (.assign "found" (.seq (.assign "__sr_3" (.var "word")) (.ite (.send (.str "none") "===" [(.var "__sr_3")]) (.sym "none") (.ite (.sendBlock (.send .nil "%conv" [(.str "Array"), (.const "SIZES")]) "any?" [] ["__sr_5"] ["__sr_5"] (.ite (.call "__sr_lm_regexp" [(.var "__sr_5")]) (.ite (.call "__sr_lm_text" [(.var "__sr_3")]) (.notOp (.isA (.assign "$~" (.send (.var "__sr_5") "%match_md" [(.var "__sr_3")])) "NilClass")) (.notOp (.isA (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])])) "NilClass"))) (.call "__sr_lm_eqq" [(.var "__sr_5"), (.var "__sr_3")]))) (.arr [(.sym "size"), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]) (.ite (.orOp (.ite (.call "__sr_lm_text" [(.var "__sr_3")]) (.notOp (.isA (.assign "$~" (.send (.send (.str "^#(.)") "%regexp" [(.int 0)]) "%match_md" [(.var "__sr_3")])) "NilClass")) (.notOp (.isA (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])])) "NilClass"))) (.isA (.var "__sr_3") "Integer")) (.arr [(.sym "color"), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]) .nil))))) (.arr [(.var "found"), (.andOp (.var "$~") (.send (.var "$~") "[]" [(.int 0)]))])))

/-- `def cut(text)` -/
def «cut» : MethodDef where
  name := "cut"
  params := ["text"]
  body := (.seq (.assign "$~" .nil) (.seq (.pOut [(.seq (.andOp (.call "__sr_lm_text" [(.var "text")]) (.assign "$~" (.send (.var "text") "%match_md" [(.send (.str "-(.)") "%regexp" [(.int 0)])]))) (.call "__sr_lm_partition" [(.var "text"), (.send (.str "-(.)") "%regexp" [(.int 0)])])), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]) (.seq (.pOut [(.seq (.seq (.assign "$~" (.send (.var "text") "%rindex_md" [(.send (.str "-(.)") "%regexp" [(.int 0)])])) (.send (.var "text") "rindex" [(.send (.str "-(.)") "%regexp" [(.int 0)])])) (.call "__sr_lm_rpartition" [(.var "text"), (.send (.str "-(.)") "%regexp" [(.int 0)])])), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]) (.seq (.pOut [(.seq (.andOp (.andOp (.andOp (.call "__sr_lm_text" [(.var "text")]) (.assign "$~" (.send (.var "text") "%match_md" [(.send (.str "(b)") "%regexp" [(.int 0)])]))) (.binop .gt (.send (.var "$~") "begin" [(.int 0)]) (.int 0))) (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])]))) (.call "__sr_lm_start" [(.var "text"), (.send (.str "(b)") "%regexp" [(.int 0)])])), (.var "$~")]) (.seq (.pOut [(.ite (.call "__sr_lm_text" [(.var "text")]) (.orOp (.seq (.andOp (.andOp (.assign "$~" (.send (.var "text") "%match_md" [(.send (.str "z") "%regexp" [(.int 0)])])) (.binop .gt (.send (.var "$~") "begin" [(.int 0)]) (.int 0))) (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])]))) (.notOp (.isA (.var "$~") "NilClass"))) (.seq (.andOp (.andOp (.assign "$~" (.send (.var "text") "%match_md" [(.send (.str "a(.)") "%regexp" [(.int 0)])])) (.binop .gt (.send (.var "$~") "begin" [(.int 0)]) (.int 0))) (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])]))) (.notOp (.isA (.var "$~") "NilClass")))) (.call "__sr_lm_start2" [(.var "text"), (.send (.str "z") "%regexp" [(.int 0)]), (.send (.str "a(.)") "%regexp" [(.int 0)])])), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]) (.seq (.pOut [(.seq (.assign "$~" (.send (.var "text") "%match_md" [(.send (.str "c") "%regexp" [(.int 0)])])) (.andOp (.var "$~") (.send (.send (.var "$~") "pre_match" []) "bytesize" []))), (.send (.var "$~") "pre_match" [])]) (.seq (.assign "rest" (.call "__sr_dup_of" [(.var "text")])) (.seq (.pOut [(.seq (.send (.var "rest") "<<" [(.str "")]) (.ite (.assign "$~" (.send (.var "rest") "%match_md" [(.send (.str "b(-)") "%regexp" [(.int 0)])])) (.seq (.send (.var "rest") "[]=" [(.send (.var "$~") "begin" [(.int 0)]), (.send (.send (.var "$~") "[]" [(.int 0)]) "size" []), (.str "")]) (.send (.var "$~") "[]" [(.int 0)])) .nil)), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil), (.var "rest")]) (.pOut [(.seq (.assign "__sr_4" (.int 0)) (.seq (.assign "%rm0" (.send (.var "text") "%gsub_md" [(.send (.str "[bc]") "%regexp" [(.int 0)]), (.str "")])) (.seq (.assign "%rv0" (.sendBlock (.var "text") "%gsub_blk" [(.send (.str "[bc]") "%regexp" [(.int 0)])] ["%bm", "m"] ["%bm", "m", "i"] (.seq (.assign "$~" (.var "%bm")) (.seq (.assign "i" (.assign "__sr_4" (.binop .add (.var "__sr_4") (.int 1)))) (.interp [(.var "i"), (.send (.var "$~") "[]" [(.int 0)])]))))) (.seq (.assign "$~" (.var "%rm0")) (.var "%rv0"))))), (.send (.var "$~") "[]" [(.int 0)])])))))))))

/-- `tests/programs/last_match_writers.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_lm_text»,
  .defn «__sr_lm_sets»,
  .defn «__sr_lm_index»,
  .defn «__sr_lm_regexp»,
  .defn «__sr_lm_eqq»,
  .defn «__sr_lm_partition»,
  .defn «__sr_lm_rpartition»,
  .defn «__sr_lm_start»,
  .defn «__sr_lm_start2»,
  .defn «__sr_dup_of»,
  .expr (.seq (.assign "$~" .nil) (.constSet "SIZES" (.arr [(.send (.str "(\\d+)px") "%regexp" [(.int 0)]), (.send (.str "(\\d+)em") "%regexp" [(.int 0)])]))),
  .defn «field»,
  .expr (.pOut [(.call "field" [(.str "w=10px"), (.send (.str "=(\\d+)") "%regexp" [(.int 0)])])]),
  .expr (.pOut [(.call "field" [(.str "w=10px"), (.send (.str "h") "%regexp" [(.int 0)])])]),
  .expr (.pOut [(.call "field" [(.str "w=10px"), (.int 0)]), (.call "field" [(.arr [(.int 7), (.int 8)]), (.int 1)]), (.call "field" [(.hash [.nil, (.str "w"), (.int 3)]), (.str "w")])]),
  .defn «kind»,
  .expr (.pOut [(.call "kind" [(.str "12px")]), (.call "kind" [(.str "3em")]), (.call "kind" [(.str "#f00")]), (.call "kind" [(.int 5)]), (.call "kind" [(.str "none")]), (.call "kind" [(.str "?")])]),
  .defn «cut»,
  .expr (.call "cut" [(.str "ab-c-d")]),
  .expr (.pOut [(.seq (.assign "__sr_1" (.assign "$~" (.send (.str "ab-c") "%match_md" [(.send (.str "(z)") "%regexp" [(.int 0)])]))) (.ite (.isA (.var "__sr_1") "NilClass") .nil (.send (.sendBlock (.arr [(.var "__sr_1")]) "map" [] ["m"] ["m"] (.send (.var "m") "[]" [(.int 1)])) "[]" [(.int 0)]))), (.var "$~")]),
  .expr (.pOut [(.seq (.assign "__sr_2" (.assign "$~" (.send (.str "ab-c") "%match_md" [(.send (.str "-(c)") "%regexp" [(.int 0)])]))) (.ite (.isA (.var "__sr_2") "NilClass") .nil (.send (.sendBlock (.arr [(.var "__sr_2")]) "map" [] ["m"] ["m"] (.send (.var "m") "[]" [(.int 1)])) "[]" [(.int 0)]))), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)])]

end SpinelSem.FromRuby.LastMatchWriters

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.LastMatchWriters.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def __sr_lm_text(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_lm_text» (call : Callee) : RubyM Value := do
  orM (do isAM "String" (← var "x")) (do isAM "Symbol" (← var "x"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_text_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_text».body = «__sr_lm_text» call := by
  simp only [LastMatchWriters.«__sr_lm_text», «__sr_lm_text», denote_unfold] <;> rfl

/-- `def __sr_lm_sets(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_sets» (call : Callee) : RubyM Value := do
  andM (do dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← var "a"]) (do orM (do isAM "String" (← var "x")) (do isAM "Symbol" (← var "x")))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_sets_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_sets».body = «__sr_lm_sets» call := by
  simp only [LastMatchWriters.«__sr_lm_sets», «__sr_lm_sets», denote_unfold] <;> rfl

/-- `def __sr_lm_index(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_index» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "[]" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_index_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_index».body = «__sr_lm_index» call := by
  simp only [LastMatchWriters.«__sr_lm_index», «__sr_lm_index», denote_unfold] <;> rfl

/-- `def __sr_lm_regexp(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_lm_regexp» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_regexp_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_regexp».body = «__sr_lm_regexp» call := by
  simp only [LastMatchWriters.«__sr_lm_regexp», «__sr_lm_regexp», denote_unfold] <;> rfl

/-- `def __sr_lm_eqq(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_eqq» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "===" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_eqq_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_eqq».body = «__sr_lm_eqq» call := by
  simp only [LastMatchWriters.«__sr_lm_eqq», «__sr_lm_eqq», denote_unfold] <;> rfl

/-- `def __sr_lm_partition(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_partition» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "partition" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_partition_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_partition».body = «__sr_lm_partition» call := by
  simp only [LastMatchWriters.«__sr_lm_partition», «__sr_lm_partition», denote_unfold] <;> rfl

/-- `def __sr_lm_rpartition(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_rpartition» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "%fresh" [← strLit "rpartition", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_rpartition_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_rpartition».body = «__sr_lm_rpartition» call := by
  simp only [LastMatchWriters.«__sr_lm_rpartition», «__sr_lm_rpartition», denote_unfold] <;> rfl

/-- `def __sr_lm_start(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_start» (call : Callee) : RubyM Value := do
  dispatch call (← (if (← isAM "Symbol" (← var "x")).truthy then (do dispatch call (← var "x") "to_s" []) else (do var "x"))) "start_with?" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_start_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_start».body = «__sr_lm_start» call := by
  simp only [LastMatchWriters.«__sr_lm_start», «__sr_lm_start», denote_unfold] <;> rfl

/-- `def __sr_lm_start2(x, a1, a2)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a1`, `a2`）。 -/
def «__sr_lm_start2» (call : Callee) : RubyM Value := do
  dispatch call (← (if (← isAM "Symbol" (← var "x")).truthy then (do dispatch call (← var "x") "to_s" []) else (do var "x"))) "start_with?" [← var "a1", ← var "a2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_start2_eq» (call : Callee) : denote call LastMatchWriters.«__sr_lm_start2».body = «__sr_lm_start2» call := by
  simp only [LastMatchWriters.«__sr_lm_start2», «__sr_lm_start2», denote_unfold] <;> rfl

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call LastMatchWriters.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [LastMatchWriters.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def field(line, key)` を翻訳した Lean のコード（引数はローカル変数 `line`, `key`）。 -/
def «field» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← if (← assign "$~" (← dispatch call (← strLit "seed") "%tilde" [← dispatch call (← strLit "s(.)") "%regexp" [← lit 0]])).truthy then (do
      dispatch call (← var "$~") "begin" [← lit 0]
    ) else (do
      pure .nil
    )
  let _ ← assign "value" (← (do let _ ← andM (do call "__sr_lm_sets" [← var "line", ← var "key"]) (do assign "$~" (← dispatch call (← var "line") "%match_md" [← var "key"])); call "__sr_lm_index" [← var "line", ← var "key"]))
  arrLit [← var "value", ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «field_eq» (call : Callee) : denote call LastMatchWriters.«field».body = «field» call := by
  simp only [LastMatchWriters.«field», «field», denote_unfold] <;> rfl

/-- `def kind(word)` を翻訳した Lean のコード（引数はローカル変数 `word`）。 -/
def «kind» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← assign "found" (← (do
    let _ ← assign "__sr_3" (← var "word")
    (if (← dispatch call (← strLit "none") "===" [← var "__sr_3"]).truthy then (do symLit "none") else (do (if (← sendBlock call (← dispatch call .nil "%conv" [← strLit "Array", ← constM "SIZES"]) "any?" [] (blockM ["__sr_5"] ["__sr_5"] (do
      if (← call "__sr_lm_regexp" [← var "__sr_5"]).truthy then
        if (← call "__sr_lm_text" [← var "__sr_3"]).truthy then
          notM (← isAM "NilClass" (← assign "$~" (← dispatch call (← var "__sr_5") "%match_md" [← var "__sr_3"])))
        else
          notM (← isAM "NilClass" (← assign "$~" (← dispatch call (← strLit "") "%match_md" [← dispatch call (← strLit "(?!)") "%regexp" [← lit 0]])))
      else
        call "__sr_lm_eqq" [← var "__sr_5", ← var "__sr_3"]
    ))).truthy then (do arrLit [← symLit "size", ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]) else (do (if (← orM (do (if (← call "__sr_lm_text" [← var "__sr_3"]).truthy then (do notM (← isAM "NilClass" (← assign "$~" (← dispatch call (← dispatch call (← strLit "^#(.)") "%regexp" [← lit 0]) "%match_md" [← var "__sr_3"])))) else (do notM (← isAM "NilClass" (← assign "$~" (← dispatch call (← strLit "") "%match_md" [← dispatch call (← strLit "(?!)") "%regexp" [← lit 0]])))))) (do isAM "Integer" (← var "__sr_3"))).truthy then (do arrLit [← symLit "color", ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]) else (do pure .nil))))))
  ))
  arrLit [← var "found", ← andM (do var "$~") (do dispatch call (← var "$~") "[]" [← lit 0])]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kind_eq» (call : Callee) : denote call LastMatchWriters.«kind».body = «kind» call := by
  simp only [LastMatchWriters.«kind», «kind», denote_unfold] <;> rfl

/-- `def cut(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «cut» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← pM call [← (do let _ ← andM (do call "__sr_lm_text" [← var "text"]) (do assign "$~" (← dispatch call (← var "text") "%match_md" [← dispatch call (← strLit "-(.)") "%regexp" [← lit 0]])); call "__sr_lm_partition" [← var "text", ← dispatch call (← strLit "-(.)") "%regexp" [← lit 0]]), ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]
  let _ ← pM call [← (do let _ ← (do let _ ← assign "$~" (← dispatch call (← var "text") "%rindex_md" [← dispatch call (← strLit "-(.)") "%regexp" [← lit 0]]); dispatch call (← var "text") "rindex" [← dispatch call (← strLit "-(.)") "%regexp" [← lit 0]]); call "__sr_lm_rpartition" [← var "text", ← dispatch call (← strLit "-(.)") "%regexp" [← lit 0]]), ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]
  let _ ← pM call [← (do let _ ← andM (do andM (do andM (do call "__sr_lm_text" [← var "text"]) (do assign "$~" (← dispatch call (← var "text") "%match_md" [← dispatch call (← strLit "(b)") "%regexp" [← lit 0]]))) (do binop .gt (← dispatch call (← var "$~") "begin" [← lit 0]) (← lit 0))) (do assign "$~" (← dispatch call (← strLit "") "%match_md" [← dispatch call (← strLit "(?!)") "%regexp" [← lit 0]])); call "__sr_lm_start" [← var "text", ← dispatch call (← strLit "(b)") "%regexp" [← lit 0]]), ← var "$~"]
  let _ ← pM call [← (if (← call "__sr_lm_text" [← var "text"]).truthy then (do orM (do (do let _ ← andM (do andM (do assign "$~" (← dispatch call (← var "text") "%match_md" [← dispatch call (← strLit "z") "%regexp" [← lit 0]])) (do binop .gt (← dispatch call (← var "$~") "begin" [← lit 0]) (← lit 0))) (do assign "$~" (← dispatch call (← strLit "") "%match_md" [← dispatch call (← strLit "(?!)") "%regexp" [← lit 0]])); notM (← isAM "NilClass" (← var "$~")))) (do (do let _ ← andM (do andM (do assign "$~" (← dispatch call (← var "text") "%match_md" [← dispatch call (← strLit "a(.)") "%regexp" [← lit 0]])) (do binop .gt (← dispatch call (← var "$~") "begin" [← lit 0]) (← lit 0))) (do assign "$~" (← dispatch call (← strLit "") "%match_md" [← dispatch call (← strLit "(?!)") "%regexp" [← lit 0]])); notM (← isAM "NilClass" (← var "$~"))))) else (do call "__sr_lm_start2" [← var "text", ← dispatch call (← strLit "z") "%regexp" [← lit 0], ← dispatch call (← strLit "a(.)") "%regexp" [← lit 0]])), ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))]
  let _ ← pM call [← (do let _ ← assign "$~" (← dispatch call (← var "text") "%match_md" [← dispatch call (← strLit "c") "%regexp" [← lit 0]]); andM (do var "$~") (do dispatch call (← dispatch call (← var "$~") "pre_match" []) "bytesize" [])), ← dispatch call (← var "$~") "pre_match" []]
  let _ ← assign "rest" (← call "__sr_dup_of" [← var "text"])
  let _ ← pM call [← (do let _ ← dispatch call (← var "rest") "<<" [← strLit ""]; (if (← assign "$~" (← dispatch call (← var "rest") "%match_md" [← dispatch call (← strLit "b(-)") "%regexp" [← lit 0]])).truthy then (do (do let _ ← dispatch call (← var "rest") "[]=" [← dispatch call (← var "$~") "begin" [← lit 0], ← dispatch call (← dispatch call (← var "$~") "[]" [← lit 0]) "size" [], ← strLit ""]; dispatch call (← var "$~") "[]" [← lit 0])) else (do pure .nil))), ← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil)), ← var "rest"]
  pM call [← (do
    let _ ← assign "__sr_4" (← lit 0)
    let _ ← assign "%rm0" (← dispatch call (← var "text") "%gsub_md" [← dispatch call (← strLit "[bc]") "%regexp" [← lit 0], ← strLit ""])
    let _ ← assign "%rv0" (← sendBlock call (← var "text") "%gsub_blk" [← dispatch call (← strLit "[bc]") "%regexp" [← lit 0]] (blockM ["%bm", "m"] ["%bm", "m", "i"] (do
      let _ ← assign "$~" (← var "%bm")
      let _ ← assign "i" (← assign "__sr_4" (← binop .add (← var "__sr_4") (← lit 1)))
      interp [← var "i", ← dispatch call (← var "$~") "[]" [← lit 0]]
    )))
    let _ ← assign "$~" (← var "%rm0")
    var "%rv0"
  ), ← dispatch call (← var "$~") "[]" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «cut_eq» (call : Callee) : denote call LastMatchWriters.«cut».body = «cut» call := by
  simp only [LastMatchWriters.«cut», «cut», denote_unfold] <;> rfl

end SpinelSem.FromRuby.LastMatchWriters.Code
