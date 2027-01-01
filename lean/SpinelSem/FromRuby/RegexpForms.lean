-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/regexp_forms.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RegexpForms

open SpinelSem

/-- `def __sr_miscounted(message)` -/
def «__sr_miscounted» : MethodDef where
  name := "__sr_miscounted"
  params := ["message"]
  body := (.raiseC "ArgumentError" (.send .nil "%conv" [(.str "%msg"), (.var "message")]))

/-- `def __sr_known(x, names)` -/
def «__sr_known» : MethodDef where
  name := "__sr_known"
  params := ["x", "names"]
  body := (.notOp (.isA (.send (.var "names") "index" [(.send (.send .nil "%conv" [(.str "%class"), (.var "x")]) "to_s" [])]) "NilClass"))

/-- `def __sr_lm_offset(x, i)` -/
def «__sr_lm_offset» : MethodDef where
  name := "__sr_lm_offset"
  params := ["x", "i"]
  body := (.seq (.ite (.binop .lt (.var "i") (.int 0)) (.assign "i" (.binop .add (.var "i") (.send (.var "x") "bytesize" []))) .nil) (.seq (.ite (.orOp (.binop .lt (.var "i") (.int 0)) (.binop .gt (.var "i") (.send (.var "x") "bytesize" []))) (.ret .nil) .nil) (.seq (.assign "n" (.int 0)) (.seq (.assign "k" (.int 0)) (.seq (.sendBlock (.var "x") "each_char" [] ["c"] ["c"] (.seq (.ite (.isA (.var "c") "String") (.assign "c" (.send (.var "c") "%str_new" [])) .nil) (.andOp (.binop .lt (.var "n") (.var "i")) (.seq (.assign "n" (.binop .add (.var "n") (.send (.var "c") "bytesize" []))) (.assign "k" (.binop .add (.var "k") (.int 1))))))) (.ite (.binop .eq (.var "n") (.var "i")) (.var "k") (.raiseC "IndexError" (.interp [(.str "offset "), (.var "i"), (.str " does not land on character boundary")]))))))))

/-- `def __sr_lm_last_offset(x, i)` -/
def «__sr_lm_last_offset» : MethodDef where
  name := "__sr_lm_last_offset"
  params := ["x", "i"]
  body := (.seq (.ite (.binop .lt (.var "i") (.int 0)) (.assign "i" (.binop .add (.var "i") (.send (.var "x") "bytesize" []))) .nil) (.seq (.ite (.binop .lt (.var "i") (.int 0)) (.ret .nil) .nil) (.seq (.ite (.binop .gt (.var "i") (.send (.var "x") "bytesize" [])) (.assign "i" (.send (.var "x") "bytesize" [])) .nil) (.seq (.assign "n" (.int 0)) (.seq (.assign "k" (.int 0)) (.seq (.sendBlock (.var "x") "each_char" [] ["c"] ["c"] (.seq (.ite (.isA (.var "c") "String") (.assign "c" (.send (.var "c") "%str_new" [])) .nil) (.andOp (.binop .lt (.var "n") (.var "i")) (.seq (.assign "n" (.binop .add (.var "n") (.send (.var "c") "bytesize" []))) (.assign "k" (.binop .add (.var "k") (.int 1))))))) (.ite (.binop .eq (.var "n") (.var "i")) (.var "k") (.raiseC "IndexError" (.interp [(.str "offset "), (.var "i"), (.str " does not land on character boundary")])))))))))

/-- `def __sr_lm_set2(x, a1, a2)` -/
def «__sr_lm_set2» : MethodDef where
  name := "__sr_lm_set2"
  params := ["x", "a1", "a2"]
  body := (.send (.var "x") "[]=" [(.var "a1"), (.var "a2")])

/-- `class RegexpError < StandardError` -/
def «RegexpError» : ClassDef where
  name := "RegexpError"
  members := []
  parent := some "StandardError"

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.isA (.var "x") "Range")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def __sr_re_escape(x)` -/
def «__sr_re_escape» : MethodDef where
  name := "__sr_re_escape"
  params := ["x"]
  body := (.seq (.assign "s" (.ite (.isA (.var "x") "Symbol") (.send (.var "x") "to_s" []) (.var "x"))) (.seq (.orOp (.isA (.var "s") "String") (.send .nil "%oom:Regexp.escape of a value other than a String or a Symbol" [])) (.send (.sendBlock (.send (.var "s") "%fresh" [(.str "chars")]) "map" [] ["c"] ["c"] (.ite (.send (.send (.str "[]{}()|-*.\\?+^$#") "dup" []) "include?" [(.var "c")]) (.send (.binop .add (.str "\\") (.var "c")) "%str_new" []) (.ite (.binop .eq (.var "c") (.str " ")) (.str "\\ ") (.ite (.binop .eq (.var "c") (.str "\n")) (.str "\\n") (.ite (.binop .eq (.var "c") (.str "\t")) (.str "\\t") (.ite (.binop .eq (.var "c") (.str "\x0d")) (.str "\\r") (.ite (.binop .eq (.var "c") (.str "\x0c")) (.str "\\f") (.ite (.binop .eq (.var "c") (.str "\x0b")) (.str "\\v") (.var "c"))))))))) "join" [])))

/-- `def __sr_re_union(xs)` -/
def «__sr_re_union» : MethodDef where
  name := "__sr_re_union"
  params := ["xs"]
  body := (.seq (.assign "ys" (.ite (.andOp (.binop .eq (.send (.var "xs") "size" []) (.int 1)) (.isA (.send (.var "xs") "[]" [(.int 0)]) "Array")) (.send (.var "xs") "[]" [(.int 0)]) (.var "xs"))) (.seq (.sendBlock (.var "ys") "each" [] ["y"] ["y"] (.andOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "y") "NilClass") (.andOp (.binop .gt (.send (.var "ys") "size" []) (.int 1)) (.isA (.var "y") "Symbol"))) (.binop .eq (.bool true) (.var "y"))) (.binop .eq (.bool false) (.var "y"))) (.isA (.var "y") "Integer")) (.isA (.var "y") "Float")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.ite (.orOp (.isA (.var "y") "Numeric") (.isA (.var "y") "Symbol")) (.send .nil "%conv" [(.str "%class"), (.var "y")]) (.send (.var "y") "inspect" [])), (.str " into String")])))) (.seq (.andOp (.sendBlock (.var "ys") "any?" [] ["y"] ["y"] (.andOp (.andOp (.notOp (.isA (.var "y") "String")) (.notOp (.isA (.var "y") "Symbol"))) (.notOp (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "y")])))) (.send .nil "%oom:Regexp.union of a value other than a Regexp, a String or a Symbol" [])) (.seq (.assign "zs" (.sendBlock (.var "ys") "map" [] ["y"] ["y"] (.ite (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "y")]) (.send (.var "y") "to_s" []) (.send (.call "__sr_re_escape" [(.var "y")]) "%str_new" [])))) (.ite (.andOp (.binop .eq (.send (.var "ys") "size" []) (.int 1)) (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.send (.var "ys") "[]" [(.int 0)])])) (.send (.var "ys") "[]" [(.int 0)]) (.send (.ite (.send (.var "ys") "empty?" []) (.str "(?!)") (.send (.var "zs") "join" [(.str "|")])) "%regexp" [(.int 0)]))))))

/-- `def group_digits(text)` -/
def «group_digits» : MethodDef where
  name := "group_digits"
  params := ["text"]
  body := (.seq (.assign "$~" .nil) (.seq (.assign "%rm0" (.send (.var "text") "%gsub_md" [(.send (.str "(\\d)(?=(\\d{3})+$)") "%regexp" [(.int 0)]), (.str "")])) (.seq (.assign "%rv0" (.sendBlock (.var "text") "%gsub_blk" [(.send (.str "(\\d)(?=(\\d{3})+$)") "%regexp" [(.int 0)])] ["%bm"] ["%bm"] (.seq (.assign "$~" (.var "%bm")) (.send (.interp [(.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil), (.str "_")]) "%str_new" [])))) (.seq (.assign "$~" (.var "%rm0")) (.var "%rv0")))))

/-- `def last_group(line)` -/
def «last_group» : MethodDef where
  name := "last_group"
  params := ["line"]
  body := (.seq (.assign "$~" .nil) (.seq (.ite (.ite (.isA (.var "line") "NilClass") .nil (.ite (.assign "$~" (.send (.var "line") "%tilde" [(.send (.str "^(\\w+)(?:=(\\w+))?$") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil)) .nil (.ret (.send .nil "%conv" [(.str "%str_lit"), (.str "none")]))) (.send (.interp [(.andOp (.var "$~") (.send (.send (.send (.var "$~") "captures" []) "compact" []) "last" [])), (.str " of "), (.send (.seq (.assign "__sr_2" (.int (-2))) (.andOp (.var "$~") (.ite (.isA (.var "__sr_2") "Range") (.raiseC "TypeError" (.str "no implicit conversion of Range into Integer")) (.send (.var "$~") "[]" [(.var "__sr_2")])))) "inspect" [])]) "%str_new" [])))

/-- `def take_header(line)` -/
def «take_header» : MethodDef where
  name := "take_header"
  params := ["line"]
  body := (.seq (.assign "$~" .nil) (.seq (.assign "rest" (.call "__sr_dup_of" [(.var "line")])) (.seq (.assign "name" (.seq (.send (.var "rest") "<<" [(.str "")]) (.andOp (.assign "$~" (.send (.var "rest") "%match_md" [(.send (.str "\\A\\[(\\w+)\\] ?") "%regexp" [(.int 0)])])) (.seq (.assign "__sr_6" (.int 1)) (.ite (.binop .lt (.var "__sr_6") (.send (.var "$~") "size" [])) (.seq (.andOp (.isA (.send (.var "$~") "[]" [(.var "__sr_6")]) "NilClass") (.send .nil "%oom:String#slice! of a group that did not match" [])) (.seq (.send (.var "rest") "[]=" [(.send (.var "$~") "begin" [(.var "__sr_6")]), (.send (.send (.var "$~") "[]" [(.var "__sr_6")]) "size" []), (.send .nil "%conv" [(.str "%str_lit"), (.str "")])]) (.ite (.orOp (.isA (.var "$~") "String") (.isA (.var "$~") "MatchData")) (.seq (.assign "%fs1" (.send (.var "$~") "[]" [(.var "__sr_6")])) (.ite (.isA (.var "%fs1") "String") (.send (.var "%fs1") "%str_new" []) (.var "%fs1"))) (.send (.var "$~") "[]" [(.var "__sr_6")])))) .nil))))) (.arr [(.var "name"), (.andOp (.var "$~") (.ite (.orOp (.isA (.var "$~") "String") (.isA (.var "$~") "MatchData")) (.seq (.assign "%fs2" (.send (.var "$~") "[]" [(.int 0)])) (.ite (.isA (.var "%fs2") "String") (.send (.var "%fs2") "%str_new" []) (.var "%fs2"))) (.send (.var "$~") "[]" [(.int 0)]))), (.var "rest")]))))

/-- `def keep_match(line)` -/
def «keep_match» : MethodDef where
  name := "keep_match"
  params := ["line"]
  body := (.seq (.assign "$~" .nil) (.seq (.ite (.assign "$~" (.send (.str "k1") "%tilde" [(.send (.str "k(\\d)") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil) (.seq (.assign "saved" (.var "$~")) (.seq (.ite (.isA (.var "line") "NilClass") .nil (.ite (.assign "$~" (.send (.var "line") "%tilde" [(.send (.str "z(.)") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil)) (.seq (.assign "inner" (.ite (.var "$~") (.ite (.orOp (.isA (.var "$~") "String") (.isA (.var "$~") "MatchData")) (.seq (.assign "%fs3" (.send (.var "$~") "[]" [(.int 1)])) (.ite (.isA (.var "%fs3") "String") (.send (.var "%fs3") "%str_new" []) (.var "%fs3"))) (.send (.var "$~") "[]" [(.int 1)])) .nil)) (.seq (.assign "$~" (.seq (.assign "__sr_3" (.var "saved")) (.ite (.orOp (.isA (.var "__sr_3") "NilClass") (.send (.send .nil "%conv" [(.str "%class_const"), (.str "MatchData")]) "===" [(.var "__sr_3")])) (.var "__sr_3") (.raiseC "TypeError" (.interp [(.str "wrong argument type "), (.send .nil "%conv" [(.str "%class"), (.var "__sr_3")]), (.str " (expected MatchData)")]))))) (.arr [(.var "inner"), (.ite (.var "$~") (.ite (.orOp (.isA (.var "$~") "String") (.isA (.var "$~") "MatchData")) (.seq (.assign "%fs4" (.send (.var "$~") "[]" [(.int 1)])) (.ite (.isA (.var "%fs4") "String") (.send (.var "%fs4") "%str_new" []) (.var "%fs4"))) (.send (.var "$~") "[]" [(.int 1)])) .nil)])))))))

/-- `def replace_first(line, word)` -/
def «replace_first» : MethodDef where
  name := "replace_first"
  params := ["line", "word"]
  body := (.seq (.assign "$~" .nil) (.rescue (.seq (.assign "t" (.call "__sr_dup_of" [(.var "line")])) (.seq (.assign "new" (.seq (.assign "$~" (.send (.var "t") "%match_md" [(.send (.str "(\\d+)") "%regexp" [(.int 0)])])) (.call "__sr_lm_set2" [(.var "t"), (.send (.str "(\\d+)") "%regexp" [(.int 0)]), (.var "word")]))) (.arr [(.var "t"), (.ite (.var "$~") (.ite (.orOp (.isA (.var "$~") "String") (.isA (.var "$~") "MatchData")) (.seq (.assign "%fs5" (.send (.var "$~") "[]" [(.int 1)])) (.ite (.isA (.var "%fs5") "String") (.send (.var "%fs5") "%str_new" []) (.var "%fs5"))) (.send (.var "$~") "[]" [(.int 1)])) .nil), (.var "new")]))) [{ classes := ["IndexError"], var := some (.var "e") }] [(.arr [(.send (.var "e") "message" []), (.var "$~")])]))

/-- `def kind(x)` -/
def «kind» : MethodDef where
  name := "kind"
  params := ["x"]
  body := (.seq (.ite (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "x")]) (.ret (.send (.interp [(.str "pattern "), (.send (.var "x") "source" [])]) "%str_new" [])) .nil) (.ite (.send (.send .nil "%conv" [(.str "%class_const"), (.str "MatchData")]) "===" [(.var "x")]) (.send (.interp [(.str "match "), (.send (.var "x") "[]" [(.int 0)])]) "%str_new" []) (.send .nil "%conv" [(.str "%str_lit"), (.str "other")])))

/-- `tests/programs/regexp_forms.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_miscounted»,
  .defn «__sr_known»,
  .defn «__sr_lm_offset»,
  .defn «__sr_lm_last_offset»,
  .defn «__sr_lm_set2»,
  .classDef «RegexpError»,
  .defn «__sr_dup_of»,
  .defn «__sr_re_escape»,
  .defn «__sr_re_union»,
  .defn «group_digits»,
  .defn «last_group»,
  .defn «take_header»,
  .defn «keep_match»,
  .defn «replace_first»,
  .defn «kind»,
  .expr (.seq (.constSet "$__sr_1" (.arr [.nil])) (.seq (.send .nil "%conv" [(.str "%ascii_utf8")]) (.seq (.assign "$~" .nil) (.pOut [(.call "group_digits" [(.send .nil "%conv" [(.str "%str_lit"), (.str "1234567")])]), (.call "group_digits" [(.send .nil "%conv" [(.str "%str_lit"), (.str "12")])])])))),
  .expr (.pOut [(.call "last_group" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a=b")])]), (.call "last_group" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")])]), (.call "last_group" [(.send .nil "%conv" [(.str "%str_lit"), (.str "?")])])]),
  .expr (.pOut [(.call "take_header" [(.send .nil "%conv" [(.str "%str_lit"), (.str "[info] ready")])]), (.call "take_header" [(.send .nil "%conv" [(.str "%str_lit"), (.str "ready")])])]),
  .expr (.pOut [(.call "keep_match" [(.send .nil "%conv" [(.str "%str_lit"), (.str "xzy")])]), (.call "keep_match" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")])])]),
  .expr (.pOut [(.call "replace_first" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a12b3")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "X")])]), (.call "replace_first" [(.send .nil "%conv" [(.str "%str_lit"), (.str "ab")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "X")])])]),
  .expr (.pOut [(.call "kind" [(.send (.str "a+") "%regexp" [(.int 0)])]), (.call "kind" [(.assign "$~" (.send (.str "xaay") "%match_md" [(.send (.str "a+") "%regexp" [(.int 0)])]))]), (.call "kind" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")])])]),
  .expr (.ite (.assign "$~" (.send (.str "ok") "%tilde" [(.send (.str "k") "%regexp" [(.int 0)])])) (.send (.var "$~") "begin" [(.int 0)]) .nil),
  .expr (.pOut [(.seq (.assign "__sr_7" (.call "__sr_lm_offset" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a-b")]), (.int 1)])) (.seq (.ite (.var "__sr_7") (.assign "$~" (.send (.str "a-b") "%match_md" [(.send (.str "(b)") "%regexp" [(.int 0)]), (.var "__sr_7")])) (.notOp (.isA (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])])) "NilClass"))) (.andOp (.var "$~") (.send (.send (.var "$~") "pre_match" []) "bytesize" [])))), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]),
  .expr (.pOut [(.seq (.assign "__sr_8" (.call "__sr_lm_last_offset" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a-b")]), (.int 2)])) (.seq (.ite (.var "__sr_8") (.seq (.assign "$~" (.send (.str "a-b") "%rindex_md" [(.send (.str "(a|b)") "%regexp" [(.int 0)]), (.var "__sr_8")])) (.send (.str "a-b") "rindex" [(.send (.str "(a|b)") "%regexp" [(.int 0)]), (.var "__sr_8")])) (.notOp (.isA (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])])) "NilClass"))) (.andOp (.var "$~") (.send (.send (.var "$~") "pre_match" []) "bytesize" [])))), (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil)]),
  .expr (.rescue (.seq (.assign "__sr_9" (.call "__sr_lm_offset" [(.send .nil "%conv" [(.str "%str_lit"), (.str "aéb")]), (.int 2)])) (.seq (.ite (.var "__sr_9") (.seq (.assign "__sr_10" (.send .nil "%conv" [(.str "%str_lit"), (.str "aéb")])) (.seq (.assign "__sr_11" (.send (.str "b") "%regexp" [(.int 0)])) (.seq (.ite (.call "__sr_known" [(.var "__sr_10"), (.arr [(.send .nil "%conv" [(.str "%str_lit"), (.str "MatchData")])])]) (.call "__sr_miscounted" [(.send .nil "%conv" [(.str "%str_lit"), (.str "wrong number of arguments (given 2, expected 1)")])]) .nil) (.assign "$~" (.send (.var "__sr_10") "%match_md" [(.var "__sr_11"), (.var "__sr_9")]))))) (.notOp (.isA (.assign "$~" (.send (.str "") "%match_md" [(.send (.str "(?!)") "%regexp" [(.int 0)])])) "NilClass"))) (.andOp (.var "$~") (.send (.send (.var "$~") "pre_match" []) "bytesize" [])))) [{ classes := ["IndexError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.assign "$~" (.seq (.assign "__sr_4" (.int 3)) (.ite (.orOp (.isA (.var "__sr_4") "NilClass") (.send (.send .nil "%conv" [(.str "%class_const"), (.str "MatchData")]) "===" [(.var "__sr_4")])) (.var "__sr_4") (.raiseC "TypeError" (.interp [(.str "wrong argument type "), (.send .nil "%conv" [(.str "%class"), (.var "__sr_4")]), (.str " (expected MatchData)")]))))) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.sendBlock (.arr [(.int 1), (.int 2)]) "each" [] ["n"] ["n"] (.pOut [(.ite (.assign "$~" (.send (.str "a1b2") "%tilde" [(.orOp (.send (.const "$__sr_1") "[]" [(.int 0)]) (.send (.const "$__sr_1") "[]=" [(.int 0), (.send (.interp [(.str "[ab]"), (.var "n")]) "%regexp" [(.int 0)])]))])) (.send (.var "$~") "begin" [(.int 0)]) .nil)])),
  .expr (.pOut [(.call "__sr_re_union" [(.arr [(.send (.str "a") "%regexp" [(.int 1)]), (.send .nil "%conv" [(.str "%str_lit"), (.str "b.c")])])]), (.call "__sr_re_union" [(.arr [(.send (.str "a") "%regexp" [(.int 1)])])]), (.call "__sr_re_union" [(.arr [(.arr [])])]), (.seq (.assign "__sr_5" (.send .nil "%conv" [(.str "%str_lit"), (.str "a")])) (.ite (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Regexp")]) "===" [(.var "__sr_5")]) (.var "__sr_5") .nil))]),
  .expr (.rescue (.call "__sr_re_union" [(.arr [(.sym "a"), (.send .nil "%conv" [(.str "%str_lit"), (.str "b")])])]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.raiseC "RegexpError" (.str "bad pattern")) [{ classes := ["RegexpError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])])]

end SpinelSem.FromRuby.RegexpForms

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RegexpForms.Code

open SpinelSem

/-- `def __sr_miscounted(message)` を翻訳した Lean のコード（引数はローカル変数 `message`）。 -/
def «__sr_miscounted» (call : Callee) : RubyM Value := do
  raiseCM "ArgumentError" (← dispatch call .nil "%conv" [← strLit "%msg", ← var "message"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_miscounted_eq» (call : Callee) : denote call RegexpForms.«__sr_miscounted».body = «__sr_miscounted» call := by
  simp only [RegexpForms.«__sr_miscounted», «__sr_miscounted», denote_unfold] <;> rfl

/-- `def __sr_known(x, names)` を翻訳した Lean のコード（引数はローカル変数 `x`, `names`）。 -/
def «__sr_known» (call : Callee) : RubyM Value := do
  notM (← isAM "NilClass" (← dispatch call (← var "names") "index" [← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]) "to_s" []]))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_known_eq» (call : Callee) : denote call RegexpForms.«__sr_known».body = «__sr_known» call := by
  simp only [RegexpForms.«__sr_known», «__sr_known», denote_unfold] <;> rfl

/-- `def __sr_lm_offset(x, i)` を翻訳した Lean のコード（引数はローカル変数 `x`, `i`）。 -/
def «__sr_lm_offset» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "i") (← lit 0)).truthy then (do
      assign "i" (← binop .add (← var "i") (← dispatch call (← var "x") "bytesize" []))
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binop .lt (← var "i") (← lit 0)) (do binop .gt (← var "i") (← dispatch call (← var "x") "bytesize" []))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← lit 0)
  let _ ← assign "k" (← lit 0)
  let _ ← sendBlock call (← var "x") "each_char" [] (blockM ["c"] ["c"] (do
    let _ ← if (← isAM "String" (← var "c")).truthy then (do
        assign "c" (← dispatch call (← var "c") "%str_new" [])
      ) else (do
        pure .nil
      )
    andM (do binop .lt (← var "n") (← var "i")) (do (do let _ ← assign "n" (← binop .add (← var "n") (← dispatch call (← var "c") "bytesize" [])); assign "k" (← binop .add (← var "k") (← lit 1))))
  ))
  if (← binop .eq (← var "n") (← var "i")).truthy then
    var "k"
  else
    raiseCM "IndexError" (← interp [← strLit "offset ", ← var "i", ← strLit " does not land on character boundary"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_offset_eq» (call : Callee) : denote call RegexpForms.«__sr_lm_offset».body = «__sr_lm_offset» call := by
  simp only [RegexpForms.«__sr_lm_offset», «__sr_lm_offset», denote_unfold] <;> rfl

/-- `def __sr_lm_last_offset(x, i)` を翻訳した Lean のコード（引数はローカル変数 `x`, `i`）。 -/
def «__sr_lm_last_offset» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "i") (← lit 0)).truthy then (do
      assign "i" (← binop .add (← var "i") (← dispatch call (← var "x") "bytesize" []))
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .lt (← var "i") (← lit 0)).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .gt (← var "i") (← dispatch call (← var "x") "bytesize" [])).truthy then (do
      assign "i" (← dispatch call (← var "x") "bytesize" [])
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← lit 0)
  let _ ← assign "k" (← lit 0)
  let _ ← sendBlock call (← var "x") "each_char" [] (blockM ["c"] ["c"] (do
    let _ ← if (← isAM "String" (← var "c")).truthy then (do
        assign "c" (← dispatch call (← var "c") "%str_new" [])
      ) else (do
        pure .nil
      )
    andM (do binop .lt (← var "n") (← var "i")) (do (do let _ ← assign "n" (← binop .add (← var "n") (← dispatch call (← var "c") "bytesize" [])); assign "k" (← binop .add (← var "k") (← lit 1))))
  ))
  if (← binop .eq (← var "n") (← var "i")).truthy then
    var "k"
  else
    raiseCM "IndexError" (← interp [← strLit "offset ", ← var "i", ← strLit " does not land on character boundary"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_last_offset_eq» (call : Callee) : denote call RegexpForms.«__sr_lm_last_offset».body = «__sr_lm_last_offset» call := by
  simp only [RegexpForms.«__sr_lm_last_offset», «__sr_lm_last_offset», denote_unfold] <;> rfl

/-- `def __sr_lm_set2(x, a1, a2)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a1`, `a2`）。 -/
def «__sr_lm_set2» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "[]=" [← var "a1", ← var "a2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_set2_eq» (call : Callee) : denote call RegexpForms.«__sr_lm_set2».body = «__sr_lm_set2» call := by
  simp only [RegexpForms.«__sr_lm_set2», «__sr_lm_set2», denote_unfold] <;> rfl

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))) (do isAM "Range" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call RegexpForms.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [RegexpForms.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def __sr_re_escape(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_re_escape» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← (if (← isAM "Symbol" (← var "x")).truthy then (do dispatch call (← var "x") "to_s" []) else (do var "x")))
  let _ ← orM (do isAM "String" (← var "s")) (do dispatch call .nil "%oom:Regexp.escape of a value other than a String or a Symbol" [])
  dispatch call (← sendBlock call (← dispatch call (← var "s") "%fresh" [← strLit "chars"]) "map" [] (blockM ["c"] ["c"] (do
    if (← dispatch call (← dispatch call (← strLit "[]{}()|-*.\\?+^$#") "dup" []) "include?" [← var "c"]).truthy then
      dispatch call (← binop .add (← strLit "\\") (← var "c")) "%str_new" []
    else
      if (← binop .eq (← var "c") (← strLit " ")).truthy then
        strLit "\\ "
      else
        if (← binop .eq (← var "c") (← strLit "\n")).truthy then
          strLit "\\n"
        else
          if (← binop .eq (← var "c") (← strLit "\t")).truthy then
            strLit "\\t"
          else
            if (← binop .eq (← var "c") (← strLit "\x0d")).truthy then
              strLit "\\r"
            else
              if (← binop .eq (← var "c") (← strLit "\x0c")).truthy then
                strLit "\\f"
              else
                if (← binop .eq (← var "c") (← strLit "\x0b")).truthy then
                  strLit "\\v"
                else
                  var "c"
  ))) "join" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_re_escape_eq» (call : Callee) : denote call RegexpForms.«__sr_re_escape».body = «__sr_re_escape» call := by
  simp only [RegexpForms.«__sr_re_escape», «__sr_re_escape», denote_unfold] <;> rfl

/-- `def __sr_re_union(xs)` を翻訳した Lean のコード（引数はローカル変数 `xs`）。 -/
def «__sr_re_union» (call : Callee) : RubyM Value := do
  let _ ← assign "ys" (← (if (← andM (do binop .eq (← dispatch call (← var "xs") "size" []) (← lit 1)) (do isAM "Array" (← dispatch call (← var "xs") "[]" [← lit 0]))).truthy then (do dispatch call (← var "xs") "[]" [← lit 0]) else (do var "xs")))
  let _ ← sendBlock call (← var "ys") "each" [] (blockM ["y"] ["y"] (do
    andM (do orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "y")) (do andM (do binop .gt (← dispatch call (← var "ys") "size" []) (← lit 1)) (do isAM "Symbol" (← var "y")))) (do binop .eq (.bool true) (← var "y"))) (do binop .eq (.bool false) (← var "y"))) (do isAM "Integer" (← var "y"))) (do isAM "Float" (← var "y"))) (do raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← (if (← orM (do isAM "Numeric" (← var "y")) (do isAM "Symbol" (← var "y"))).truthy then (do dispatch call .nil "%conv" [← strLit "%class", ← var "y"]) else (do dispatch call (← var "y") "inspect" [])), ← strLit " into String"]))
  ))
  let _ ← andM (do sendBlock call (← var "ys") "any?" [] (blockM ["y"] ["y"] (do
    andM (do andM (do notM (← isAM "String" (← var "y"))) (do notM (← isAM "Symbol" (← var "y")))) (do notM (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← var "y"]))
  ))) (do dispatch call .nil "%oom:Regexp.union of a value other than a Regexp, a String or a Symbol" [])
  let _ ← assign "zs" (← sendBlock call (← var "ys") "map" [] (blockM ["y"] ["y"] (do
    if (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← var "y"]).truthy then
      dispatch call (← var "y") "to_s" []
    else
      dispatch call (← call "__sr_re_escape" [← var "y"]) "%str_new" []
  )))
  if (← andM (do binop .eq (← dispatch call (← var "ys") "size" []) (← lit 1)) (do dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← dispatch call (← var "ys") "[]" [← lit 0]])).truthy then
    dispatch call (← var "ys") "[]" [← lit 0]
  else
    dispatch call (← (if (← dispatch call (← var "ys") "empty?" []).truthy then (do strLit "(?!)") else (do dispatch call (← var "zs") "join" [← strLit "|"]))) "%regexp" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_re_union_eq» (call : Callee) : denote call RegexpForms.«__sr_re_union».body = «__sr_re_union» call := by
  simp only [RegexpForms.«__sr_re_union», «__sr_re_union», denote_unfold] <;> rfl

/-- `def group_digits(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «group_digits» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← assign "%rm0" (← dispatch call (← var "text") "%gsub_md" [← dispatch call (← strLit "(\\d)(?=(\\d{3})+$)") "%regexp" [← lit 0], ← strLit ""])
  let _ ← assign "%rv0" (← sendBlock call (← var "text") "%gsub_blk" [← dispatch call (← strLit "(\\d)(?=(\\d{3})+$)") "%regexp" [← lit 0]] (blockM ["%bm"] ["%bm"] (do
    let _ ← assign "$~" (← var "%bm")
    dispatch call (← interp [← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil)), ← strLit "_"]) "%str_new" []
  )))
  let _ ← assign "$~" (← var "%rm0")
  var "%rv0"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «group_digits_eq» (call : Callee) : denote call RegexpForms.«group_digits».body = «group_digits» call := by
  simp only [RegexpForms.«group_digits», «group_digits», denote_unfold] <;> rfl

/-- `def last_group(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «last_group» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← if (← (if (← isAM "NilClass" (← var "line")).truthy then (do pure .nil) else (do (if (← assign "$~" (← dispatch call (← var "line") "%tilde" [← dispatch call (← strLit "^(\\w+)(?:=(\\w+))?$") "%regexp" [← lit 0]])).truthy then (do dispatch call (← var "$~") "begin" [← lit 0]) else (do pure .nil))))).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit "none"])
    )
  dispatch call (← interp [← andM (do var "$~") (do dispatch call (← dispatch call (← dispatch call (← var "$~") "captures" []) "compact" []) "last" []), ← strLit " of ", ← dispatch call (← (do let _ ← assign "__sr_2" (← lit (-2)); andM (do var "$~") (do (if (← isAM "Range" (← var "__sr_2")).truthy then (do raiseCM "TypeError" (← strLit "no implicit conversion of Range into Integer")) else (do dispatch call (← var "$~") "[]" [← var "__sr_2"]))))) "inspect" []]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_group_eq» (call : Callee) : denote call RegexpForms.«last_group».body = «last_group» call := by
  simp only [RegexpForms.«last_group», «last_group», denote_unfold] <;> rfl

/-- `def take_header(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «take_header» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← assign "rest" (← call "__sr_dup_of" [← var "line"])
  let _ ← assign "name" (← (do let _ ← dispatch call (← var "rest") "<<" [← strLit ""]; andM (do assign "$~" (← dispatch call (← var "rest") "%match_md" [← dispatch call (← strLit "\\A\\[(\\w+)\\] ?") "%regexp" [← lit 0]])) (do (do let _ ← assign "__sr_6" (← lit 1); (if (← binop .lt (← var "__sr_6") (← dispatch call (← var "$~") "size" [])).truthy then (do (do let _ ← andM (do isAM "NilClass" (← dispatch call (← var "$~") "[]" [← var "__sr_6"])) (do dispatch call .nil "%oom:String#slice! of a group that did not match" []); let _ ← dispatch call (← var "rest") "[]=" [← dispatch call (← var "$~") "begin" [← var "__sr_6"], ← dispatch call (← dispatch call (← var "$~") "[]" [← var "__sr_6"]) "size" [], ← dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit ""]]; (if (← orM (do isAM "String" (← var "$~")) (do isAM "MatchData" (← var "$~"))).truthy then (do (do let _ ← assign "%fs1" (← dispatch call (← var "$~") "[]" [← var "__sr_6"]); (if (← isAM "String" (← var "%fs1")).truthy then (do dispatch call (← var "%fs1") "%str_new" []) else (do var "%fs1")))) else (do dispatch call (← var "$~") "[]" [← var "__sr_6"])))) else (do pure .nil))))))
  arrLit [← var "name", ← andM (do var "$~") (do (if (← orM (do isAM "String" (← var "$~")) (do isAM "MatchData" (← var "$~"))).truthy then (do (do let _ ← assign "%fs2" (← dispatch call (← var "$~") "[]" [← lit 0]); (if (← isAM "String" (← var "%fs2")).truthy then (do dispatch call (← var "%fs2") "%str_new" []) else (do var "%fs2")))) else (do dispatch call (← var "$~") "[]" [← lit 0]))), ← var "rest"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «take_header_eq» (call : Callee) : denote call RegexpForms.«take_header».body = «take_header» call := by
  simp only [RegexpForms.«take_header», «take_header», denote_unfold] <;> rfl

/-- `def keep_match(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «keep_match» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← if (← assign "$~" (← dispatch call (← strLit "k1") "%tilde" [← dispatch call (← strLit "k(\\d)") "%regexp" [← lit 0]])).truthy then (do
      dispatch call (← var "$~") "begin" [← lit 0]
    ) else (do
      pure .nil
    )
  let _ ← assign "saved" (← var "$~")
  let _ ← if (← isAM "NilClass" (← var "line")).truthy then (do
      pure .nil
    ) else (do
      if (← assign "$~" (← dispatch call (← var "line") "%tilde" [← dispatch call (← strLit "z(.)") "%regexp" [← lit 0]])).truthy then
        dispatch call (← var "$~") "begin" [← lit 0]
      else
        pure .nil
    )
  let _ ← assign "inner" (← (if (← var "$~").truthy then (do (if (← orM (do isAM "String" (← var "$~")) (do isAM "MatchData" (← var "$~"))).truthy then (do (do let _ ← assign "%fs3" (← dispatch call (← var "$~") "[]" [← lit 1]); (if (← isAM "String" (← var "%fs3")).truthy then (do dispatch call (← var "%fs3") "%str_new" []) else (do var "%fs3")))) else (do dispatch call (← var "$~") "[]" [← lit 1]))) else (do pure .nil)))
  let _ ← assign "$~" (← (do let _ ← assign "__sr_3" (← var "saved"); (if (← orM (do isAM "NilClass" (← var "__sr_3")) (do dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "MatchData"]) "===" [← var "__sr_3"])).truthy then (do var "__sr_3") else (do raiseCM "TypeError" (← interp [← strLit "wrong argument type ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "__sr_3"], ← strLit " (expected MatchData)"])))))
  arrLit [← var "inner", ← (if (← var "$~").truthy then (do (if (← orM (do isAM "String" (← var "$~")) (do isAM "MatchData" (← var "$~"))).truthy then (do (do let _ ← assign "%fs4" (← dispatch call (← var "$~") "[]" [← lit 1]); (if (← isAM "String" (← var "%fs4")).truthy then (do dispatch call (← var "%fs4") "%str_new" []) else (do var "%fs4")))) else (do dispatch call (← var "$~") "[]" [← lit 1]))) else (do pure .nil))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «keep_match_eq» (call : Callee) : denote call RegexpForms.«keep_match».body = «keep_match» call := by
  simp only [RegexpForms.«keep_match», «keep_match», denote_unfold] <;> rfl

/-- `def replace_first(line, word)` を翻訳した Lean のコード（引数はローカル変数 `line`, `word`）。 -/
def «replace_first» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  rescueM (do
    let _ ← assign "t" (← call "__sr_dup_of" [← var "line"])
    let _ ← assign "new" (← (do let _ ← assign "$~" (← dispatch call (← var "t") "%match_md" [← dispatch call (← strLit "(\\d+)") "%regexp" [← lit 0]]); call "__sr_lm_set2" [← var "t", ← dispatch call (← strLit "(\\d+)") "%regexp" [← lit 0], ← var "word"]))
    arrLit [← var "t", ← (if (← var "$~").truthy then (do (if (← orM (do isAM "String" (← var "$~")) (do isAM "MatchData" (← var "$~"))).truthy then (do (do let _ ← assign "%fs5" (← dispatch call (← var "$~") "[]" [← lit 1]); (if (← isAM "String" (← var "%fs5")).truthy then (do dispatch call (← var "%fs5") "%str_new" []) else (do var "%fs5")))) else (do dispatch call (← var "$~") "[]" [← lit 1]))) else (do pure .nil)), ← var "new"]
  ) [{ classes := ["IndexError"], var := some (.var "e") }] [
    (do
      arrLit [← dispatch call (← var "e") "message" [], ← var "$~"]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «replace_first_eq» (call : Callee) : denote call RegexpForms.«replace_first».body = «replace_first» call := by
  simp only [RegexpForms.«replace_first», «replace_first», denote_unfold] <;> rfl

/-- `def kind(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «kind» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Regexp"]) "===" [← var "x"]).truthy then (do
      returnM (← dispatch call (← interp [← strLit "pattern ", ← dispatch call (← var "x") "source" []]) "%str_new" [])
    ) else (do
      pure .nil
    )
  if (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "MatchData"]) "===" [← var "x"]).truthy then
    dispatch call (← interp [← strLit "match ", ← dispatch call (← var "x") "[]" [← lit 0]]) "%str_new" []
  else
    dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit "other"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «kind_eq» (call : Callee) : denote call RegexpForms.«kind».body = «kind» call := by
  simp only [RegexpForms.«kind», «kind», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RegexpForms.Code
