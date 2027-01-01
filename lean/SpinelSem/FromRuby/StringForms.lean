-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/string_forms.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.StringForms

open SpinelSem

/-- `def __sr_lm_sub2(x, a1, a2)` -/
def «__sr_lm_sub2» : MethodDef where
  name := "__sr_lm_sub2"
  params := ["x", "a1", "a2"]
  body := (.send (.var "x") "%fresh" [(.str "sub"), (.var "a1"), (.var "a2")])

/-- `def __sr_lm_split(x, a)` -/
def «__sr_lm_split» : MethodDef where
  name := "__sr_lm_split"
  params := ["x", "a"]
  body := (.send (.var "x") "%fresh" [(.str "split"), (.var "a")])

/-- `def __sr_chomp(line, sep)` -/
def «__sr_chomp» : MethodDef where
  name := "__sr_chomp"
  params := ["line", "sep"]
  body := (.seq (.ite (.binop .eq (.var "sep") (.str "\n")) .nil (.ret (.send (.var "line") "%fresh" [(.str "delete_suffix"), (.var "sep")]))) (.ite (.send (.var "line") "end_with?" [(.str "\n")]) (.send (.var "line") "%fresh" [(.str "chomp")]) (.var "line")))

/-- `def __sr_separator(sep)` -/
def «__sr_separator» : MethodDef where
  name := "__sr_separator"
  params := ["sep"]
  body := (.ite (.andOp (.isA (.var "sep") "String") (.notOp (.send (.var "sep") "empty?" []))) .nil (.send .nil "%oom:chomp: with an empty separator or a limit" []))

/-- `def __sr_lines(s, sep, chomp)` -/
def «__sr_lines» : MethodDef where
  name := "__sr_lines"
  params := ["s", "sep", "chomp"]
  body := (.seq (.ite (.isA (.var "s") "String") .nil (.send .nil "%oom:lines(chomp:) of this class" [])) (.seq (.ite (.binop .eq (.var "sep") (.str "")) (.ret (.call "__sr_blank_lines" [(.var "s"), (.ite (.var "chomp") (.bool true) (.bool false))])) .nil) (.seq (.ite (.orOp (.isA (.var "sep") "NilClass") (.notOp (.var "chomp"))) (.ret (.send (.var "s") "%fresh" [(.str "lines"), (.var "sep")])) .nil) (.seq (.call "__sr_separator" [(.var "sep")]) (.sendBlock (.send (.var "s") "%fresh" [(.str "lines"), (.var "sep")]) "map" [] ["line"] ["line"] (.call "__sr_chomp" [(.var "line"), (.var "sep")]))))))

/-- `def __sr_blank_lines(x, chomp)` -/
def «__sr_blank_lines» : MethodDef where
  name := "__sr_blank_lines"
  params := ["x", "chomp"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.assign "i" (.int 0)) (.seq (.assign "a" (.assign "b" (.int (-1)))) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "x") "size" [])) (.seq (.ite (.andOp (.var "a") (.binop .lt (.var "a") (.var "i"))) (.assign "a" (.send (.var "x") "index" [(.str "\n\n"), (.var "i")])) .nil) (.seq (.ite (.andOp (.var "b") (.binop .lt (.var "b") (.var "i"))) (.assign "b" (.send (.var "x") "index" [(.str "\n\x0d\n"), (.var "i")])) .nil) (.ite (.andOp (.isA (.var "a") "NilClass") (.isA (.var "b") "NilClass")) (.seq (.send (.var "out") "push" [(.send (.var "x") "[]" [(.var "i"), (.send (.var "x") "size" [])])]) (.assign "i" (.send (.var "x") "size" []))) (.seq (.assign "wide" (.orOp (.isA (.var "a") "NilClass") (.andOp (.notOp (.isA (.var "b") "NilClass")) (.binop .lt (.var "b") (.var "a"))))) (.seq (.assign "j" (.ite (.var "wide") (.var "b") (.var "a"))) (.seq (.assign "k" (.binop .add (.var "j") (.ite (.var "wide") (.int 3) (.int 2)))) (.seq (.assign "n" (.int 0)) (.seq (.whileLoop (.andOp (.andOp (.var "chomp") (.binop .lt (.var "n") (.binop .sub (.var "j") (.var "i")))) (.binop .eq (.send (.var "x") "[]" [(.binop .sub (.binop .sub (.var "j") (.int 1)) (.var "n"))]) (.str "\x0d"))) (.assign "n" (.binop .add (.var "n") (.int 1)))) (.seq (.send (.var "out") "push" [(.ite (.var "chomp") (.send (.var "x") "[]" [(.var "i"), (.binop .sub (.binop .sub (.var "j") (.var "i")) (.binop .mod (.var "n") (.int 2)))]) (.send (.var "x") "[]" [(.var "i"), (.binop .sub (.var "k") (.var "i"))]))]) (.seq (.assign "i" (.var "k")) (.whileLoop (.orOp (.binop .eq (.send (.var "x") "[]" [(.var "i")]) (.str "\n")) (.binop .eq (.send (.var "x") "[]" [(.var "i"), (.int 2)]) (.str "\x0d\n"))) (.assign "i" (.binop .add (.var "i") (.ite (.binop .eq (.send (.var "x") "[]" [(.var "i")]) (.str "\n")) (.int 1) (.int 2)))))))))))))))) (.var "out")))))

/-- `def __sr_dup_of(x)` -/
def «__sr_dup_of» : MethodDef where
  name := "__sr_dup_of"
  params := ["x"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.ret (.var "x")) .nil) (.send (.var "x") "dup" []))

/-- `def __sr_split_limit(x, n)` -/
def «__sr_split_limit» : MethodDef where
  name := "__sr_split_limit"
  params := ["x", "n"]
  body := (.seq (.orOp (.andOp (.isA (.var "x") "String") (.isA (.var "n") "Integer")) (.send .nil "%oom:split with a limit" [])) (.ite (.andOp (.binop .eq (.var "n") (.int 1)) (.notOp (.send (.var "x") "empty?" []))) (.arr [(.call "__sr_dup_of" [(.var "x")])]) (.seq (.assign "y" (.send (.var "x") "%fresh" [(.str "sub"), (.send (.str "\\A[\\t\\n\\v\\f\\r ]+") "%regexp" [(.int 0)]), (.str "")])) (.ite (.send (.var "y") "empty?" []) (.ite (.orOp (.send (.var "x") "empty?" []) (.binop .eq (.var "n") (.int 0))) (.arr []) (.arr [(.str "")])) (.send (.var "y") "%fresh" [(.str "split"), (.send (.str "[\\t\\n\\v\\f\\r ]+") "%regexp" [(.int 0)]), (.var "n")])))))

/-- `def __sr_each_byte(x)` -/
def «__sr_each_byte» : MethodDef where
  name := "__sr_each_byte"
  params := ["x"]
  body := (.ite (.isA (.var "x") "String") (.send (.var "x") "bytes" []) (.send (.var "x") "each_byte" []))

/-- `def __sr_paragraphs(x, chomp)` -/
def «__sr_paragraphs» : MethodDef where
  name := "__sr_paragraphs"
  params := ["x", "chomp"]
  body := (.seq (.ite (.notOp (.isA (.var "x") "String")) (.ret (.ite (.var "chomp") (.send (.send (.call "__sr_lines" [(.var "x"), (.str ""), (.bool true)]) "each" []) "to_a" []) (.send (.send (.var "x") "each_line" [(.str "")]) "to_a" []))) .nil) (.seq (.assign "out" (.arr [])) (.seq (.assign "i" (.int 0)) (.seq (.assign "a" (.assign "b" (.int (-1)))) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "x") "size" [])) (.seq (.ite (.andOp (.var "a") (.binop .lt (.var "a") (.var "i"))) (.assign "a" (.send (.var "x") "index" [(.str "\n\n"), (.var "i")])) .nil) (.seq (.ite (.andOp (.var "b") (.binop .lt (.var "b") (.var "i"))) (.assign "b" (.send (.var "x") "index" [(.str "\n\x0d\n"), (.var "i")])) .nil) (.ite (.andOp (.isA (.var "a") "NilClass") (.isA (.var "b") "NilClass")) (.seq (.send (.var "out") "push" [(.send (.var "x") "[]" [(.var "i"), (.send (.var "x") "size" [])])]) (.assign "i" (.send (.var "x") "size" []))) (.seq (.assign "wide" (.orOp (.isA (.var "a") "NilClass") (.andOp (.notOp (.isA (.var "b") "NilClass")) (.binop .lt (.var "b") (.var "a"))))) (.seq (.assign "j" (.ite (.var "wide") (.var "b") (.var "a"))) (.seq (.assign "k" (.binop .add (.var "j") (.ite (.var "wide") (.int 3) (.int 2)))) (.seq (.assign "n" (.int 0)) (.seq (.whileLoop (.andOp (.andOp (.var "chomp") (.binop .lt (.var "n") (.binop .sub (.var "j") (.var "i")))) (.binop .eq (.send (.var "x") "[]" [(.binop .sub (.binop .sub (.var "j") (.int 1)) (.var "n"))]) (.str "\x0d"))) (.assign "n" (.binop .add (.var "n") (.int 1)))) (.seq (.send (.var "out") "push" [(.ite (.var "chomp") (.send (.var "x") "[]" [(.var "i"), (.binop .sub (.binop .sub (.var "j") (.var "i")) (.binop .mod (.var "n") (.int 2)))]) (.send (.var "x") "[]" [(.var "i"), (.binop .sub (.var "k") (.var "i"))]))]) (.seq (.assign "i" (.var "k")) (.whileLoop (.orOp (.binop .eq (.send (.var "x") "[]" [(.var "i")]) (.str "\n")) (.binop .eq (.send (.var "x") "[]" [(.var "i"), (.int 2)]) (.str "\x0d\n"))) (.assign "i" (.binop .add (.var "i") (.ite (.binop .eq (.send (.var "x") "[]" [(.var "i")]) (.str "\n")) (.int 1) (.int 2)))))))))))))))) (.var "out"))))))

/-- `def __sr_each_codepoint(x)` -/
def «__sr_each_codepoint» : MethodDef where
  name := "__sr_each_codepoint"
  params := ["x"]
  body := (.ite (.andOp (.isA (.var "x") "String") (.send (.var "x") "valid_encoding?" [])) (.send (.var "x") "codepoints" []) (.send (.var "x") "each_codepoint" []))

/-- `def slug(title)` -/
def «slug» : MethodDef where
  name := "slug"
  params := ["title"]
  body := (.seq (.assign "s" (.send (.send (.sendBlock (.send (.var "title") "%fresh" [(.str "split"), (.str " ")]) "map" [] ["w"] ["w"] (.send (.var "w") "%fresh" [(.str "downcase")])) "join" [(.str "-")]) "%str_new" [])) (.seq (.send (.var "s") "<<" [(.str ".")]) (.seq (.send (.var "s") "delete_suffix!" [(.str ".")]) (.var "s"))))

/-- `def command(line)` -/
def «command» : MethodDef where
  name := "command"
  params := ["line"]
  body := (.seq (.masgn [(.var "name"), (.var "rest")] [(.call "__sr_split_limit" [(.var "line"), (.int 2)])]) (.seq (.send (.var "name") "<<" [(.str ":")]) (.arr [(.var "name"), (.var "rest")])))

/-- `def checksum(text)` -/
def «checksum» : MethodDef where
  name := "checksum"
  params := ["text"]
  body := (.binop .mod (.sendBlock (.send (.send (.call "__sr_each_byte" [(.var "text")]) "each" []) "with_index" [(.int 1)]) "sum" [] ["b", "i"] ["b", "i"] (.binop .mul (.var "b") (.var "i"))) (.int 256))

/-- `def paragraphs(text)` -/
def «paragraphs» : MethodDef where
  name := "paragraphs"
  params := ["text"]
  body := (.sendBlock (.call "__sr_paragraphs" [(.var "text"), (.bool true)]) "map" [] ["x"] ["x"] (.send (.send (.send (.var "x") "%fresh" [(.str "split"), (.str "\n")]) "join" [(.str " ")]) "%str_new" []))

/-- `def quoted(word)` -/
def «quoted» : MethodDef where
  name := "quoted"
  params := ["word"]
  body := (.send (.binop .add (.binop .add (.str "'") (.send (.var "word") "gsub" [(.send (.str "'") "%regexp" [(.int 0)]), (.str "'\\\\''")])) (.str "'")) "%str_new" [])

/-- `def camel(name)` -/
def «camel» : MethodDef where
  name := "camel"
  params := ["name"]
  body := (.seq (.assign "$~" .nil) (.seq (.assign "words" (.seq (.assign "__sr_1" (.call "__sr_lm_sub2" [(.var "name"), (.send .nil "%conv" [(.str "%str_lit"), (.str "__")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "_")])])) (.call "__sr_lm_split" [(.var "__sr_1"), (.send (.str "_|-") "%regexp" [(.int 0)])]))) (.send (.binop .add (.send (.var "words") "[]" [(.int 0)]) (.send (.sendBlock (.send (.var "words") "drop" [(.int 1)]) "map" [] ["w"] ["w"] (.seq (.assign "%rm0" (.send (.var "w") "%gsub_md" [(.send (.str "\\A(.)") "%regexp" [(.int 0)]), (.str "")])) (.seq (.assign "%rv0" (.sendBlock (.var "w") "%gsub_blk" [(.send (.str "\\A(.)") "%regexp" [(.int 0)])] ["%bm"] ["%bm"] (.seq (.assign "$~" (.var "%bm")) (.send (.ite (.var "$~") (.send (.var "$~") "[]" [(.int 1)]) .nil) "%fresh" [(.str "upcase")])))) (.seq (.assign "$~" (.var "%rm0")) (.var "%rv0"))))) "join" [])) "%str_new" [])))

/-- `def tagged(a, b)` -/
def «tagged» : MethodDef where
  name := "tagged"
  params := ["a", "b"]
  body := (.seq (.assign "s" (.binop .add (.var "a") (.var "b"))) (.seq (.ite (.isA (.var "s") "String") (.assign "s" (.send (.var "s") "%str_new" [])) (.var "s")) (.seq (.send (.var "s") "<<" [(.str "!")]) (.seq (.ite (.isA (.var "s") "String") (.seq (.assign "t" (.send (.var "s") "[]" [(.int 0), (.int 2)])) (.ite (.isA (.var "t") "String") (.assign "t" (.send (.var "t") "%str_new" [])) (.var "t"))) (.assign "t" (.send (.var "s") "[]" [(.int 0), (.int 2)]))) (.seq (.send (.var "t") "upcase!" []) (.arr [(.var "s"), (.var "t"), (.var "a")]))))))

/-- `tests/programs/string_forms.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_lm_sub2»,
  .defn «__sr_lm_split»,
  .defn «__sr_chomp»,
  .defn «__sr_separator»,
  .defn «__sr_lines»,
  .defn «__sr_blank_lines»,
  .defn «__sr_dup_of»,
  .defn «__sr_split_limit»,
  .defn «__sr_each_byte»,
  .defn «__sr_paragraphs»,
  .defn «__sr_each_codepoint»,
  .defn «slug»,
  .defn «command»,
  .defn «checksum»,
  .defn «paragraphs»,
  .defn «quoted»,
  .defn «camel»,
  .defn «tagged»,
  .expr (.seq (.send .nil "%conv" [(.str "%ascii_utf8")]) (.pOut [(.call "slug" [(.send .nil "%conv" [(.str "%str_lit"), (.str "  Hello  Big World ")])]), (.call "slug" [(.send .nil "%conv" [(.str "%str_lit"), (.str "")])])])),
  .expr (.pOut [(.call "command" [(.send .nil "%conv" [(.str "%str_lit"), (.str "add  one two")])]), (.call "command" [(.send .nil "%conv" [(.str "%str_lit"), (.str "  quit now")])])]),
  .expr (.pOut [(.call "checksum" [(.send .nil "%conv" [(.str "%str_lit"), (.str "abc")])]), (.call "checksum" [(.send .nil "%conv" [(.str "%str_lit"), (.str "")])])]),
  .expr (.pOut [(.call "paragraphs" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a\nb\n\n\nc\n")])]), (.call "paragraphs" [(.send .nil "%conv" [(.str "%str_lit"), (.str "")])])]),
  .expr (.puts [(.call "quoted" [(.send .nil "%conv" [(.str "%str_lit"), (.str "it's")])]), (.call "quoted" [(.send .nil "%conv" [(.str "%str_lit"), (.str "ok")])])]),
  .expr (.pOut [(.call "camel" [(.send .nil "%conv" [(.str "%str_lit"), (.str "read__line-count")])]), (.call "camel" [(.send .nil "%conv" [(.str "%str_lit"), (.str "x")])])]),
  .expr (.pOut [(.call "tagged" [(.send .nil "%conv" [(.str "%str_lit"), (.str "ab")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "cd")])])]),
  .expr (.assign "names" (.sendBlock (.arr [(.send .nil "%conv" [(.str "%str_lit"), (.str "a")]), (.send .nil "%conv" [(.str "%str_lit"), (.str "b")])]) "map" [] ["x"] ["x"] (.send (.binop .add (.var "x") (.str "1")) "%str_new" []))),
  .expr (.sendBlock (.var "names") "each" [] ["x"] ["x"] (.send (.var "x") "<<" [(.str "?")])),
  .expr (.pOut [(.var "names"), (.binop .mod (.str "%03d") (.int 7))]),
  .expr (.assign "t" (.send (.str "a.b.c") "%str_new" [])),
  .expr (.pOut [(.sendBlock (.var "t") "sub!" [(.send (.str "\\.") "%regexp" [(.int 0)])] ["m"] ["m"] (.seq (.ite (.isA (.var "m") "String") (.assign "m" (.send (.var "m") "%str_new" [])) .nil) (.send (.interp [(.str "<"), (.var "m"), (.str ">")]) "%str_new" []))), (.sendBlock (.var "t") "gsub!" [(.send (.str "z") "%regexp" [(.int 0)])] [] [] (.send .nil "%conv" [(.str "%str_lit"), (.str "?")])), (.var "t")]),
  .expr (.pOut [(.send (.call "__sr_each_codepoint" [(.send .nil "%conv" [(.str "%str_lit"), (.str "héy")])]) "to_a" []), (.send (.call "__sr_each_byte" [(.send .nil "%conv" [(.str "%str_lit"), (.str "héy")])]) "size" []), (.call "__sr_split_limit" [(.send .nil "%conv" [(.str "%str_lit"), (.str "a b ")]), (.int (-1))])]),
  .expr (.sendBlock (.send (.call "__sr_each_byte" [(.send .nil "%conv" [(.str "%str_lit"), (.str "ab")])]) "each" []) "with_index" [] ["b", "i"] ["b", "i"] (.puts [(.interp [(.var "i"), (.str ": "), (.var "b")])])),
  .expr (.sendBlock (.call "__sr_paragraphs" [(.send .nil "%conv" [(.str "%str_lit"), (.str "x\n\ny")]), (.bool false)]) "each" [] ["l"] ["l"] (.pOut [(.var "l")]))]

end SpinelSem.FromRuby.StringForms

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.StringForms.Code

open SpinelSem

/-- `def __sr_lm_sub2(x, a1, a2)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a1`, `a2`）。 -/
def «__sr_lm_sub2» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "%fresh" [← strLit "sub", ← var "a1", ← var "a2"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_sub2_eq» (call : Callee) : denote call StringForms.«__sr_lm_sub2».body = «__sr_lm_sub2» call := by
  simp only [StringForms.«__sr_lm_sub2», «__sr_lm_sub2», denote_unfold] <;> rfl

/-- `def __sr_lm_split(x, a)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`）。 -/
def «__sr_lm_split» (call : Callee) : RubyM Value := do
  dispatch call (← var "x") "%fresh" [← strLit "split", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lm_split_eq» (call : Callee) : denote call StringForms.«__sr_lm_split».body = «__sr_lm_split» call := by
  simp only [StringForms.«__sr_lm_split», «__sr_lm_split», denote_unfold] <;> rfl

/-- `def __sr_chomp(line, sep)` を翻訳した Lean のコード（引数はローカル変数 `line`, `sep`）。 -/
def «__sr_chomp» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .eq (← var "sep") (← strLit "\n")).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← var "line") "%fresh" [← strLit "delete_suffix", ← var "sep"])
    )
  if (← dispatch call (← var "line") "end_with?" [← strLit "\n"]).truthy then
    dispatch call (← var "line") "%fresh" [← strLit "chomp"]
  else
    var "line"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_chomp_eq» (call : Callee) : denote call StringForms.«__sr_chomp».body = «__sr_chomp» call := by
  simp only [StringForms.«__sr_chomp», «__sr_chomp», denote_unfold] <;> rfl

/-- `def __sr_separator(sep)` を翻訳した Lean のコード（引数はローカル変数 `sep`）。 -/
def «__sr_separator» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "String" (← var "sep")) (do notM (← dispatch call (← var "sep") "empty?" []))).truthy then
    pure .nil
  else
    dispatch call .nil "%oom:chomp: with an empty separator or a limit" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_separator_eq» (call : Callee) : denote call StringForms.«__sr_separator».body = «__sr_separator» call := by
  simp only [StringForms.«__sr_separator», «__sr_separator», denote_unfold] <;> rfl

/-- `def __sr_lines(s, sep, chomp)` を翻訳した Lean のコード（引数はローカル変数 `s`, `sep`, `chomp`）。 -/
def «__sr_lines» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "s")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:lines(chomp:) of this class" []
    )
  let _ ← if (← binop .eq (← var "sep") (← strLit "")).truthy then (do
      returnM (← call "__sr_blank_lines" [← var "s", ← (if (← var "chomp").truthy then (do pure (.bool true)) else (do pure (.bool false)))])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "sep")) (do notM (← var "chomp"))).truthy then (do
      returnM (← dispatch call (← var "s") "%fresh" [← strLit "lines", ← var "sep"])
    ) else (do
      pure .nil
    )
  let _ ← call "__sr_separator" [← var "sep"]
  sendBlock call (← dispatch call (← var "s") "%fresh" [← strLit "lines", ← var "sep"]) "map" [] (blockM ["line"] ["line"] (do
    call "__sr_chomp" [← var "line", ← var "sep"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_lines_eq» (call : Callee) : denote call StringForms.«__sr_lines».body = «__sr_lines» call := by
  simp only [StringForms.«__sr_lines», «__sr_lines», denote_unfold] <;> rfl

/-- `def __sr_blank_lines(x, chomp)` を翻訳した Lean のコード（引数はローカル変数 `x`, `chomp`）。 -/
def «__sr_blank_lines» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← assign "i" (← lit 0)
  let _ ← assign "a" (← assign "b" (← lit (-1)))
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "x") "size" [])) (do
    let _ ← if (← andM (do var "a") (do binop .lt (← var "a") (← var "i"))).truthy then (do
        assign "a" (← dispatch call (← var "x") "index" [← strLit "\n\n", ← var "i"])
      ) else (do
        pure .nil
      )
    let _ ← if (← andM (do var "b") (do binop .lt (← var "b") (← var "i"))).truthy then (do
        assign "b" (← dispatch call (← var "x") "index" [← strLit "\n\x0d\n", ← var "i"])
      ) else (do
        pure .nil
      )
    if (← andM (do isAM "NilClass" (← var "a")) (do isAM "NilClass" (← var "b"))).truthy then
      let _ ← dispatch call (← var "out") "push" [← dispatch call (← var "x") "[]" [← var "i", ← dispatch call (← var "x") "size" []]]
      assign "i" (← dispatch call (← var "x") "size" [])
    else
      let _ ← assign "wide" (← orM (do isAM "NilClass" (← var "a")) (do andM (do notM (← isAM "NilClass" (← var "b"))) (do binop .lt (← var "b") (← var "a"))))
      let _ ← assign "j" (← (if (← var "wide").truthy then (do var "b") else (do var "a")))
      let _ ← assign "k" (← binop .add (← var "j") (← (if (← var "wide").truthy then (do lit 3) else (do lit 2))))
      let _ ← assign "n" (← lit 0)
      let _ ← whileM (do andM (do andM (do var "chomp") (do binop .lt (← var "n") (← binop .sub (← var "j") (← var "i")))) (do binop .eq (← dispatch call (← var "x") "[]" [← binop .sub (← binop .sub (← var "j") (← lit 1)) (← var "n")]) (← strLit "\x0d"))) (do
        assign "n" (← binop .add (← var "n") (← lit 1))
      )
      let _ ← dispatch call (← var "out") "push" [← (if (← var "chomp").truthy then (do dispatch call (← var "x") "[]" [← var "i", ← binop .sub (← binop .sub (← var "j") (← var "i")) (← binop .mod (← var "n") (← lit 2))]) else (do dispatch call (← var "x") "[]" [← var "i", ← binop .sub (← var "k") (← var "i")]))]
      let _ ← assign "i" (← var "k")
      whileM (do orM (do binop .eq (← dispatch call (← var "x") "[]" [← var "i"]) (← strLit "\n")) (do binop .eq (← dispatch call (← var "x") "[]" [← var "i", ← lit 2]) (← strLit "\x0d\n"))) (do
        assign "i" (← binop .add (← var "i") (← (if (← binop .eq (← dispatch call (← var "x") "[]" [← var "i"]) (← strLit "\n")).truthy then (do lit 1) else (do lit 2))))
      )
  )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_blank_lines_eq» (call : Callee) : denote call StringForms.«__sr_blank_lines».body = «__sr_blank_lines» call := by
  simp only [StringForms.«__sr_blank_lines», «__sr_blank_lines», denote_unfold] <;> rfl

/-- `def __sr_dup_of(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_dup_of» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  dispatch call (← var "x") "dup" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_dup_of_eq» (call : Callee) : denote call StringForms.«__sr_dup_of».body = «__sr_dup_of» call := by
  simp only [StringForms.«__sr_dup_of», «__sr_dup_of», denote_unfold] <;> rfl

/-- `def __sr_split_limit(x, n)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`）。 -/
def «__sr_split_limit» (call : Callee) : RubyM Value := do
  let _ ← orM (do andM (do isAM "String" (← var "x")) (do isAM "Integer" (← var "n"))) (do dispatch call .nil "%oom:split with a limit" [])
  if (← andM (do binop .eq (← var "n") (← lit 1)) (do notM (← dispatch call (← var "x") "empty?" []))).truthy then
    arrLit [← call "__sr_dup_of" [← var "x"]]
  else
    let _ ← assign "y" (← dispatch call (← var "x") "%fresh" [← strLit "sub", ← dispatch call (← strLit "\\A[\\t\\n\\v\\f\\r ]+") "%regexp" [← lit 0], ← strLit ""])
    if (← dispatch call (← var "y") "empty?" []).truthy then
      if (← orM (do dispatch call (← var "x") "empty?" []) (do binop .eq (← var "n") (← lit 0))).truthy then
        arrLit []
      else
        arrLit [← strLit ""]
    else
      dispatch call (← var "y") "%fresh" [← strLit "split", ← dispatch call (← strLit "[\\t\\n\\v\\f\\r ]+") "%regexp" [← lit 0], ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_split_limit_eq» (call : Callee) : denote call StringForms.«__sr_split_limit».body = «__sr_split_limit» call := by
  simp only [StringForms.«__sr_split_limit», «__sr_split_limit», denote_unfold] <;> rfl

/-- `def __sr_each_byte(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_each_byte» (call : Callee) : RubyM Value := do
  if (← isAM "String" (← var "x")).truthy then
    dispatch call (← var "x") "bytes" []
  else
    dispatch call (← var "x") "each_byte" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_each_byte_eq» (call : Callee) : denote call StringForms.«__sr_each_byte».body = «__sr_each_byte» call := by
  simp only [StringForms.«__sr_each_byte», «__sr_each_byte», denote_unfold] <;> rfl

/-- `def __sr_paragraphs(x, chomp)` を翻訳した Lean のコード（引数はローカル変数 `x`, `chomp`）。 -/
def «__sr_paragraphs» (call : Callee) : RubyM Value := do
  let _ ← if (← notM (← isAM "String" (← var "x"))).truthy then (do
      returnM (← (if (← var "chomp").truthy then (do dispatch call (← dispatch call (← call "__sr_lines" [← var "x", ← strLit "", (.bool true)]) "each" []) "to_a" []) else (do dispatch call (← dispatch call (← var "x") "each_line" [← strLit ""]) "to_a" [])))
    ) else (do
      pure .nil
    )
  let _ ← assign "out" (← arrLit [])
  let _ ← assign "i" (← lit 0)
  let _ ← assign "a" (← assign "b" (← lit (-1)))
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "x") "size" [])) (do
    let _ ← if (← andM (do var "a") (do binop .lt (← var "a") (← var "i"))).truthy then (do
        assign "a" (← dispatch call (← var "x") "index" [← strLit "\n\n", ← var "i"])
      ) else (do
        pure .nil
      )
    let _ ← if (← andM (do var "b") (do binop .lt (← var "b") (← var "i"))).truthy then (do
        assign "b" (← dispatch call (← var "x") "index" [← strLit "\n\x0d\n", ← var "i"])
      ) else (do
        pure .nil
      )
    if (← andM (do isAM "NilClass" (← var "a")) (do isAM "NilClass" (← var "b"))).truthy then
      let _ ← dispatch call (← var "out") "push" [← dispatch call (← var "x") "[]" [← var "i", ← dispatch call (← var "x") "size" []]]
      assign "i" (← dispatch call (← var "x") "size" [])
    else
      let _ ← assign "wide" (← orM (do isAM "NilClass" (← var "a")) (do andM (do notM (← isAM "NilClass" (← var "b"))) (do binop .lt (← var "b") (← var "a"))))
      let _ ← assign "j" (← (if (← var "wide").truthy then (do var "b") else (do var "a")))
      let _ ← assign "k" (← binop .add (← var "j") (← (if (← var "wide").truthy then (do lit 3) else (do lit 2))))
      let _ ← assign "n" (← lit 0)
      let _ ← whileM (do andM (do andM (do var "chomp") (do binop .lt (← var "n") (← binop .sub (← var "j") (← var "i")))) (do binop .eq (← dispatch call (← var "x") "[]" [← binop .sub (← binop .sub (← var "j") (← lit 1)) (← var "n")]) (← strLit "\x0d"))) (do
        assign "n" (← binop .add (← var "n") (← lit 1))
      )
      let _ ← dispatch call (← var "out") "push" [← (if (← var "chomp").truthy then (do dispatch call (← var "x") "[]" [← var "i", ← binop .sub (← binop .sub (← var "j") (← var "i")) (← binop .mod (← var "n") (← lit 2))]) else (do dispatch call (← var "x") "[]" [← var "i", ← binop .sub (← var "k") (← var "i")]))]
      let _ ← assign "i" (← var "k")
      whileM (do orM (do binop .eq (← dispatch call (← var "x") "[]" [← var "i"]) (← strLit "\n")) (do binop .eq (← dispatch call (← var "x") "[]" [← var "i", ← lit 2]) (← strLit "\x0d\n"))) (do
        assign "i" (← binop .add (← var "i") (← (if (← binop .eq (← dispatch call (← var "x") "[]" [← var "i"]) (← strLit "\n")).truthy then (do lit 1) else (do lit 2))))
      )
  )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_paragraphs_eq» (call : Callee) : denote call StringForms.«__sr_paragraphs».body = «__sr_paragraphs» call := by
  simp only [StringForms.«__sr_paragraphs», «__sr_paragraphs», denote_unfold] <;> rfl

/-- `def __sr_each_codepoint(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_each_codepoint» (call : Callee) : RubyM Value := do
  if (← andM (do isAM "String" (← var "x")) (do dispatch call (← var "x") "valid_encoding?" [])).truthy then
    dispatch call (← var "x") "codepoints" []
  else
    dispatch call (← var "x") "each_codepoint" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_each_codepoint_eq» (call : Callee) : denote call StringForms.«__sr_each_codepoint».body = «__sr_each_codepoint» call := by
  simp only [StringForms.«__sr_each_codepoint», «__sr_each_codepoint», denote_unfold] <;> rfl

/-- `def slug(title)` を翻訳した Lean のコード（引数はローカル変数 `title`）。 -/
def «slug» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← dispatch call (← sendBlock call (← dispatch call (← var "title") "%fresh" [← strLit "split", ← strLit " "]) "map" [] (blockM ["w"] ["w"] (do
    dispatch call (← var "w") "%fresh" [← strLit "downcase"]
  ))) "join" [← strLit "-"]) "%str_new" [])
  let _ ← dispatch call (← var "s") "<<" [← strLit "."]
  let _ ← dispatch call (← var "s") "delete_suffix!" [← strLit "."]
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «slug_eq» (call : Callee) : denote call StringForms.«slug».body = «slug» call := by
  simp only [StringForms.«slug», «slug», denote_unfold] <;> rfl

/-- `def command(line)` を翻訳した Lean のコード（引数はローカル変数 `line`）。 -/
def «command» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "name"), (.var "rest")] [← call "__sr_split_limit" [← var "line", ← lit 2]]
  let _ ← dispatch call (← var "name") "<<" [← strLit ":"]
  arrLit [← var "name", ← var "rest"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «command_eq» (call : Callee) : denote call StringForms.«command».body = «command» call := by
  simp only [StringForms.«command», «command», denote_unfold] <;> rfl

/-- `def checksum(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «checksum» (call : Callee) : RubyM Value := do
  binop .mod (← sendBlock call (← dispatch call (← dispatch call (← call "__sr_each_byte" [← var "text"]) "each" []) "with_index" [← lit 1]) "sum" [] (blockM ["b", "i"] ["b", "i"] (do
    binop .mul (← var "b") (← var "i")
  ))) (← lit 256)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «checksum_eq» (call : Callee) : denote call StringForms.«checksum».body = «checksum» call := by
  simp only [StringForms.«checksum», «checksum», denote_unfold] <;> rfl

/-- `def paragraphs(text)` を翻訳した Lean のコード（引数はローカル変数 `text`）。 -/
def «paragraphs» (call : Callee) : RubyM Value := do
  sendBlock call (← call "__sr_paragraphs" [← var "text", (.bool true)]) "map" [] (blockM ["x"] ["x"] (do
    dispatch call (← dispatch call (← dispatch call (← var "x") "%fresh" [← strLit "split", ← strLit "\n"]) "join" [← strLit " "]) "%str_new" []
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «paragraphs_eq» (call : Callee) : denote call StringForms.«paragraphs».body = «paragraphs» call := by
  simp only [StringForms.«paragraphs», «paragraphs», denote_unfold] <;> rfl

/-- `def quoted(word)` を翻訳した Lean のコード（引数はローカル変数 `word`）。 -/
def «quoted» (call : Callee) : RubyM Value := do
  dispatch call (← binop .add (← binop .add (← strLit "'") (← dispatch call (← var "word") "gsub" [← dispatch call (← strLit "'") "%regexp" [← lit 0], ← strLit "'\\\\''"])) (← strLit "'")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «quoted_eq» (call : Callee) : denote call StringForms.«quoted».body = «quoted» call := by
  simp only [StringForms.«quoted», «quoted», denote_unfold] <;> rfl

/-- `def camel(name)` を翻訳した Lean のコード（引数はローカル変数 `name`）。 -/
def «camel» (call : Callee) : RubyM Value := do
  let _ ← assign "$~" .nil
  let _ ← assign "words" (← (do let _ ← assign "__sr_1" (← call "__sr_lm_sub2" [← var "name", ← dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit "__"], ← dispatch call .nil "%conv" [← strLit "%str_lit", ← strLit "_"]]); call "__sr_lm_split" [← var "__sr_1", ← dispatch call (← strLit "_|-") "%regexp" [← lit 0]]))
  dispatch call (← binop .add (← dispatch call (← var "words") "[]" [← lit 0]) (← dispatch call (← sendBlock call (← dispatch call (← var "words") "drop" [← lit 1]) "map" [] (blockM ["w"] ["w"] (do
    let _ ← assign "%rm0" (← dispatch call (← var "w") "%gsub_md" [← dispatch call (← strLit "\\A(.)") "%regexp" [← lit 0], ← strLit ""])
    let _ ← assign "%rv0" (← sendBlock call (← var "w") "%gsub_blk" [← dispatch call (← strLit "\\A(.)") "%regexp" [← lit 0]] (blockM ["%bm"] ["%bm"] (do
      let _ ← assign "$~" (← var "%bm")
      dispatch call (← (if (← var "$~").truthy then (do dispatch call (← var "$~") "[]" [← lit 1]) else (do pure .nil))) "%fresh" [← strLit "upcase"]
    )))
    let _ ← assign "$~" (← var "%rm0")
    var "%rv0"
  ))) "join" [])) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «camel_eq» (call : Callee) : denote call StringForms.«camel».body = «camel» call := by
  simp only [StringForms.«camel», «camel», denote_unfold] <;> rfl

/-- `def tagged(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «tagged» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← binop .add (← var "a") (← var "b"))
  let _ ← if (← isAM "String" (← var "s")).truthy then (do
      assign "s" (← dispatch call (← var "s") "%str_new" [])
    ) else (do
      var "s"
    )
  let _ ← dispatch call (← var "s") "<<" [← strLit "!"]
  let _ ← if (← isAM "String" (← var "s")).truthy then (do
      let _ ← assign "t" (← dispatch call (← var "s") "[]" [← lit 0, ← lit 2])
      if (← isAM "String" (← var "t")).truthy then
        assign "t" (← dispatch call (← var "t") "%str_new" [])
      else
        var "t"
    ) else (do
      assign "t" (← dispatch call (← var "s") "[]" [← lit 0, ← lit 2])
    )
  let _ ← dispatch call (← var "t") "upcase!" []
  arrLit [← var "s", ← var "t", ← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «tagged_eq» (call : Callee) : denote call StringForms.«tagged».body = «tagged» call := by
  simp only [StringForms.«tagged», «tagged», denote_unfold] <;> rfl

end SpinelSem.FromRuby.StringForms.Code
