-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/meter_report.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.MeterReport

open SpinelSem

/-- `def __sr_format(format, args)` -/
def «__sr_format» : MethodDef where
  name := "__sr_format"
  params := ["format", "args"]
  body := (.seq (.ite (.isA (.var "format") "String") .nil (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_format_kind" [(.var "format")]), (.str " into String")]))) (.seq (.assign "cs" (.send (.var "format") "%fresh" [(.str "chars")])) (.seq (.assign "st" (.arr [(.var "args"), (.int 0), (.int 1)])) (.seq (.assign "format" (.send (.interp [(.var "format")]) "%str_new" [])) (.seq (.assign "out" (.str "")) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.seq (.assign "t" (.var "i")) (.seq (.whileLoop (.andOp (.opCall .lt (.var "t") (.send (.var "cs") "size" [])) (.opCall .ne (.send (.var "cs") "[]" [(.var "t")]) (.str "%"))) (.assign "t" (.opCall .add (.var "t") (.int 1)))) (.seq (.ite (.opCall .eq (.opCall .add (.var "t") (.int 1)) (.send (.var "cs") "size" [])) (.raiseC "ArgumentError" (.str "incomplete format specifier; use %% (double %) instead")) .nil) (.seq (.assign "out" (.opCall .add (.var "out") (.send (.var "format") "[]" [(.var "i"), (.opCall .sub (.var "t") (.var "i"))]))) (.seq (.assign "i" (.var "t")) (.ite (.opCall .lt (.var "t") (.send (.var "cs") "size" [])) (.seq (.masgn [(.var "made"), (.var "i")] [(.call "__sr_format_one" [(.var "cs"), (.opCall .add (.var "t") (.int 1)), (.var "st"), (.var "format")])]) (.assign "out" (.opCall .add (.var "out") (.var "made")))) .nil))))))) (.var "out"))))))))

/-- `def __sr_format_one(cs, i, st, format)` -/
def «__sr_format_one» : MethodDef where
  name := "__sr_format_one"
  params := ["cs", "i", "st", "format"]
  body := (.seq (.assign "sharp" (.bool false)) (.seq (.assign "minus" (.bool false)) (.seq (.assign "plus" (.bool false)) (.seq (.assign "zero" (.bool false)) (.seq (.assign "space" (.bool false)) (.seq (.assign "width" .nil) (.seq (.assign "prec" .nil) (.seq (.assign "dotted" (.bool false)) (.seq (.assign "given" (.bool false)) (.seq (.assign "value" .nil) (.seq (.assign "name" .nil) (.whileLoop (.bool true) (.seq (.assign "c" (.ite (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.send (.var "cs") "[]" [(.var "i")]) (.str ""))) (.ite (.orOp (.orOp (.orOp (.orOp (.opCall .eq (.var "c") (.str "#")) (.opCall .eq (.var "c") (.str "-"))) (.opCall .eq (.var "c") (.str "+"))) (.opCall .eq (.var "c") (.str "0"))) (.opCall .eq (.var "c") (.str " "))) (.seq (.ite (.isA (.var "width") "NilClass") .nil (.raiseC "ArgumentError" (.str "flag after width"))) (.seq (.ite (.var "dotted") (.raiseC "ArgumentError" (.str "flag after precision")) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "#")) (.assign "sharp" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "-")) (.assign "minus" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "+")) (.assign "plus" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "0")) (.assign "zero" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str " ")) (.assign "space" (.bool true)) .nil) (.assign "i" (.opCall .add (.var "i") (.int 1)))))))))) (.ite (.andOp (.opCall .ge (.var "c") (.str "1")) (.opCall .le (.var "c") (.str "9"))) (.seq (.masgn [(.var "n"), (.var "i")] [(.call "__sr_format_digits" [(.var "cs"), (.var "i"), (.str "width")])]) (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "$")) (.seq (.ite (.var "given") (.raiseC "ArgumentError" (.interp [(.str "value given twice - "), (.var "n"), (.str "$")])) .nil) (.seq (.assign "value" (.call "__sr_format_numbered" [(.var "st"), (.var "n")])) (.seq (.assign "given" (.bool true)) (.assign "i" (.opCall .add (.var "i") (.int 1)))))) (.seq (.ite (.isA (.var "width") "NilClass") .nil (.raiseC "ArgumentError" (.str "width given twice"))) (.seq (.ite (.var "dotted") (.raiseC "ArgumentError" (.str "width after precision")) .nil) (.assign "width" (.var "n")))))) (.ite (.orOp (.opCall .eq (.var "c") (.str "<")) (.opCall .eq (.var "c") (.str "{"))) (.seq (.assign "t" (.var "i")) (.seq (.whileLoop (.andOp (.opCall .lt (.var "t") (.send (.var "cs") "size" [])) (.opCall .ne (.send (.var "cs") "[]" [(.var "t")]) (.ite (.opCall .eq (.var "c") (.str "<")) (.str ">") (.str "}")))) (.assign "t" (.opCall .add (.var "t") (.int 1)))) (.seq (.ite (.opCall .ge (.var "t") (.send (.var "cs") "size" [])) (.raiseC "ArgumentError" (.str "malformed name - unmatched parenthesis")) .nil) (.seq (.assign "text" (.send (.var "format") "[]" [(.var "i"), (.opCall .add (.opCall .sub (.var "t") (.var "i")) (.int 1))])) (.seq (.ite (.isA (.var "name") "NilClass") .nil (.raiseC "ArgumentError" (.interp [(.str "named"), (.var "text"), (.str " after <"), (.var "name"), (.str ">")]))) (.seq (.ite (.opCall .gt (.send (.var "st") "[]" [(.int 1)]) (.int 0)) (.raiseC "ArgumentError" (.interp [(.str "named"), (.var "text"), (.str " after unnumbered("), (.send (.var "st") "[]" [(.int 1)]), (.str ")")])) .nil) (.seq (.ite (.opCall .eq (.send (.var "st") "[]" [(.int 1)]) (.int (-1))) (.raiseC "ArgumentError" (.interp [(.str "named"), (.var "text"), (.str " after numbered")])) .nil) (.seq (.send (.var "st") "[]=" [(.int 1), (.int (-2))]) (.seq (.ite (.orOp (.opCall .ne (.send (.send (.var "st") "[]" [(.int 0)]) "size" []) (.int 1)) (.notOp (.isA (.send (.send (.var "st") "[]" [(.int 0)]) "[]" [(.int 0)]) "Hash"))) (.raiseC "ArgumentError" (.str "one hash required")) .nil) (.seq (.assign "name" (.send (.var "format") "[]" [(.opCall .add (.var "i") (.int 1)), (.opCall .sub (.opCall .sub (.var "t") (.var "i")) (.int 1))])) (.seq (.assign "value" (.call "__sr_format_named" [(.send (.send (.var "st") "[]" [(.int 0)]) "[]" [(.int 0)]), (.send (.var "name") "to_sym" []), (.var "text")])) (.seq (.assign "given" (.bool true)) (.seq (.assign "i" (.opCall .add (.var "t") (.int 1))) (.ite (.opCall .eq (.var "c") (.str "{")) (.ret (.arr [(.call "__sr_format_pad" [(.send (.interp [(.var "value")]) "%str_new" []), (.var "minus"), (.var "width"), (.var "prec")]), (.var "i")])) .nil)))))))))))))) (.ite (.opCall .eq (.var "c") (.str "*")) (.seq (.ite (.isA (.var "width") "NilClass") .nil (.raiseC "ArgumentError" (.str "width given twice"))) (.seq (.ite (.var "dotted") (.raiseC "ArgumentError" (.str "width after precision")) .nil) (.seq (.masgn [(.var "width"), (.var "i")] [(.call "__sr_format_star" [(.var "st"), (.var "cs"), (.var "i"), (.str "width")])]) (.seq (.ite (.opCall .lt (.var "width") (.int 0)) (.assign "minus" (.bool true)) .nil) (.ite (.opCall .lt (.var "width") (.int 0)) (.assign "width" (.send (.var "width") "-@" [])) .nil))))) (.ite (.opCall .eq (.var "c") (.str ".")) (.seq (.ite (.var "dotted") (.raiseC "ArgumentError" (.str "precision given twice")) .nil) (.seq (.assign "dotted" (.bool true)) (.seq (.assign "i" (.opCall .add (.var "i") (.int 1))) (.ite (.andOp (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "*"))) (.seq (.masgn [(.var "prec"), (.var "i")] [(.call "__sr_format_star" [(.var "st"), (.var "cs"), (.var "i"), (.str "prec")])]) (.ite (.opCall .lt (.var "prec") (.int 0)) (.assign "prec" .nil) .nil)) (.masgn [(.var "prec"), (.var "i")] [(.call "__sr_format_digits" [(.var "cs"), (.var "i"), (.str "precision")])]))))) (.ite (.opCall .eq (.var "c") (.str "%")) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.var "sharp") (.var "minus")) (.var "plus")) (.var "zero")) (.var "space")) (.var "dotted")) (.notOp (.isA (.var "width") "NilClass"))) (.raiseC "ArgumentError" (.str "invalid format character - %")) .nil) (.ret (.arr [(.str "%"), (.opCall .add (.var "i") (.int 1))]))) (.ite (.send (.arr [(.str "c"), (.str "s"), (.str "p"), (.str "d"), (.str "i"), (.str "u"), (.str "o"), (.str "x"), (.str "X"), (.str "b"), (.str "B"), (.str "f"), (.str "e"), (.str "E"), (.str "g"), (.str "G"), (.str "a"), (.str "A")]) "include?" [(.var "c")]) (.seq (.ite (.orOp (.andOp (.notOp (.isA (.var "width") "NilClass")) (.opCall .gt (.var "width") (.int 100000))) (.andOp (.notOp (.isA (.var "prec") "NilClass")) (.opCall .gt (.var "prec") (.int 100000)))) (.send .nil "%oom:format with a huge width or precision" []) .nil) (.seq (.ite (.var "given") .nil (.assign "value" (.call "__sr_format_next" [(.var "st")]))) (.seq (.ite (.opCall .eq (.var "c") (.str "s")) (.assign "made" (.call "__sr_format_pad" [(.send (.interp [(.var "value")]) "%str_new" []), (.var "minus"), (.var "width"), (.var "prec")])) (.ite (.opCall .eq (.var "c") (.str "p")) (.assign "made" (.call "__sr_format_pad" [(.send (.var "value") "inspect" []), (.var "minus"), (.var "width"), (.var "prec")])) (.ite (.opCall .eq (.var "c") (.str "c")) (.seq (.assign "made" (.call "__sr_format_char" [(.var "value"), (.var "format")])) (.seq (.assign "blank" (.ite (.isA (.var "width") "NilClass") (.int 0) (.opCall .sub (.var "width") (.ite (.opCall .eq (.var "made") (.str "")) (.int 0) (.int 1))))) (.seq (.assign "blank" (.ite (.opCall .gt (.var "blank") (.int 0)) (.opCall .mul (.str " ") (.var "blank")) (.str ""))) (.assign "made" (.ite (.var "minus") (.opCall .add (.var "made") (.var "blank")) (.opCall .add (.var "blank") (.var "made"))))))) (.ite (.send (.arr [(.str "d"), (.str "i"), (.str "u"), (.str "o"), (.str "x"), (.str "X"), (.str "b"), (.str "B")]) "include?" [(.var "c")]) (.assign "made" (.call "__sr_format_int" [(.var "c"), (.call "__sr_format_integer" [(.var "value")]), (.arr [(.var "sharp"), (.var "minus"), (.var "plus"), (.var "zero"), (.var "space")]), (.var "width"), (.var "prec")])) (.ite (.andOp (.opCall .eq (.var "c") (.str "f")) (.orOp (.isA (.var "value") "Integer") (.isA (.var "value") "Rational"))) (.assign "made" (.call "__sr_format_exact" [(.var "value"), (.arr [(.var "sharp"), (.var "minus"), (.var "plus"), (.var "zero"), (.var "space")]), (.var "width"), (.ite (.isA (.var "prec") "NilClass") (.int 6) (.var "prec"))])) (.assign "made" (.call "__sr_format_float" [(.var "c"), (.ite (.isA (.var "value") "Float") (.var "value") (.send .nil "%conv" [(.str "Float"), (.var "value")])), (.arr [(.var "sharp"), (.var "minus"), (.var "plus"), (.var "zero"), (.var "space")]), (.var "width"), (.var "prec")]))))))) (.ret (.arr [(.var "made"), (.opCall .add (.var "i") (.int 1))]))))) (.raiseC "ArgumentError" (.ite (.andOp (.opCall .ge (.var "c") (.str " ")) (.opCall .le (.var "c") (.str "~"))) (.interp [(.str "malformed format string - %"), (.var "c")]) (.str "malformed format string")))))))))))))))))))))))

/-- `def __sr_format_kind(value)` -/
def «__sr_format_kind» : MethodDef where
  name := "__sr_format_kind"
  params := ["value"]
  body := (.ite (.isA (.var "value") "NilClass") (.str "nil") (.ite (.isA (.var "value") "TrueClass") (.str "true") (.ite (.isA (.var "value") "FalseClass") (.str "false") (.send (.send .nil "%conv" [(.str "%class"), (.var "value")]) "to_s" []))))

/-- `def __sr_format_float(c, x, flags, width, prec)` -/
def «__sr_format_float» : MethodDef where
  name := "__sr_format_float"
  params := ["c", "x", "flags", "width", "prec"]
  body := (.seq (.assign "minus" (.orOp (.opCall .lt (.var "x") (.float 0 (-1))) (.andOp (.opCall .eq (.var "x") (.float 0 (-1))) (.opCall .lt (.opCall .div (.float 10 (-1)) (.var "x")) (.float 0 (-1)))))) (.seq (.assign "mark" (.ite (.var "minus") (.str "-") (.ite (.send (.var "flags") "[]" [(.int 2)]) (.str "+") (.ite (.send (.var "flags") "[]" [(.int 4)]) (.str " ") (.str ""))))) (.seq (.ite (.orOp (.send (.var "x") "nan?" []) (.send (.var "x") "infinite?" [])) (.ret (.call "__sr_format_pad" [(.opCall .add (.var "mark") (.ite (.send (.var "x") "nan?" []) (.str "NaN") (.str "Inf"))), (.send (.var "flags") "[]" [(.int 1)]), (.var "width"), .nil])) .nil) (.seq (.assign "x" (.send (.var "x") "abs" [])) (.seq (.ite (.orOp (.opCall .eq (.var "c") (.str "a")) (.opCall .eq (.var "c") (.str "A"))) (.seq (.assign "body" (.call "__sr_format_hex" [(.var "x"), (.send (.var "flags") "[]" [(.int 0)]), (.var "prec")])) (.ret (.call "__sr_format_field" [(.opCall .add (.var "mark") (.ite (.opCall .eq (.var "c") (.str "a")) (.str "0x") (.str "0X"))), (.ite (.opCall .eq (.var "c") (.str "a")) (.var "body") (.send (.var "body") "upcase" [])), (.var "flags"), (.var "width")]))) .nil) (.seq (.assign "p" (.ite (.isA (.var "prec") "NilClass") (.int 6) (.var "prec"))) (.seq (.masgn [(.var "ds"), (.var "k")] [(.ite (.opCall .eq (.var "x") (.float 0 (-1))) (.arr [(.str "0"), (.int 1)]) (.call "__sr_format_dtoa" [(.var "x"), (.ite (.opCall .eq (.var "c") (.str "f")) (.var "p") (.ite (.orOp (.opCall .eq (.var "c") (.str "e")) (.opCall .eq (.var "c") (.str "E"))) (.opCall .add (.var "p") (.int 1)) (.ite (.opCall .eq (.var "p") (.int 0)) (.int 1) (.var "p")))), (.opCall .eq (.var "c") (.str "f"))]))]) (.seq (.ite (.opCall .eq (.var "c") (.str "f")) (.seq (.assign "whole" (.ite (.opCall .gt (.var "k") (.int 0)) (.opCall .add (.send (.var "ds") "[]" [(.int 0), (.var "k")]) (.opCall .mul (.str "0") (.ite (.opCall .gt (.var "k") (.send (.var "ds") "size" [])) (.opCall .sub (.var "k") (.send (.var "ds") "size" [])) (.int 0)))) (.str "0"))) (.seq (.assign "frac" (.ite (.opCall .gt (.var "k") (.int 0)) (.ite (.opCall .gt (.send (.var "ds") "size" []) (.var "k")) (.send (.var "ds") "[]" [(.var "k"), (.opCall .sub (.send (.var "ds") "size" []) (.var "k"))]) (.str "")) (.opCall .add (.opCall .mul (.str "0") (.send (.var "k") "-@" [])) (.var "ds")))) (.seq (.ite (.opCall .eq (.var "x") (.float 0 (-1))) (.assign "frac" (.str "")) .nil) (.ret (.call "__sr_format_field" [(.var "mark"), (.send (.opCall .add (.opCall .add (.opCall .add (.var "whole") (.ite (.orOp (.opCall .gt (.var "p") (.int 0)) (.send (.var "flags") "[]" [(.int 0)])) (.str ".") (.str ""))) (.var "frac")) (.opCall .mul (.str "0") (.opCall .sub (.var "p") (.send (.var "frac") "size" [])))) "%str_new" []), (.var "flags"), (.var "width")]))))) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "c") (.str "e")) (.opCall .eq (.var "c") (.str "E"))) (.assign "ds" (.send (.opCall .add (.var "ds") (.opCall .mul (.str "0") (.opCall .sub (.opCall .add (.var "p") (.int 1)) (.send (.var "ds") "size" [])))) "%str_new" [])) (.ite (.andOp (.send (.var "flags") "[]" [(.int 0)]) (.opCall .lt (.send (.var "ds") "size" []) (.var "p"))) (.assign "ds" (.send (.opCall .add (.var "ds") (.opCall .mul (.str "0") (.opCall .sub (.var "p") (.send (.var "ds") "size" [])))) "%str_new" [])) .nil)) (.seq (.ite (.orOp (.orOp (.orOp (.opCall .eq (.var "c") (.str "e")) (.opCall .eq (.var "c") (.str "E"))) (.opCall .le (.var "k") (.int (-4)))) (.andOp (.opCall .gt (.var "k") (.var "p")) (.opCall .gt (.var "k") (.int 1)))) (.seq (.assign "e" (.opCall .sub (.var "k") (.int 1))) (.seq (.assign "body" (.opCall .add (.opCall .add (.send (.var "ds") "[]" [(.int 0), (.int 1)]) (.ite (.orOp (.opCall .gt (.send (.var "ds") "size" []) (.int 1)) (.send (.var "flags") "[]" [(.int 0)])) (.str ".") (.str ""))) (.send (.var "ds") "[]" [(.int 1), (.opCall .sub (.send (.var "ds") "size" []) (.int 1))]))) (.assign "body" (.opCall .add (.var "body") (.opCall .add (.opCall .add (.opCall .add (.ite (.orOp (.opCall .eq (.var "c") (.str "E")) (.opCall .eq (.var "c") (.str "G"))) (.str "E") (.str "e")) (.ite (.opCall .lt (.var "e") (.int 0)) (.str "-") (.str "+"))) (.ite (.opCall .lt (.send (.var "e") "abs" []) (.int 10)) (.str "0") (.str ""))) (.send (.send (.var "e") "abs" []) "to_s" [])))))) (.ite (.opCall .le (.var "k") (.int 0)) (.assign "body" (.send (.opCall .add (.opCall .add (.str "0.") (.opCall .mul (.str "0") (.send (.var "k") "-@" []))) (.var "ds")) "%str_new" [])) (.ite (.opCall .ge (.var "k") (.send (.var "ds") "size" [])) (.assign "body" (.send (.opCall .add (.opCall .add (.var "ds") (.opCall .mul (.str "0") (.opCall .sub (.var "k") (.send (.var "ds") "size" [])))) (.ite (.send (.var "flags") "[]" [(.int 0)]) (.str ".") (.str ""))) "%str_new" [])) (.assign "body" (.send (.opCall .add (.opCall .add (.send (.var "ds") "[]" [(.int 0), (.var "k")]) (.str ".")) (.send (.var "ds") "[]" [(.var "k"), (.opCall .sub (.send (.var "ds") "size" []) (.var "k"))])) "%str_new" []))))) (.call "__sr_format_field" [(.var "mark"), (.var "body"), (.var "flags"), (.var "width")])))))))))))

/-- `def __sr_format_exact(v, flags, width, prec)` -/
def «__sr_format_exact» : MethodDef where
  name := "__sr_format_exact"
  params := ["v", "flags", "width", "prec"]
  body := (.seq (.assign "mark" (.ite (.opCall .lt (.var "v") (.int 0)) (.str "-") (.ite (.send (.var "flags") "[]" [(.int 2)]) (.str "+") (.ite (.send (.var "flags") "[]" [(.int 4)]) (.str " ") (.str ""))))) (.seq (.ite (.isA (.var "v") "Integer") (.assign "s" (.send (.opCall .add (.send (.send (.var "v") "to_s" []) "delete" [(.str "-")]) (.opCall .mul (.str "0") (.var "prec"))) "%str_new" [])) (.seq (.assign "den" (.send (.var "v") "denominator" [])) (.seq (.ite (.opCall .gt (.send (.var "den") "bit_length" []) (.int 59)) (.send .nil "%oom:format %f of a Rational with a huge denominator" []) .nil) (.seq (.assign "rest" (.send (.send (.var "v") "numerator" []) "abs" [])) (.seq (.assign "s" (.send (.opCall .div (.var "rest") (.var "den")) "to_s" [])) (.seq (.sendBlock (.var "prec") "times" [] [] [] (.seq (.assign "rest" (.opCall .mul (.opCall .mod (.var "rest") (.var "den")) (.int 10))) (.assign "s" (.opCall .add (.var "s") (.send (.opCall .div (.var "rest") (.var "den")) "to_s" []))))) (.ite (.opCall .ge (.opCall .add (.opCall .mod (.var "rest") (.var "den")) (.opCall .div (.var "den") (.int 2))) (.var "den")) (.assign "s" (.send (.var "s") "%fresh" [(.str "succ")])) .nil))))))) (.seq (.ite (.opCall .le (.send (.var "s") "size" []) (.var "prec")) (.assign "s" (.send (.opCall .add (.opCall .mul (.str "0") (.opCall .sub (.opCall .add (.var "prec") (.int 1)) (.send (.var "s") "size" []))) (.var "s")) "%str_new" [])) .nil) (.seq (.ite (.opCall .gt (.var "prec") (.int 0)) (.assign "s" (.send (.opCall .add (.opCall .add (.send (.var "s") "[]" [(.int 0), (.opCall .sub (.send (.var "s") "size" []) (.var "prec"))]) (.str ".")) (.send (.var "s") "[]" [(.opCall .sub (.send (.var "s") "size" []) (.var "prec")), (.var "prec")])) "%str_new" [])) .nil) (.call "__sr_format_field" [(.var "mark"), (.var "s"), (.var "flags"), (.var "width")])))))

/-- `def __sr_format_int(c, v, flags, width, prec)` -/
def «__sr_format_int» : MethodDef where
  name := "__sr_format_int"
  params := ["c", "v", "flags", "width", "prec"]
  body := (.seq (.assign "base" (.ite (.orOp (.opCall .eq (.var "c") (.str "x")) (.opCall .eq (.var "c") (.str "X"))) (.int 16) (.ite (.opCall .eq (.var "c") (.str "o")) (.int 8) (.ite (.orOp (.opCall .eq (.var "c") (.str "b")) (.opCall .eq (.var "c") (.str "B"))) (.int 2) (.int 10))))) (.seq (.assign "dots" (.andOp (.andOp (.andOp (.opCall .lt (.var "v") (.int 0)) (.opCall .ne (.var "base") (.int 10))) (.notOp (.send (.var "flags") "[]" [(.int 2)]))) (.notOp (.send (.var "flags") "[]" [(.int 4)])))) (.seq (.assign "mark" (.ite (.var "dots") (.str "") (.ite (.opCall .lt (.var "v") (.int 0)) (.str "-") (.ite (.send (.var "flags") "[]" [(.int 2)]) (.str "+") (.ite (.send (.var "flags") "[]" [(.int 4)]) (.str " ") (.str "")))))) (.seq (.ite (.var "dots") (.seq (.assign "s" (.send (.send (.opCall .sub (.int (-1)) (.var "v")) "to_s" [(.var "base")]) "%fresh" [(.str "tr"), (.send (.str "0123456789abcdef") "[]" [(.int 0), (.var "base")]), (.send (.str "fedcba9876543210") "[]" [(.opCall .sub (.int 16) (.var "base")), (.var "base")])])) (.seq (.assign "top" (.ite (.opCall .eq (.var "base") (.int 16)) (.str "f") (.ite (.opCall .eq (.var "base") (.int 8)) (.str "7") (.str "1")))) (.seq (.whileLoop (.andOp (.andOp (.opCall .gt (.send (.var "s") "size" []) (.int 1)) (.opCall .eq (.send (.var "s") "[]" [(.int 0)]) (.var "top"))) (.opCall .eq (.send (.var "s") "[]" [(.int 1)]) (.var "top"))) (.assign "s" (.send (.var "s") "[]" [(.int 1), (.opCall .sub (.send (.var "s") "size" []) (.int 1))]))) (.ite (.opCall .eq (.send (.var "s") "[]" [(.int 0)]) (.var "top")) .nil (.assign "s" (.opCall .add (.var "top") (.var "s"))))))) (.assign "s" (.send (.send (.var "v") "to_s" [(.var "base")]) "delete" [(.str "-")]))) (.seq (.ite (.opCall .eq (.var "c") (.str "X")) (.assign "s" (.send (.var "s") "%fresh" [(.str "upcase")])) .nil) (.seq (.assign "prefix" (.ite (.orOp (.notOp (.send (.var "flags") "[]" [(.int 0)])) (.opCall .eq (.var "base") (.int 10))) (.str "") (.ite (.opCall .eq (.var "c") (.str "o")) (.str "0") (.opCall .add (.str "0") (.var "c"))))) (.seq (.assign "w" (.opCall .sub (.ite (.isA (.var "width") "NilClass") (.int (-1)) (.var "width")) (.send (.var "mark") "size" []))) (.seq (.assign "q" (.ite (.isA (.var "prec") "NilClass") (.int (-1)) (.var "prec"))) (.seq (.ite (.var "dots") (.seq (.assign "w" (.opCall .sub (.var "w") (.int 2))) (.assign "q" (.opCall .sub (.var "q") (.int 2)))) .nil) (.seq (.ite (.opCall .eq (.var "prefix") (.str "0")) (.ite (.var "dots") (.assign "prefix" (.str "")) (.ite (.opCall .eq (.var "s") (.str "0")) (.seq (.assign "s" (.str "")) (.ite (.isA (.var "prec") "NilClass") .nil (.assign "q" (.opCall .sub (.var "q") (.int 1))))) (.ite (.andOp (.notOp (.isA (.var "prec") "NilClass")) (.opCall .gt (.var "q") (.send (.var "s") "size" []))) (.assign "prefix" (.str "")) .nil))) (.ite (.opCall .eq (.var "s") (.str "0")) (.assign "prefix" (.str "")) .nil)) (.seq (.assign "w" (.opCall .sub (.var "w") (.send (.var "prefix") "size" []))) (.seq (.ite (.andOp (.andOp (.send (.var "flags") "[]" [(.int 3)]) (.notOp (.send (.var "flags") "[]" [(.int 1)]))) (.isA (.var "prec") "NilClass")) (.seq (.assign "q" (.var "w")) (.assign "w" (.int 0))) (.seq (.ite (.andOp (.andOp (.opCall .eq (.var "prefix") (.str "")) (.opCall .eq (.var "q") (.int 0))) (.opCall .eq (.var "s") (.str "0"))) (.assign "s" (.str "")) .nil) (.seq (.ite (.opCall .lt (.var "q") (.send (.var "s") "size" [])) (.assign "q" (.send (.var "s") "size" [])) .nil) (.assign "w" (.opCall .sub (.var "w") (.var "q")))))) (.seq (.assign "fill" (.ite (.opCall .gt (.var "q") (.send (.var "s") "size" [])) (.opCall .mul (.ite (.var "dots") (.ite (.opCall .eq (.var "c") (.str "X")) (.str "F") (.ite (.opCall .eq (.var "base") (.int 16)) (.str "f") (.ite (.opCall .eq (.var "base") (.int 8)) (.str "7") (.str "1")))) (.str "0")) (.opCall .sub (.var "q") (.send (.var "s") "size" []))) (.str ""))) (.seq (.assign "body" (.opCall .add (.opCall .add (.opCall .add (.opCall .add (.var "mark") (.var "prefix")) (.ite (.var "dots") (.str "..") (.str ""))) (.var "fill")) (.var "s"))) (.seq (.ite (.opCall .le (.var "w") (.int 0)) (.ret (.var "body")) .nil) (.ite (.send (.var "flags") "[]" [(.int 1)]) (.send (.opCall .add (.var "body") (.opCall .mul (.str " ") (.var "w"))) "%str_new" []) (.send (.opCall .add (.opCall .mul (.str " ") (.var "w")) (.var "body")) "%str_new" [])))))))))))))))))

/-- `def __sr_format_integer(value)` -/
def «__sr_format_integer» : MethodDef where
  name := "__sr_format_integer"
  params := ["value"]
  body := (.seq (.ite (.isA (.var "value") "Integer") (.ret (.var "value")) .nil) (.ite (.isA (.var "value") "Float") (.send (.var "value") "to_i" []) (.send .nil "%conv" [(.str "Integer"), (.var "value")])))

/-- `def __sr_format_char(value, format)` -/
def «__sr_format_char» : MethodDef where
  name := "__sr_format_char"
  params := ["value", "format"]
  body := (.seq (.ite (.isA (.var "value") "String") (.ret (.send (.send (.var "value") "[]" [(.int 0), (.int 1)]) "to_s" [])) .nil) (.seq (.assign "n" (.call "__sr_format_narrow" [(.var "value")])) (.seq (.ite (.orOp (.opCall .lt (.var "n") (.int 0)) (.opCall .gt (.var "n") (.int 1114111))) (.raiseC "ArgumentError" (.str "invalid character")) .nil) (.seq (.ite (.andOp (.opCall .ge (.var "n") (.int 128)) (.send (.send (.opCall .add (.var "format") (.str "\x00")) "inspect" []) "end_with?" [(.str "x00\"")])) (.send .nil "%oom:format %c with a byte String" []) .nil) (.seq (.ite (.andOp (.opCall .ge (.var "n") (.int 55296)) (.opCall .le (.var "n") (.int 57343))) (.ret (.send (.opCall .add (.opCall .add (.send (.int 237) "chr" []) (.send (.opCall .add (.opCall .mod (.opCall .div (.var "n") (.int 64)) (.int 64)) (.int 128)) "chr" [])) (.send (.opCall .add (.opCall .mod (.var "n") (.int 64)) (.int 128)) "chr" [])) "force_encoding" [(.str "UTF-8")])) .nil) (.ite (.opCall .lt (.var "n") (.int 128)) (.send (.str "\x00\x01\x02\x03\x04\x05\x06\x07\x08\t\n\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\x7f") "[]" [(.var "n")]) (.send (.var "n") "%fresh" [(.str "chr"), (.str "UTF-8")])))))))

/-- `def __sr_format_pad(text, minus, width, prec)` -/
def «__sr_format_pad» : MethodDef where
  name := "__sr_format_pad"
  params := ["text", "minus", "width", "prec"]
  body := (.seq (.ite (.andOp (.notOp (.isA (.var "prec") "NilClass")) (.opCall .lt (.var "prec") (.send (.var "text") "size" []))) (.assign "text" (.send (.var "text") "[]" [(.int 0), (.var "prec")])) .nil) (.seq (.ite (.orOp (.isA (.var "width") "NilClass") (.opCall .le (.var "width") (.send (.var "text") "size" []))) (.ret (.var "text")) .nil) (.ite (.var "minus") (.send (.opCall .add (.var "text") (.opCall .mul (.str " ") (.opCall .sub (.var "width") (.send (.var "text") "size" [])))) "%str_new" []) (.send (.opCall .add (.opCall .mul (.str " ") (.opCall .sub (.var "width") (.send (.var "text") "size" []))) (.var "text")) "%str_new" []))))

/-- `def __sr_format_next(st)` -/
def «__sr_format_next» : MethodDef where
  name := "__sr_format_next"
  params := ["st"]
  body := (.seq (.ite (.opCall .eq (.send (.var "st") "[]" [(.int 1)]) (.int (-1))) (.raiseC "ArgumentError" (.interp [(.str "unnumbered("), (.send (.var "st") "[]" [(.int 2)]), (.str ") mixed with numbered")])) .nil) (.seq (.ite (.opCall .eq (.send (.var "st") "[]" [(.int 1)]) (.int (-2))) (.raiseC "ArgumentError" (.interp [(.str "unnumbered("), (.send (.var "st") "[]" [(.int 2)]), (.str ") mixed with named")])) .nil) (.seq (.send (.var "st") "[]=" [(.int 1), (.send (.var "st") "[]" [(.int 2)])]) (.seq (.send (.var "st") "[]=" [(.int 2), (.opCall .add (.send (.var "st") "[]" [(.int 2)]) (.int 1))]) (.seq (.ite (.opCall .gt (.send (.var "st") "[]" [(.int 1)]) (.send (.send (.var "st") "[]" [(.int 0)]) "size" [])) (.raiseC "ArgumentError" (.str "too few arguments")) .nil) (.send (.send (.var "st") "[]" [(.int 0)]) "[]" [(.opCall .sub (.send (.var "st") "[]" [(.int 1)]) (.int 1))]))))))

/-- `def __sr_format_digits(cs, i, what)` -/
def «__sr_format_digits» : MethodDef where
  name := "__sr_format_digits"
  params := ["cs", "i", "what"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.whileLoop (.andOp (.andOp (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.opCall .ge (.send (.var "cs") "[]" [(.var "i")]) (.str "0"))) (.opCall .le (.send (.var "cs") "[]" [(.var "i")]) (.str "9"))) (.seq (.assign "n" (.opCall .add (.opCall .mul (.var "n") (.int 10)) (.send (.send (.var "cs") "[]" [(.var "i")]) "to_i" []))) (.seq (.ite (.opCall .gt (.var "n") (.int 2147483647)) (.raiseC "ArgumentError" (.interp [(.var "what"), (.str " too big")])) .nil) (.assign "i" (.opCall .add (.var "i") (.int 1)))))) (.seq (.ite (.opCall .ge (.var "i") (.send (.var "cs") "size" [])) (.raiseC "ArgumentError" (.str "malformed format string - %*[0-9]")) .nil) (.arr [(.var "n"), (.var "i")]))))

/-- `def __sr_format_star(st, cs, i, what)` -/
def «__sr_format_star» : MethodDef where
  name := "__sr_format_star"
  params := ["st", "cs", "i", "what"]
  body := (.seq (.masgn [(.var "n"), (.var "t")] [(.call "__sr_format_digits" [(.var "cs"), (.opCall .add (.var "i") (.int 1)), (.var "what")])]) (.seq (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "t")]) (.str "$")) (.ret (.arr [(.call "__sr_format_narrow" [(.call "__sr_format_numbered" [(.var "st"), (.var "n")])]), (.opCall .add (.var "t") (.int 1))])) .nil) (.arr [(.call "__sr_format_narrow" [(.call "__sr_format_next" [(.var "st")])]), (.opCall .add (.var "i") (.int 1))])))

/-- `def __sr_format_named(h, key, text)` -/
def «__sr_format_named» : MethodDef where
  name := "__sr_format_named"
  params := ["h", "key", "text"]
  body := (.seq (.assign "value" (.send (.var "h") "[]" [(.var "key")])) (.seq (.ite (.andOp (.isA (.var "value") "NilClass") (.notOp (.send (.var "h") "key?" [(.var "key")]))) (.raiseC "KeyError" (.interp [(.str "key"), (.var "text"), (.str " not found")])) .nil) (.var "value")))

/-- `def __sr_format_numbered(st, n)` -/
def «__sr_format_numbered» : MethodDef where
  name := "__sr_format_numbered"
  params := ["st", "n"]
  body := (.seq (.ite (.opCall .gt (.send (.var "st") "[]" [(.int 1)]) (.int 0)) (.raiseC "ArgumentError" (.interp [(.str "numbered("), (.var "n"), (.str ") after unnumbered("), (.send (.var "st") "[]" [(.int 1)]), (.str ")")])) .nil) (.seq (.ite (.opCall .eq (.send (.var "st") "[]" [(.int 1)]) (.int (-2))) (.raiseC "ArgumentError" (.interp [(.str "numbered("), (.var "n"), (.str ") after named")])) .nil) (.seq (.ite (.opCall .lt (.var "n") (.int 1)) (.raiseC "ArgumentError" (.interp [(.str "invalid index - "), (.var "n"), (.str "$")])) .nil) (.seq (.send (.var "st") "[]=" [(.int 1), (.int (-1))]) (.seq (.ite (.opCall .gt (.var "n") (.send (.send (.var "st") "[]" [(.int 0)]) "size" [])) (.raiseC "ArgumentError" (.str "too few arguments")) .nil) (.send (.send (.var "st") "[]" [(.int 0)]) "[]" [(.opCall .sub (.var "n") (.int 1))]))))))

/-- `def __sr_format_field(mark, body, flags, width)` -/
def «__sr_format_field» : MethodDef where
  name := "__sr_format_field"
  params := ["mark", "body", "flags", "width"]
  body := (.seq (.assign "n" (.ite (.isA (.var "width") "NilClass") (.int 0) (.opCall .sub (.opCall .sub (.var "width") (.send (.var "mark") "size" [])) (.send (.var "body") "size" [])))) (.seq (.ite (.opCall .le (.var "n") (.int 0)) (.ret (.opCall .add (.var "mark") (.var "body"))) .nil) (.seq (.ite (.send (.var "flags") "[]" [(.int 1)]) (.ret (.send (.opCall .add (.opCall .add (.var "mark") (.var "body")) (.opCall .mul (.str " ") (.var "n"))) "%str_new" [])) .nil) (.ite (.send (.var "flags") "[]" [(.int 3)]) (.send (.opCall .add (.opCall .add (.var "mark") (.opCall .mul (.str "0") (.var "n"))) (.var "body")) "%str_new" []) (.send (.opCall .add (.opCall .add (.opCall .mul (.str " ") (.var "n")) (.var "mark")) (.var "body")) "%str_new" [])))))

/-- `def __sr_format_dtoa(x, n, fixed)` -/
def «__sr_format_dtoa» : MethodDef where
  name := "__sr_format_dtoa"
  params := ["x", "n", "fixed"]
  body := (.seq (.assign "quick" (.call "__sr_format_quick" [(.var "x"), (.var "n"), (.var "fixed")])) (.seq (.ite (.isA (.var "quick") "Array") (.ret (.var "quick")) .nil) (.seq (.ite (.opCall .lt (.var "x") (.float 22250738585072014 (-324))) (.seq (.ite (.andOp (.var "fixed") (.opCall .lt (.var "n") (.int 300))) (.ret (.arr [(.str ""), (.int 0)])) .nil) (.send .nil "%oom:format of a subnormal Float" [])) .nil) (.seq (.assign "places" (.ite (.opCall .ge (.var "x") (.float 10 (-1))) (.int 60) (.int 1074))) (.seq (.assign "ds" (.send (.send (.interp [(.str "%."), (.var "places"), (.str "f")]) "%format" [(.var "x")]) "delete" [(.str ".")])) (.seq (.assign "zeros" (.int 0)) (.seq (.whileLoop (.opCall .eq (.send (.var "ds") "[]" [(.var "zeros")]) (.str "0")) (.assign "zeros" (.opCall .add (.var "zeros") (.int 1)))) (.seq (.assign "ds" (.send (.var "ds") "[]" [(.var "zeros"), (.opCall .sub (.send (.var "ds") "size" []) (.var "zeros"))])) (.seq (.assign "k" (.opCall .sub (.send (.var "ds") "size" []) (.var "places"))) (.seq (.ite (.var "fixed") (.assign "n" (.opCall .add (.var "n") (.var "k"))) .nil) (.seq (.ite (.opCall .lt (.var "n") (.int 0)) (.ret (.arr [(.str ""), (.int 0)])) .nil) (.seq (.assign "rest" (.send (.send (.var "ds") "[]" [(.var "n"), (.opCall .sub (.send (.var "ds") "size" []) (.var "n"))]) "to_s" [])) (.seq (.assign "ds" (.send (.var "ds") "[]" [(.int 0), (.var "n")])) (.seq (.assign "tie" (.andOp (.send (.var "rest") "start_with?" [(.str "5")]) (.opCall .eq (.send (.var "rest") "delete" [(.str "0")]) (.str "5")))) (.seq (.assign "up" (.andOp (.opCall .ne (.var "quick") (.sym "half")) (.ite (.var "tie") (.andOp (.opCall .gt (.var "n") (.int 0)) (.send (.send (.send (.var "ds") "[]" [(.opCall .sub (.var "n") (.int 1))]) "to_i" []) "odd?" [])) (.opCall .ge (.var "rest") (.str "5"))))) (.seq (.ite (.andOp (.andOp (.opCall .eq (.var "quick") (.sym "half")) (.opCall .ge (.var "rest") (.str "5"))) (.orOp (.notOp (.var "tie")) (.andOp (.opCall .le (.var "k") (.int 15)) (.opCall .eq (.var "x") (.send (.send (.var "x") "floor" []) "to_f" []))))) (.ret (.arr [(.var "ds"), (.var "k")])) .nil) (.seq (.ite (.var "up") (.seq (.assign "ds" (.ite (.opCall .eq (.var "n") (.int 0)) (.str "1") (.send (.var "ds") "succ" []))) (.ite (.opCall .gt (.send (.var "ds") "size" []) (.var "n")) (.assign "k" (.opCall .add (.var "k") (.int 1))) .nil)) .nil) (.ite (.opCall .eq (.var "ds") (.str "")) (.arr [(.str ""), (.int 0)]) (.arr [(.call "__sr_format_strip" [(.var "ds")]), (.var "k")])))))))))))))))))))

/-- `def __sr_format_hex(x, sharp, prec)` -/
def «__sr_format_hex» : MethodDef where
  name := "__sr_format_hex"
  params := ["x", "sharp", "prec"]
  body := (.seq (.assign "dot" (.orOp (.var "sharp") (.andOp (.notOp (.isA (.var "prec") "NilClass")) (.opCall .gt (.var "prec") (.int 0))))) (.seq (.ite (.opCall .eq (.var "x") (.float 0 (-1))) (.ret (.send (.opCall .add (.opCall .add (.opCall .add (.str "0") (.ite (.var "dot") (.str ".") (.str ""))) (.opCall .mul (.str "0") (.ite (.isA (.var "prec") "NilClass") (.int 0) (.var "prec")))) (.str "p+0")) "%str_new" [])) .nil) (.seq (.masgn [(.var "one"), (.var "e")] [(.call "__sr_format_scale" [(.var "x")])]) (.seq (.assign "m" (.send (.opCall .mul (.var "one") (.float 45035996273704960 (-1))) "to_i" [])) (.seq (.ite (.andOp (.notOp (.isA (.var "prec") "NilClass")) (.opCall .lt (.var "prec") (.int 14))) (.seq (.assign "cut" (.ite (.opCall .eq (.var "prec") (.int 13)) (.int 1) (.opCall .sub (.int 52) (.opCall .mul (.int 4) (.var "prec"))))) (.seq (.assign "low" (.opCall .mod (.var "m") (.send (.int 1) "<<" [(.var "cut")]))) (.seq (.assign "m" (.send (.var "m") ">>" [(.var "cut")])) (.seq (.ite (.orOp (.opCall .gt (.opCall .mul (.var "low") (.int 2)) (.send (.int 1) "<<" [(.var "cut")])) (.andOp (.opCall .eq (.opCall .mul (.var "low") (.int 2)) (.send (.int 1) "<<" [(.var "cut")])) (.send (.var "m") "odd?" []))) (.seq (.assign "m" (.opCall .add (.var "m") (.int 1))) (.ite (.isA (.var "m") "String") (.assign "m" (.send (.var "m") "%str_new" [])) (.var "m"))) .nil) (.seq (.ite (.opCall .gt (.send (.var "m") "bit_length" []) (.opCall .sub (.int 53) (.var "cut"))) (.seq (.assign "m" (.send (.var "m") ">>" [(.int 1)])) (.assign "e" (.opCall .add (.var "e") (.int 1)))) .nil) (.seq (.ite (.opCall .eq (.var "prec") (.int 13)) (.assign "m" (.send (.var "m") "<<" [(.int 1)])) .nil) (.assign "s" (.send (.var "m") "to_s" [(.int 16)])))))))) (.seq (.assign "s" (.send (.var "m") "to_s" [(.int 16)])) (.seq (.whileLoop (.andOp (.isA (.var "prec") "NilClass") (.send (.var "s") "end_with?" [(.str "0")])) (.assign "s" (.send (.var "s") "[]" [(.int 0), (.opCall .sub (.send (.var "s") "size" []) (.int 1))]))) (.ite (.isA (.var "prec") "NilClass") .nil (.assign "s" (.send (.opCall .add (.var "s") (.opCall .mul (.str "0") (.opCall .sub (.var "prec") (.int 13)))) "%str_new" [])))))) (.send (.opCall .add (.opCall .add (.opCall .add (.opCall .add (.opCall .add (.send (.var "s") "[]" [(.int 0), (.int 1)]) (.ite (.orOp (.opCall .gt (.send (.var "s") "size" []) (.int 1)) (.var "dot")) (.str ".") (.str ""))) (.send (.var "s") "[]" [(.int 1), (.opCall .sub (.send (.var "s") "size" []) (.int 1))])) (.str "p")) (.ite (.opCall .lt (.var "e") (.int 0)) (.str "-") (.str "+"))) (.send (.send (.var "e") "abs" []) "to_s" [])) "%str_new" []))))))

/-- `def __sr_format_narrow(value)` -/
def «__sr_format_narrow» : MethodDef where
  name := "__sr_format_narrow"
  params := ["value"]
  body := (.seq (.ite (.isA (.var "value") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "value") "Float") (.seq (.ite (.andOp (.opCall .lt (.var "value") (.float 92233720368547758080 (-1))) (.opCall .gt (.var "value") (.neg (.float 92233720368547758090 (-1))))) .nil (.raiseC "RangeError" (.interp [(.str "float "), (.call "__sr_format_float" [(.str "g"), (.var "value"), (.arr [(.bool false), (.bool false), (.bool false), (.bool false), (.bool false)]), .nil, (.int 10)]), (.str " out of range of integer")]))) (.assign "value" (.send (.var "value") "to_i" []))) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "value") "Integer") (.isA (.var "value") "TrueClass")) (.isA (.var "value") "FalseClass")) (.isA (.var "value") "Symbol")) (.isA (.var "value") "String")) (.isA (.var "value") "Array")) (.isA (.var "value") "Hash")) .nil (.send .nil "%oom:format with an object as an int" [])) (.seq (.ite (.isA (.var "value") "Integer") .nil (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_format_kind" [(.var "value")]), (.str " into Integer")]))) (.seq (.ite (.opCall .gt (.send (.var "value") "bit_length" []) (.int 63)) (.raiseC "RangeError" (.str "bignum too big to convert into 'long'")) .nil) (.seq (.ite (.orOp (.opCall .gt (.var "value") (.int 2147483647)) (.opCall .lt (.var "value") (.int (-2147483648)))) (.raiseC "RangeError" (.interp [(.str "integer "), (.var "value"), (.str " too "), (.ite (.opCall .lt (.var "value") (.int 0)) (.str "small") (.str "big")), (.str " to convert to 'int'")])) .nil) (.var "value")))))))

/-- `def __sr_format_strip(ds)` -/
def «__sr_format_strip» : MethodDef where
  name := "__sr_format_strip"
  params := ["ds"]
  body := (.seq (.assign "n" (.send (.var "ds") "size" [])) (.seq (.whileLoop (.andOp (.opCall .gt (.var "n") (.int 1)) (.opCall .eq (.send (.var "ds") "[]" [(.opCall .sub (.var "n") (.int 1))]) (.str "0"))) (.assign "n" (.opCall .sub (.var "n") (.int 1)))) (.send (.var "ds") "[]" [(.int 0), (.var "n")])))

/-- `def __sr_format_quick(x, n, fixed)` -/
def «__sr_format_quick» : MethodDef where
  name := "__sr_format_quick"
  params := ["x", "n", "fixed"]
  body := (.seq (.masgn [(.var "one"), (.var "i")] [(.call "__sr_format_scale" [(.var "x")])]) (.seq (.ite (.opCall .lt (.var "i") (.int (-1022))) (.assign "one" (.opCall .div (.send (.send (.opCall .mul (.var "one") (.float 21474836480 (-1))) "floor" []) "to_f" []) (.float 21474836480 (-1)))) .nil) (.seq (.assign "t" (.opCall .add (.opCall .add (.opCall .mul (.opCall .sub (.var "one") (.float 15 (-1))) (.float 289529654602168 (-15))) (.float 1760912590558 (-13))) (.opCall .mul (.var "i") (.float 301029995663981 (-15))))) (.seq (.assign "k" (.send (.var "t") "to_i" [])) (.seq (.ite (.andOp (.opCall .lt (.var "t") (.float 0 (-1))) (.opCall .ne (.var "t") (.send (.var "k") "to_f" []))) (.assign "k" (.opCall .sub (.var "k") (.int 1))) .nil) (.seq (.assign "check" (.orOp (.opCall .lt (.var "k") (.int 0)) (.opCall .gt (.var "k") (.int 22)))) (.seq (.ite (.andOp (.notOp (.var "check")) (.opCall .lt (.var "x") (.call "__sr_format_ten" [(.var "k")]))) (.assign "k" (.opCall .sub (.var "k") (.int 1))) .nil) (.seq (.assign "ilim" (.ite (.var "fixed") (.opCall .add (.opCall .add (.var "n") (.var "k")) (.int 1)) (.var "n"))) (.seq (.ite (.orOp (.opCall .le (.var "ilim") (.int 0)) (.opCall .gt (.var "ilim") (.int 14))) (.ret .nil) .nil) (.seq (.assign "big" (.arr [(.float 1 16), (.float 1 32), (.float 1 64), (.float 1 128), (.float 1 256)])) (.seq (.assign "d" (.var "x")) (.seq (.assign "eps" (.int 2)) (.seq (.assign "j" (.opCall .div (.send (.var "k") "abs" []) (.int 16))) (.seq (.ite (.opCall .gt (.var "k") (.int 0)) (.seq (.ite (.opCall .ge (.var "j") (.int 16)) (.seq (.assign "j" (.opCall .sub (.var "j") (.int 16))) (.seq (.assign "d" (.opCall .div (.var "d") (.float 1 256))) (.assign "eps" (.opCall .add (.var "eps") (.int 1))))) .nil) (.seq (.assign "ds" (.call "__sr_format_ten" [(.opCall .mod (.var "k") (.int 16))])) (.seq (.sendBlock (.var "big") "each_with_index" [] ["y", "h"] ["y", "h"] (.ite (.send (.send (.var "j") ">>" [(.var "h")]) "odd?" []) (.seq (.assign "eps" (.opCall .add (.var "eps") (.int 1))) (.assign "ds" (.opCall .mul (.var "ds") (.var "y")))) .nil)) (.assign "d" (.opCall .div (.var "d") (.var "ds")))))) (.ite (.opCall .lt (.var "k") (.int 0)) (.seq (.assign "d" (.opCall .mul (.var "d") (.call "__sr_format_ten" [(.opCall .mod (.send (.var "k") "-@" []) (.int 16))]))) (.sendBlock (.var "big") "each_with_index" [] ["y", "h"] ["y", "h"] (.ite (.send (.send (.var "j") ">>" [(.var "h")]) "odd?" []) (.seq (.assign "eps" (.opCall .add (.var "eps") (.int 1))) (.assign "d" (.opCall .mul (.var "d") (.var "y")))) .nil))) .nil)) (.seq (.ite (.andOp (.var "check") (.opCall .lt (.var "d") (.float 10 (-1)))) (.seq (.ite (.var "fixed") (.assign "ilim" (.opCall .sub (.var "ilim") (.int 1))) .nil) (.seq (.ite (.opCall .le (.var "ilim") (.int 0)) (.ret .nil) .nil) (.seq (.assign "k" (.opCall .sub (.var "k") (.int 1))) (.seq (.assign "d" (.opCall .mul (.var "d") (.float 100 (-1)))) (.assign "eps" (.opCall .add (.var "eps") (.int 1))))))) .nil) (.seq (.assign "eps" (.opCall .mul (.opCall .mul (.opCall .add (.opCall .mul (.var "eps") (.var "d")) (.float 70 (-1))) (.float 2220446049250313 (-31))) (.call "__sr_format_ten" [(.opCall .sub (.var "ilim") (.int 1))]))) (.seq (.assign "q" (.int 0)) (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.bool true) (.seq (.assign "digit" (.send (.var "d") "to_i" [])) (.seq (.assign "d" (.opCall .sub (.var "d") (.send (.var "digit") "to_f" []))) (.seq (.assign "q" (.opCall .add (.opCall .mul (.var "q") (.int 10)) (.var "digit"))) (.seq (.ite (.orOp (.opCall .eq (.var "d") (.float 0 (-1))) (.opCall .eq (.var "i") (.var "ilim"))) (.brk .nil) .nil) (.seq (.assign "i" (.opCall .add (.var "i") (.int 1))) (.assign "d" (.opCall .mul (.var "d") (.float 100 (-1)))))))))) (.seq (.ite (.orOp (.opCall .gt (.var "d") (.opCall .add (.float 5 (-1)) (.var "eps"))) (.andOp (.opCall .ge (.var "d") (.opCall .sub (.float 5 (-1)) (.var "eps"))) (.send (.var "digit") "odd?" []))) (.assign "q" (.opCall .add (.var "q") (.int 1))) .nil) (.seq (.ite (.andOp (.andOp (.opCall .ge (.var "d") (.opCall .sub (.float 5 (-1)) (.var "eps"))) (.opCall .le (.var "d") (.opCall .add (.float 5 (-1)) (.var "eps")))) (.send (.var "digit") "even?" [])) (.ret (.sym "half")) .nil) (.seq (.assign "s" (.send (.var "q") "to_s" [])) (.arr [(.call "__sr_format_strip" [(.var "s")]), (.opCall .sub (.opCall .add (.opCall .add (.var "k") (.int 1)) (.send (.var "s") "size" [])) (.var "i"))])))))))))))))))))))))))

/-- `def __sr_format_scale(x)` -/
def «__sr_format_scale» : MethodDef where
  name := "__sr_format_scale"
  params := ["x"]
  body := (.seq (.assign "powers" (.arr [(.arr [(.int 512), (.float 13407807929942597 138)]), (.arr [(.int 512), (.float 13407807929942597 138)]), (.arr [(.int 256), (.float 1157920892373162 62)]), (.arr [(.int 128), (.float 3402823669209385 23)]), (.arr [(.int 64), (.float 184467440737095516160 (-1))]), (.arr [(.int 32), (.float 42949672960 (-1))]), (.arr [(.int 16), (.float 655360 (-1))]), (.arr [(.int 8), (.float 2560 (-1))]), (.arr [(.int 4), (.float 160 (-1))]), (.arr [(.int 2), (.float 40 (-1))]), (.arr [(.int 1), (.float 20 (-1))])])) (.seq (.assign "e" (.int 0)) (.seq (.sendBlock (.var "powers") "each" [] ["k", "y"] ["k", "y"] (.ite (.opCall .ge (.var "x") (.var "y")) (.seq (.assign "x" (.opCall .div (.var "x") (.var "y"))) (.assign "e" (.opCall .add (.var "e") (.var "k")))) .nil)) (.seq (.sendBlock (.var "powers") "each" [] ["k", "y"] ["k", "y"] (.ite (.andOp (.opCall .lt (.var "x") (.float 10 (-1))) (.opCall .lt (.opCall .mul (.var "x") (.var "y")) (.float 20 (-1)))) (.seq (.assign "x" (.opCall .mul (.var "x") (.var "y"))) (.assign "e" (.opCall .sub (.var "e") (.var "k")))) .nil)) (.arr [(.var "x"), (.var "e")])))))

/-- `def __sr_format_ten(k)` -/
def «__sr_format_ten» : MethodDef where
  name := "__sr_format_ten"
  params := ["k"]
  body := (.send (.arr [(.float 10 (-1)), (.float 1 1), (.float 1 2), (.float 1 3), (.float 1 4), (.float 1 5), (.float 1 6), (.float 1 7), (.float 1 8), (.float 1 9), (.float 1 10), (.float 1 11), (.float 1 12), (.float 1 13), (.float 1 14), (.float 1 15), (.float 1 16), (.float 1 17), (.float 1 18), (.float 1 19), (.float 1 20), (.float 1 21), (.float 1 22)]) "[]" [(.var "k")])

/-- `class Meter` の `def initialize(raw)` -/
def Meter.«initialize» : MethodDef where
  name := "initialize"
  params := ["raw"]
  body := (.ivarSet "@raw" (.var "raw"))

/-- `class Meter` の `def reading()` -/
def Meter.«reading» : MethodDef where
  name := "reading"
  params := []
  body := (.ite (.opCall .lt (.send .self "raw" []) (.int 0)) (.int 0) (.ite (.opCall .gt (.send .self "raw" []) (.int 4095)) (.int 4095) (.send .self "raw" [])))

/-- `class Meter` -/
def «Meter» : ClassDef where
  name := "Meter"
  members := [.reader "raw", .defn Meter.«initialize», .defn Meter.«reading»]

/-- `def line(raw)` -/
def «line» : MethodDef where
  name := "line"
  params := ["raw"]
  body := (.seq (.assign "__sr_1" (.str "%#06x")) (.seq (.assign "__sr_2" (.send (.new "Meter" [(.var "raw")]) "reading" [])) (.send (.call "__sr_format" [(.var "__sr_1"), (.ite (.isA (.var "__sr_2") "Array") (.var "__sr_2") (.arr [(.var "__sr_2")]))]) "%str_new" [])))

/-- `tests/programs/meter_report.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_format»,
  .defn «__sr_format_one»,
  .defn «__sr_format_kind»,
  .defn «__sr_format_float»,
  .defn «__sr_format_exact»,
  .defn «__sr_format_int»,
  .defn «__sr_format_integer»,
  .defn «__sr_format_char»,
  .defn «__sr_format_pad»,
  .defn «__sr_format_next»,
  .defn «__sr_format_digits»,
  .defn «__sr_format_star»,
  .defn «__sr_format_named»,
  .defn «__sr_format_numbered»,
  .defn «__sr_format_field»,
  .defn «__sr_format_dtoa»,
  .defn «__sr_format_hex»,
  .defn «__sr_format_narrow»,
  .defn «__sr_format_strip»,
  .defn «__sr_format_quick»,
  .defn «__sr_format_scale»,
  .defn «__sr_format_ten»,
  .classDef «Meter»,
  .defn «line»,
  .expr (.puts [(.call "line" [(.int 300)])]),
  .expr (.puts [(.call "line" [(.int (-7))])]),
  .expr (.puts [(.call "line" [(.int 9000)])])]

end SpinelSem.FromRuby.MeterReport

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.MeterReport.Code

open SpinelSem

/-- `def __sr_format(format, args)` を翻訳した Lean のコード（引数はローカル変数 `format`, `args`）。 -/
def «__sr_format» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "format")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_format_kind" [← var "format"], ← strLit " into String"])
    )
  let _ ← assign "cs" (← dispatch call (← var "format") "%fresh" [← strLit "chars"])
  let _ ← assign "st" (← arrLit [← var "args", ← lit 0, ← lit 1])
  let _ ← assign "format" (← dispatch call (← interp [← var "format"]) "%str_new" [])
  let _ ← assign "out" (← strLit "")
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do
    let _ ← assign "t" (← var "i")
    let _ ← whileM (do andM (do binopM call .lt (← var "t") (← dispatch call (← var "cs") "size" [])) (do binopM call .ne (← dispatch call (← var "cs") "[]" [← var "t"]) (← strLit "%"))) (do
      assign "t" (← binopM call .add (← var "t") (← lit 1))
    )
    let _ ← if (← binopM call .eq (← binopM call .add (← var "t") (← lit 1)) (← dispatch call (← var "cs") "size" [])).truthy then (do
        raiseCM "ArgumentError" (← strLit "incomplete format specifier; use %% (double %) instead")
      ) else (do
        pure .nil
      )
    let _ ← assign "out" (← binopM call .add (← var "out") (← dispatch call (← var "format") "[]" [← var "i", ← binopM call .sub (← var "t") (← var "i")]))
    let _ ← assign "i" (← var "t")
    if (← binopM call .lt (← var "t") (← dispatch call (← var "cs") "size" [])).truthy then
      let _ ← masgnM [(.var "made"), (.var "i")] [← call "__sr_format_one" [← var "cs", ← binopM call .add (← var "t") (← lit 1), ← var "st", ← var "format"]]
      assign "out" (← binopM call .add (← var "out") (← var "made"))
    else
      pure .nil
  )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_eq» (call : Callee) : denote call MeterReport.«__sr_format».body = «__sr_format» call := by
  simp only [MeterReport.«__sr_format», «__sr_format», denote_unfold] <;> rfl

/-- `def __sr_format_one(cs, i, st, format)` を翻訳した Lean のコード（引数はローカル変数 `cs`, `i`, `st`, `format`）。 -/
def «__sr_format_one» (call : Callee) : RubyM Value := do
  let _ ← assign "sharp" (.bool false)
  let _ ← assign "minus" (.bool false)
  let _ ← assign "plus" (.bool false)
  let _ ← assign "zero" (.bool false)
  let _ ← assign "space" (.bool false)
  let _ ← assign "width" .nil
  let _ ← assign "prec" .nil
  let _ ← assign "dotted" (.bool false)
  let _ ← assign "given" (.bool false)
  let _ ← assign "value" .nil
  let _ ← assign "name" .nil
  whileM (do pure (.bool true)) (do
    let _ ← assign "c" (← (if (← binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])).truthy then (do dispatch call (← var "cs") "[]" [← var "i"]) else (do strLit "")))
    if (← orM (do orM (do orM (do orM (do binopM call .eq (← var "c") (← strLit "#")) (do binopM call .eq (← var "c") (← strLit "-"))) (do binopM call .eq (← var "c") (← strLit "+"))) (do binopM call .eq (← var "c") (← strLit "0"))) (do binopM call .eq (← var "c") (← strLit " "))).truthy then
      let _ ← if (← isAM "NilClass" (← var "width")).truthy then (do
          pure .nil
        ) else (do
          raiseCM "ArgumentError" (← strLit "flag after width")
        )
      let _ ← if (← var "dotted").truthy then (do
          raiseCM "ArgumentError" (← strLit "flag after precision")
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "c") (← strLit "#")).truthy then (do
          assign "sharp" (.bool true)
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "c") (← strLit "-")).truthy then (do
          assign "minus" (.bool true)
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "c") (← strLit "+")).truthy then (do
          assign "plus" (.bool true)
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "c") (← strLit "0")).truthy then (do
          assign "zero" (.bool true)
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "c") (← strLit " ")).truthy then (do
          assign "space" (.bool true)
        ) else (do
          pure .nil
        )
      assign "i" (← binopM call .add (← var "i") (← lit 1))
    else
      if (← andM (do binopM call .ge (← var "c") (← strLit "1")) (do binopM call .le (← var "c") (← strLit "9"))).truthy then
        let _ ← masgnM [(.var "n"), (.var "i")] [← call "__sr_format_digits" [← var "cs", ← var "i", ← strLit "width"]]
        if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "$")).truthy then
          let _ ← if (← var "given").truthy then (do
              raiseCM "ArgumentError" (← interp [← strLit "value given twice - ", ← var "n", ← strLit "$"])
            ) else (do
              pure .nil
            )
          let _ ← assign "value" (← call "__sr_format_numbered" [← var "st", ← var "n"])
          let _ ← assign "given" (.bool true)
          assign "i" (← binopM call .add (← var "i") (← lit 1))
        else
          let _ ← if (← isAM "NilClass" (← var "width")).truthy then (do
              pure .nil
            ) else (do
              raiseCM "ArgumentError" (← strLit "width given twice")
            )
          let _ ← if (← var "dotted").truthy then (do
              raiseCM "ArgumentError" (← strLit "width after precision")
            ) else (do
              pure .nil
            )
          assign "width" (← var "n")
      else
        if (← orM (do binopM call .eq (← var "c") (← strLit "<")) (do binopM call .eq (← var "c") (← strLit "{"))).truthy then
          let _ ← assign "t" (← var "i")
          let _ ← whileM (do andM (do binopM call .lt (← var "t") (← dispatch call (← var "cs") "size" [])) (do binopM call .ne (← dispatch call (← var "cs") "[]" [← var "t"]) (← (if (← binopM call .eq (← var "c") (← strLit "<")).truthy then (do strLit ">") else (do strLit "}"))))) (do
            assign "t" (← binopM call .add (← var "t") (← lit 1))
          )
          let _ ← if (← binopM call .ge (← var "t") (← dispatch call (← var "cs") "size" [])).truthy then (do
              raiseCM "ArgumentError" (← strLit "malformed name - unmatched parenthesis")
            ) else (do
              pure .nil
            )
          let _ ← assign "text" (← dispatch call (← var "format") "[]" [← var "i", ← binopM call .add (← binopM call .sub (← var "t") (← var "i")) (← lit 1)])
          let _ ← if (← isAM "NilClass" (← var "name")).truthy then (do
              pure .nil
            ) else (do
              raiseCM "ArgumentError" (← interp [← strLit "named", ← var "text", ← strLit " after <", ← var "name", ← strLit ">"])
            )
          let _ ← if (← binopM call .gt (← dispatch call (← var "st") "[]" [← lit 1]) (← lit 0)).truthy then (do
              raiseCM "ArgumentError" (← interp [← strLit "named", ← var "text", ← strLit " after unnumbered(", ← dispatch call (← var "st") "[]" [← lit 1], ← strLit ")"])
            ) else (do
              pure .nil
            )
          let _ ← if (← binopM call .eq (← dispatch call (← var "st") "[]" [← lit 1]) (← lit (-1))).truthy then (do
              raiseCM "ArgumentError" (← interp [← strLit "named", ← var "text", ← strLit " after numbered"])
            ) else (do
              pure .nil
            )
          let _ ← dispatch call (← var "st") "[]=" [← lit 1, ← lit (-2)]
          let _ ← if (← orM (do binopM call .ne (← dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "size" []) (← lit 1)) (do notM (← isAM "Hash" (← dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "[]" [← lit 0])))).truthy then (do
              raiseCM "ArgumentError" (← strLit "one hash required")
            ) else (do
              pure .nil
            )
          let _ ← assign "name" (← dispatch call (← var "format") "[]" [← binopM call .add (← var "i") (← lit 1), ← binopM call .sub (← binopM call .sub (← var "t") (← var "i")) (← lit 1)])
          let _ ← assign "value" (← call "__sr_format_named" [← dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "[]" [← lit 0], ← dispatch call (← var "name") "to_sym" [], ← var "text"])
          let _ ← assign "given" (.bool true)
          let _ ← assign "i" (← binopM call .add (← var "t") (← lit 1))
          if (← binopM call .eq (← var "c") (← strLit "{")).truthy then
            returnM (← arrLit [← call "__sr_format_pad" [← dispatch call (← interp [← var "value"]) "%str_new" [], ← var "minus", ← var "width", ← var "prec"], ← var "i"])
          else
            pure .nil
        else
          if (← binopM call .eq (← var "c") (← strLit "*")).truthy then
            let _ ← if (← isAM "NilClass" (← var "width")).truthy then (do
                pure .nil
              ) else (do
                raiseCM "ArgumentError" (← strLit "width given twice")
              )
            let _ ← if (← var "dotted").truthy then (do
                raiseCM "ArgumentError" (← strLit "width after precision")
              ) else (do
                pure .nil
              )
            let _ ← masgnM [(.var "width"), (.var "i")] [← call "__sr_format_star" [← var "st", ← var "cs", ← var "i", ← strLit "width"]]
            let _ ← if (← binopM call .lt (← var "width") (← lit 0)).truthy then (do
                assign "minus" (.bool true)
              ) else (do
                pure .nil
              )
            if (← binopM call .lt (← var "width") (← lit 0)).truthy then
              assign "width" (← dispatch call (← var "width") "-@" [])
            else
              pure .nil
          else
            if (← binopM call .eq (← var "c") (← strLit ".")).truthy then
              let _ ← if (← var "dotted").truthy then (do
                  raiseCM "ArgumentError" (← strLit "precision given twice")
                ) else (do
                  pure .nil
                )
              let _ ← assign "dotted" (.bool true)
              let _ ← assign "i" (← binopM call .add (← var "i") (← lit 1))
              if (← andM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "*"))).truthy then
                let _ ← masgnM [(.var "prec"), (.var "i")] [← call "__sr_format_star" [← var "st", ← var "cs", ← var "i", ← strLit "prec"]]
                if (← binopM call .lt (← var "prec") (← lit 0)).truthy then
                  assign "prec" .nil
                else
                  pure .nil
              else
                masgnM [(.var "prec"), (.var "i")] [← call "__sr_format_digits" [← var "cs", ← var "i", ← strLit "precision"]]
            else
              if (← binopM call .eq (← var "c") (← strLit "%")).truthy then
                let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do var "sharp") (do var "minus")) (do var "plus")) (do var "zero")) (do var "space")) (do var "dotted")) (do notM (← isAM "NilClass" (← var "width")))).truthy then (do
                    raiseCM "ArgumentError" (← strLit "invalid format character - %")
                  ) else (do
                    pure .nil
                  )
                returnM (← arrLit [← strLit "%", ← binopM call .add (← var "i") (← lit 1)])
              else
                if (← dispatch call (← arrLit [← strLit "c", ← strLit "s", ← strLit "p", ← strLit "d", ← strLit "i", ← strLit "u", ← strLit "o", ← strLit "x", ← strLit "X", ← strLit "b", ← strLit "B", ← strLit "f", ← strLit "e", ← strLit "E", ← strLit "g", ← strLit "G", ← strLit "a", ← strLit "A"]) "include?" [← var "c"]).truthy then
                  let _ ← if (← orM (do andM (do notM (← isAM "NilClass" (← var "width"))) (do binopM call .gt (← var "width") (← lit 100000))) (do andM (do notM (← isAM "NilClass" (← var "prec"))) (do binopM call .gt (← var "prec") (← lit 100000)))).truthy then (do
                      dispatch call .nil "%oom:format with a huge width or precision" []
                    ) else (do
                      pure .nil
                    )
                  let _ ← if (← var "given").truthy then (do
                      pure .nil
                    ) else (do
                      assign "value" (← call "__sr_format_next" [← var "st"])
                    )
                  let _ ← if (← binopM call .eq (← var "c") (← strLit "s")).truthy then (do
                      assign "made" (← call "__sr_format_pad" [← dispatch call (← interp [← var "value"]) "%str_new" [], ← var "minus", ← var "width", ← var "prec"])
                    ) else (do
                      if (← binopM call .eq (← var "c") (← strLit "p")).truthy then
                        assign "made" (← call "__sr_format_pad" [← dispatch call (← var "value") "inspect" [], ← var "minus", ← var "width", ← var "prec"])
                      else
                        if (← binopM call .eq (← var "c") (← strLit "c")).truthy then
                          let _ ← assign "made" (← call "__sr_format_char" [← var "value", ← var "format"])
                          let _ ← assign "blank" (← (if (← isAM "NilClass" (← var "width")).truthy then (do lit 0) else (do binopM call .sub (← var "width") (← (if (← binopM call .eq (← var "made") (← strLit "")).truthy then (do lit 0) else (do lit 1))))))
                          let _ ← assign "blank" (← (if (← binopM call .gt (← var "blank") (← lit 0)).truthy then (do binopM call .mul (← strLit " ") (← var "blank")) else (do strLit "")))
                          assign "made" (← (if (← var "minus").truthy then (do binopM call .add (← var "made") (← var "blank")) else (do binopM call .add (← var "blank") (← var "made"))))
                        else
                          if (← dispatch call (← arrLit [← strLit "d", ← strLit "i", ← strLit "u", ← strLit "o", ← strLit "x", ← strLit "X", ← strLit "b", ← strLit "B"]) "include?" [← var "c"]).truthy then
                            assign "made" (← call "__sr_format_int" [← var "c", ← call "__sr_format_integer" [← var "value"], ← arrLit [← var "sharp", ← var "minus", ← var "plus", ← var "zero", ← var "space"], ← var "width", ← var "prec"])
                          else
                            if (← andM (do binopM call .eq (← var "c") (← strLit "f")) (do orM (do isAM "Integer" (← var "value")) (do isAM "Rational" (← var "value")))).truthy then
                              assign "made" (← call "__sr_format_exact" [← var "value", ← arrLit [← var "sharp", ← var "minus", ← var "plus", ← var "zero", ← var "space"], ← var "width", ← (if (← isAM "NilClass" (← var "prec")).truthy then (do lit 6) else (do var "prec"))])
                            else
                              assign "made" (← call "__sr_format_float" [← var "c", ← (if (← isAM "Float" (← var "value")).truthy then (do var "value") else (do dispatch call .nil "%conv" [← strLit "Float", ← var "value"])), ← arrLit [← var "sharp", ← var "minus", ← var "plus", ← var "zero", ← var "space"], ← var "width", ← var "prec"])
                    )
                  returnM (← arrLit [← var "made", ← binopM call .add (← var "i") (← lit 1)])
                else
                  raiseCM "ArgumentError" (← (if (← andM (do binopM call .ge (← var "c") (← strLit " ")) (do binopM call .le (← var "c") (← strLit "~"))).truthy then (do interp [← strLit "malformed format string - %", ← var "c"]) else (do strLit "malformed format string")))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_one_eq» (call : Callee) : denote call MeterReport.«__sr_format_one».body = «__sr_format_one» call := by
  simp only [MeterReport.«__sr_format_one», «__sr_format_one», denote_unfold] <;> rfl

/-- `def __sr_format_kind(value)` を翻訳した Lean のコード（引数はローカル変数 `value`）。 -/
def «__sr_format_kind» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← var "value")).truthy then
    strLit "nil"
  else
    if (← isAM "TrueClass" (← var "value")).truthy then
      strLit "true"
    else
      if (← isAM "FalseClass" (← var "value")).truthy then
        strLit "false"
      else
        dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "value"]) "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_kind_eq» (call : Callee) : denote call MeterReport.«__sr_format_kind».body = «__sr_format_kind» call := by
  simp only [MeterReport.«__sr_format_kind», «__sr_format_kind», denote_unfold] <;> rfl

/-- `def __sr_format_float(c, x, flags, width, prec)` を翻訳した Lean のコード（引数はローカル変数 `c`, `x`, `flags`, `width`, `prec`）。 -/
def «__sr_format_float» (call : Callee) : RubyM Value := do
  let _ ← assign "minus" (← orM (do binopM call .lt (← var "x") (← floatLitM 0 (-1))) (do andM (do binopM call .eq (← var "x") (← floatLitM 0 (-1))) (do binopM call .lt (← binopM call .div (← floatLitM 10 (-1)) (← var "x")) (← floatLitM 0 (-1)))))
  let _ ← assign "mark" (← (if (← var "minus").truthy then (do strLit "-") else (do (if (← dispatch call (← var "flags") "[]" [← lit 2]).truthy then (do strLit "+") else (do (if (← dispatch call (← var "flags") "[]" [← lit 4]).truthy then (do strLit " ") else (do strLit "")))))))
  let _ ← if (← orM (do dispatch call (← var "x") "nan?" []) (do dispatch call (← var "x") "infinite?" [])).truthy then (do
      returnM (← call "__sr_format_pad" [← binopM call .add (← var "mark") (← (if (← dispatch call (← var "x") "nan?" []).truthy then (do strLit "NaN") else (do strLit "Inf"))), ← dispatch call (← var "flags") "[]" [← lit 1], ← var "width", .nil])
    ) else (do
      pure .nil
    )
  let _ ← assign "x" (← dispatch call (← var "x") "abs" [])
  let _ ← if (← orM (do binopM call .eq (← var "c") (← strLit "a")) (do binopM call .eq (← var "c") (← strLit "A"))).truthy then (do
      let _ ← assign "body" (← call "__sr_format_hex" [← var "x", ← dispatch call (← var "flags") "[]" [← lit 0], ← var "prec"])
      returnM (← call "__sr_format_field" [← binopM call .add (← var "mark") (← (if (← binopM call .eq (← var "c") (← strLit "a")).truthy then (do strLit "0x") else (do strLit "0X"))), ← (if (← binopM call .eq (← var "c") (← strLit "a")).truthy then (do var "body") else (do dispatch call (← var "body") "upcase" [])), ← var "flags", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← assign "p" (← (if (← isAM "NilClass" (← var "prec")).truthy then (do lit 6) else (do var "prec")))
  let _ ← masgnM [(.var "ds"), (.var "k")] [← (if (← binopM call .eq (← var "x") (← floatLitM 0 (-1))).truthy then (do arrLit [← strLit "0", ← lit 1]) else (do call "__sr_format_dtoa" [← var "x", ← (if (← binopM call .eq (← var "c") (← strLit "f")).truthy then (do var "p") else (do (if (← orM (do binopM call .eq (← var "c") (← strLit "e")) (do binopM call .eq (← var "c") (← strLit "E"))).truthy then (do binopM call .add (← var "p") (← lit 1)) else (do (if (← binopM call .eq (← var "p") (← lit 0)).truthy then (do lit 1) else (do var "p")))))), ← binopM call .eq (← var "c") (← strLit "f")]))]
  let _ ← if (← binopM call .eq (← var "c") (← strLit "f")).truthy then (do
      let _ ← assign "whole" (← (if (← binopM call .gt (← var "k") (← lit 0)).truthy then (do binopM call .add (← dispatch call (← var "ds") "[]" [← lit 0, ← var "k"]) (← binopM call .mul (← strLit "0") (← (if (← binopM call .gt (← var "k") (← dispatch call (← var "ds") "size" [])).truthy then (do binopM call .sub (← var "k") (← dispatch call (← var "ds") "size" [])) else (do lit 0))))) else (do strLit "0")))
      let _ ← assign "frac" (← (if (← binopM call .gt (← var "k") (← lit 0)).truthy then (do (if (← binopM call .gt (← dispatch call (← var "ds") "size" []) (← var "k")).truthy then (do dispatch call (← var "ds") "[]" [← var "k", ← binopM call .sub (← dispatch call (← var "ds") "size" []) (← var "k")]) else (do strLit ""))) else (do binopM call .add (← binopM call .mul (← strLit "0") (← dispatch call (← var "k") "-@" [])) (← var "ds"))))
      let _ ← if (← binopM call .eq (← var "x") (← floatLitM 0 (-1))).truthy then (do
          assign "frac" (← strLit "")
        ) else (do
          pure .nil
        )
      returnM (← call "__sr_format_field" [← var "mark", ← dispatch call (← binopM call .add (← binopM call .add (← binopM call .add (← var "whole") (← (if (← orM (do binopM call .gt (← var "p") (← lit 0)) (do dispatch call (← var "flags") "[]" [← lit 0])).truthy then (do strLit ".") else (do strLit "")))) (← var "frac")) (← binopM call .mul (← strLit "0") (← binopM call .sub (← var "p") (← dispatch call (← var "frac") "size" [])))) "%str_new" [], ← var "flags", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "c") (← strLit "e")) (do binopM call .eq (← var "c") (← strLit "E"))).truthy then (do
      assign "ds" (← dispatch call (← binopM call .add (← var "ds") (← binopM call .mul (← strLit "0") (← binopM call .sub (← binopM call .add (← var "p") (← lit 1)) (← dispatch call (← var "ds") "size" [])))) "%str_new" [])
    ) else (do
      if (← andM (do dispatch call (← var "flags") "[]" [← lit 0]) (do binopM call .lt (← dispatch call (← var "ds") "size" []) (← var "p"))).truthy then
        assign "ds" (← dispatch call (← binopM call .add (← var "ds") (← binopM call .mul (← strLit "0") (← binopM call .sub (← var "p") (← dispatch call (← var "ds") "size" [])))) "%str_new" [])
      else
        pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do binopM call .eq (← var "c") (← strLit "e")) (do binopM call .eq (← var "c") (← strLit "E"))) (do binopM call .le (← var "k") (← lit (-4)))) (do andM (do binopM call .gt (← var "k") (← var "p")) (do binopM call .gt (← var "k") (← lit 1)))).truthy then (do
      let _ ← assign "e" (← binopM call .sub (← var "k") (← lit 1))
      let _ ← assign "body" (← binopM call .add (← binopM call .add (← dispatch call (← var "ds") "[]" [← lit 0, ← lit 1]) (← (if (← orM (do binopM call .gt (← dispatch call (← var "ds") "size" []) (← lit 1)) (do dispatch call (← var "flags") "[]" [← lit 0])).truthy then (do strLit ".") else (do strLit "")))) (← dispatch call (← var "ds") "[]" [← lit 1, ← binopM call .sub (← dispatch call (← var "ds") "size" []) (← lit 1)]))
      assign "body" (← binopM call .add (← var "body") (← binopM call .add (← binopM call .add (← binopM call .add (← (if (← orM (do binopM call .eq (← var "c") (← strLit "E")) (do binopM call .eq (← var "c") (← strLit "G"))).truthy then (do strLit "E") else (do strLit "e"))) (← (if (← binopM call .lt (← var "e") (← lit 0)).truthy then (do strLit "-") else (do strLit "+")))) (← (if (← binopM call .lt (← dispatch call (← var "e") "abs" []) (← lit 10)).truthy then (do strLit "0") else (do strLit "")))) (← dispatch call (← dispatch call (← var "e") "abs" []) "to_s" [])))
    ) else (do
      if (← binopM call .le (← var "k") (← lit 0)).truthy then
        assign "body" (← dispatch call (← binopM call .add (← binopM call .add (← strLit "0.") (← binopM call .mul (← strLit "0") (← dispatch call (← var "k") "-@" []))) (← var "ds")) "%str_new" [])
      else
        if (← binopM call .ge (← var "k") (← dispatch call (← var "ds") "size" [])).truthy then
          assign "body" (← dispatch call (← binopM call .add (← binopM call .add (← var "ds") (← binopM call .mul (← strLit "0") (← binopM call .sub (← var "k") (← dispatch call (← var "ds") "size" [])))) (← (if (← dispatch call (← var "flags") "[]" [← lit 0]).truthy then (do strLit ".") else (do strLit "")))) "%str_new" [])
        else
          assign "body" (← dispatch call (← binopM call .add (← binopM call .add (← dispatch call (← var "ds") "[]" [← lit 0, ← var "k"]) (← strLit ".")) (← dispatch call (← var "ds") "[]" [← var "k", ← binopM call .sub (← dispatch call (← var "ds") "size" []) (← var "k")])) "%str_new" [])
    )
  call "__sr_format_field" [← var "mark", ← var "body", ← var "flags", ← var "width"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_float_eq» (call : Callee) : denote call MeterReport.«__sr_format_float».body = «__sr_format_float» call := by
  simp only [MeterReport.«__sr_format_float», «__sr_format_float», denote_unfold] <;> rfl

/-- `def __sr_format_exact(v, flags, width, prec)` を翻訳した Lean のコード（引数はローカル変数 `v`, `flags`, `width`, `prec`）。 -/
def «__sr_format_exact» (call : Callee) : RubyM Value := do
  let _ ← assign "mark" (← (if (← binopM call .lt (← var "v") (← lit 0)).truthy then (do strLit "-") else (do (if (← dispatch call (← var "flags") "[]" [← lit 2]).truthy then (do strLit "+") else (do (if (← dispatch call (← var "flags") "[]" [← lit 4]).truthy then (do strLit " ") else (do strLit "")))))))
  let _ ← if (← isAM "Integer" (← var "v")).truthy then (do
      assign "s" (← dispatch call (← binopM call .add (← dispatch call (← dispatch call (← var "v") "to_s" []) "delete" [← strLit "-"]) (← binopM call .mul (← strLit "0") (← var "prec"))) "%str_new" [])
    ) else (do
      let _ ← assign "den" (← dispatch call (← var "v") "denominator" [])
      let _ ← if (← binopM call .gt (← dispatch call (← var "den") "bit_length" []) (← lit 59)).truthy then (do
          dispatch call .nil "%oom:format %f of a Rational with a huge denominator" []
        ) else (do
          pure .nil
        )
      let _ ← assign "rest" (← dispatch call (← dispatch call (← var "v") "numerator" []) "abs" [])
      let _ ← assign "s" (← dispatch call (← binopM call .div (← var "rest") (← var "den")) "to_s" [])
      let _ ← sendBlock call (← var "prec") "times" [] (blockM [] [] (do
        let _ ← assign "rest" (← binopM call .mul (← binopM call .mod (← var "rest") (← var "den")) (← lit 10))
        assign "s" (← binopM call .add (← var "s") (← dispatch call (← binopM call .div (← var "rest") (← var "den")) "to_s" []))
      ))
      if (← binopM call .ge (← binopM call .add (← binopM call .mod (← var "rest") (← var "den")) (← binopM call .div (← var "den") (← lit 2))) (← var "den")).truthy then
        assign "s" (← dispatch call (← var "s") "%fresh" [← strLit "succ"])
      else
        pure .nil
    )
  let _ ← if (← binopM call .le (← dispatch call (← var "s") "size" []) (← var "prec")).truthy then (do
      assign "s" (← dispatch call (← binopM call .add (← binopM call .mul (← strLit "0") (← binopM call .sub (← binopM call .add (← var "prec") (← lit 1)) (← dispatch call (← var "s") "size" []))) (← var "s")) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← var "prec") (← lit 0)).truthy then (do
      assign "s" (← dispatch call (← binopM call .add (← binopM call .add (← dispatch call (← var "s") "[]" [← lit 0, ← binopM call .sub (← dispatch call (← var "s") "size" []) (← var "prec")]) (← strLit ".")) (← dispatch call (← var "s") "[]" [← binopM call .sub (← dispatch call (← var "s") "size" []) (← var "prec"), ← var "prec"])) "%str_new" [])
    ) else (do
      pure .nil
    )
  call "__sr_format_field" [← var "mark", ← var "s", ← var "flags", ← var "width"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_exact_eq» (call : Callee) : denote call MeterReport.«__sr_format_exact».body = «__sr_format_exact» call := by
  simp only [MeterReport.«__sr_format_exact», «__sr_format_exact», denote_unfold] <;> rfl

/-- `def __sr_format_int(c, v, flags, width, prec)` を翻訳した Lean のコード（引数はローカル変数 `c`, `v`, `flags`, `width`, `prec`）。 -/
def «__sr_format_int» (call : Callee) : RubyM Value := do
  let _ ← assign "base" (← (if (← orM (do binopM call .eq (← var "c") (← strLit "x")) (do binopM call .eq (← var "c") (← strLit "X"))).truthy then (do lit 16) else (do (if (← binopM call .eq (← var "c") (← strLit "o")).truthy then (do lit 8) else (do (if (← orM (do binopM call .eq (← var "c") (← strLit "b")) (do binopM call .eq (← var "c") (← strLit "B"))).truthy then (do lit 2) else (do lit 10)))))))
  let _ ← assign "dots" (← andM (do andM (do andM (do binopM call .lt (← var "v") (← lit 0)) (do binopM call .ne (← var "base") (← lit 10))) (do notM (← dispatch call (← var "flags") "[]" [← lit 2]))) (do notM (← dispatch call (← var "flags") "[]" [← lit 4])))
  let _ ← assign "mark" (← (if (← var "dots").truthy then (do strLit "") else (do (if (← binopM call .lt (← var "v") (← lit 0)).truthy then (do strLit "-") else (do (if (← dispatch call (← var "flags") "[]" [← lit 2]).truthy then (do strLit "+") else (do (if (← dispatch call (← var "flags") "[]" [← lit 4]).truthy then (do strLit " ") else (do strLit "")))))))))
  let _ ← if (← var "dots").truthy then (do
      let _ ← assign "s" (← dispatch call (← dispatch call (← binopM call .sub (← lit (-1)) (← var "v")) "to_s" [← var "base"]) "%fresh" [← strLit "tr", ← dispatch call (← strLit "0123456789abcdef") "[]" [← lit 0, ← var "base"], ← dispatch call (← strLit "fedcba9876543210") "[]" [← binopM call .sub (← lit 16) (← var "base"), ← var "base"]])
      let _ ← assign "top" (← (if (← binopM call .eq (← var "base") (← lit 16)).truthy then (do strLit "f") else (do (if (← binopM call .eq (← var "base") (← lit 8)).truthy then (do strLit "7") else (do strLit "1")))))
      let _ ← whileM (do andM (do andM (do binopM call .gt (← dispatch call (← var "s") "size" []) (← lit 1)) (do binopM call .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "top"))) (do binopM call .eq (← dispatch call (← var "s") "[]" [← lit 1]) (← var "top"))) (do
        assign "s" (← dispatch call (← var "s") "[]" [← lit 1, ← binopM call .sub (← dispatch call (← var "s") "size" []) (← lit 1)])
      )
      if (← binopM call .eq (← dispatch call (← var "s") "[]" [← lit 0]) (← var "top")).truthy then
        pure .nil
      else
        assign "s" (← binopM call .add (← var "top") (← var "s"))
    ) else (do
      assign "s" (← dispatch call (← dispatch call (← var "v") "to_s" [← var "base"]) "delete" [← strLit "-"])
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "X")).truthy then (do
      assign "s" (← dispatch call (← var "s") "%fresh" [← strLit "upcase"])
    ) else (do
      pure .nil
    )
  let _ ← assign "prefix" (← (if (← orM (do notM (← dispatch call (← var "flags") "[]" [← lit 0])) (do binopM call .eq (← var "base") (← lit 10))).truthy then (do strLit "") else (do (if (← binopM call .eq (← var "c") (← strLit "o")).truthy then (do strLit "0") else (do binopM call .add (← strLit "0") (← var "c"))))))
  let _ ← assign "w" (← binopM call .sub (← (if (← isAM "NilClass" (← var "width")).truthy then (do lit (-1)) else (do var "width"))) (← dispatch call (← var "mark") "size" []))
  let _ ← assign "q" (← (if (← isAM "NilClass" (← var "prec")).truthy then (do lit (-1)) else (do var "prec")))
  let _ ← if (← var "dots").truthy then (do
      let _ ← assign "w" (← binopM call .sub (← var "w") (← lit 2))
      assign "q" (← binopM call .sub (← var "q") (← lit 2))
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "prefix") (← strLit "0")).truthy then (do
      if (← var "dots").truthy then
        assign "prefix" (← strLit "")
      else
        if (← binopM call .eq (← var "s") (← strLit "0")).truthy then
          let _ ← assign "s" (← strLit "")
          if (← isAM "NilClass" (← var "prec")).truthy then
            pure .nil
          else
            assign "q" (← binopM call .sub (← var "q") (← lit 1))
        else
          if (← andM (do notM (← isAM "NilClass" (← var "prec"))) (do binopM call .gt (← var "q") (← dispatch call (← var "s") "size" []))).truthy then
            assign "prefix" (← strLit "")
          else
            pure .nil
    ) else (do
      if (← binopM call .eq (← var "s") (← strLit "0")).truthy then
        assign "prefix" (← strLit "")
      else
        pure .nil
    )
  let _ ← assign "w" (← binopM call .sub (← var "w") (← dispatch call (← var "prefix") "size" []))
  let _ ← if (← andM (do andM (do dispatch call (← var "flags") "[]" [← lit 3]) (do notM (← dispatch call (← var "flags") "[]" [← lit 1]))) (do isAM "NilClass" (← var "prec"))).truthy then (do
      let _ ← assign "q" (← var "w")
      assign "w" (← lit 0)
    ) else (do
      let _ ← if (← andM (do andM (do binopM call .eq (← var "prefix") (← strLit "")) (do binopM call .eq (← var "q") (← lit 0))) (do binopM call .eq (← var "s") (← strLit "0"))).truthy then (do
          assign "s" (← strLit "")
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .lt (← var "q") (← dispatch call (← var "s") "size" [])).truthy then (do
          assign "q" (← dispatch call (← var "s") "size" [])
        ) else (do
          pure .nil
        )
      assign "w" (← binopM call .sub (← var "w") (← var "q"))
    )
  let _ ← assign "fill" (← (if (← binopM call .gt (← var "q") (← dispatch call (← var "s") "size" [])).truthy then (do binopM call .mul (← (if (← var "dots").truthy then (do (if (← binopM call .eq (← var "c") (← strLit "X")).truthy then (do strLit "F") else (do (if (← binopM call .eq (← var "base") (← lit 16)).truthy then (do strLit "f") else (do (if (← binopM call .eq (← var "base") (← lit 8)).truthy then (do strLit "7") else (do strLit "1"))))))) else (do strLit "0"))) (← binopM call .sub (← var "q") (← dispatch call (← var "s") "size" []))) else (do strLit "")))
  let _ ← assign "body" (← binopM call .add (← binopM call .add (← binopM call .add (← binopM call .add (← var "mark") (← var "prefix")) (← (if (← var "dots").truthy then (do strLit "..") else (do strLit "")))) (← var "fill")) (← var "s"))
  let _ ← if (← binopM call .le (← var "w") (← lit 0)).truthy then (do
      returnM (← var "body")
    ) else (do
      pure .nil
    )
  if (← dispatch call (← var "flags") "[]" [← lit 1]).truthy then
    dispatch call (← binopM call .add (← var "body") (← binopM call .mul (← strLit " ") (← var "w"))) "%str_new" []
  else
    dispatch call (← binopM call .add (← binopM call .mul (← strLit " ") (← var "w")) (← var "body")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_int_eq» (call : Callee) : denote call MeterReport.«__sr_format_int».body = «__sr_format_int» call := by
  simp only [MeterReport.«__sr_format_int», «__sr_format_int», denote_unfold] <;> rfl

/-- `def __sr_format_integer(value)` を翻訳した Lean のコード（引数はローカル変数 `value`）。 -/
def «__sr_format_integer» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← var "value")).truthy then (do
      returnM (← var "value")
    ) else (do
      pure .nil
    )
  if (← isAM "Float" (← var "value")).truthy then
    dispatch call (← var "value") "to_i" []
  else
    dispatch call .nil "%conv" [← strLit "Integer", ← var "value"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_integer_eq» (call : Callee) : denote call MeterReport.«__sr_format_integer».body = «__sr_format_integer» call := by
  simp only [MeterReport.«__sr_format_integer», «__sr_format_integer», denote_unfold] <;> rfl

/-- `def __sr_format_char(value, format)` を翻訳した Lean のコード（引数はローカル変数 `value`, `format`）。 -/
def «__sr_format_char» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "String" (← var "value")).truthy then (do
      returnM (← dispatch call (← dispatch call (← var "value") "[]" [← lit 0, ← lit 1]) "to_s" [])
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← call "__sr_format_narrow" [← var "value"])
  let _ ← if (← orM (do binopM call .lt (← var "n") (← lit 0)) (do binopM call .gt (← var "n") (← lit 1114111))).truthy then (do
      raiseCM "ArgumentError" (← strLit "invalid character")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .ge (← var "n") (← lit 128)) (do dispatch call (← dispatch call (← binopM call .add (← var "format") (← strLit "\x00")) "inspect" []) "end_with?" [← strLit "x00\""])).truthy then (do
      dispatch call .nil "%oom:format %c with a byte String" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .ge (← var "n") (← lit 55296)) (do binopM call .le (← var "n") (← lit 57343))).truthy then (do
      returnM (← dispatch call (← binopM call .add (← binopM call .add (← dispatch call (← lit 237) "chr" []) (← dispatch call (← binopM call .add (← binopM call .mod (← binopM call .div (← var "n") (← lit 64)) (← lit 64)) (← lit 128)) "chr" [])) (← dispatch call (← binopM call .add (← binopM call .mod (← var "n") (← lit 64)) (← lit 128)) "chr" [])) "force_encoding" [← strLit "UTF-8"])
    ) else (do
      pure .nil
    )
  if (← binopM call .lt (← var "n") (← lit 128)).truthy then
    dispatch call (← strLit "\x00\x01\x02\x03\x04\x05\x06\x07\x08\t\n\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\x7f") "[]" [← var "n"]
  else
    dispatch call (← var "n") "%fresh" [← strLit "chr", ← strLit "UTF-8"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_char_eq» (call : Callee) : denote call MeterReport.«__sr_format_char».body = «__sr_format_char» call := by
  simp only [MeterReport.«__sr_format_char», «__sr_format_char», denote_unfold] <;> rfl

/-- `def __sr_format_pad(text, minus, width, prec)` を翻訳した Lean のコード（引数はローカル変数 `text`, `minus`, `width`, `prec`）。 -/
def «__sr_format_pad» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "prec"))) (do binopM call .lt (← var "prec") (← dispatch call (← var "text") "size" []))).truthy then (do
      assign "text" (← dispatch call (← var "text") "[]" [← lit 0, ← var "prec"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "width")) (do binopM call .le (← var "width") (← dispatch call (← var "text") "size" []))).truthy then (do
      returnM (← var "text")
    ) else (do
      pure .nil
    )
  if (← var "minus").truthy then
    dispatch call (← binopM call .add (← var "text") (← binopM call .mul (← strLit " ") (← binopM call .sub (← var "width") (← dispatch call (← var "text") "size" [])))) "%str_new" []
  else
    dispatch call (← binopM call .add (← binopM call .mul (← strLit " ") (← binopM call .sub (← var "width") (← dispatch call (← var "text") "size" []))) (← var "text")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_pad_eq» (call : Callee) : denote call MeterReport.«__sr_format_pad».body = «__sr_format_pad» call := by
  simp only [MeterReport.«__sr_format_pad», «__sr_format_pad», denote_unfold] <;> rfl

/-- `def __sr_format_next(st)` を翻訳した Lean のコード（引数はローカル変数 `st`）。 -/
def «__sr_format_next» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← var "st") "[]" [← lit 1]) (← lit (-1))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "unnumbered(", ← dispatch call (← var "st") "[]" [← lit 2], ← strLit ") mixed with numbered"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← dispatch call (← var "st") "[]" [← lit 1]) (← lit (-2))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "unnumbered(", ← dispatch call (← var "st") "[]" [← lit 2], ← strLit ") mixed with named"])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "st") "[]=" [← lit 1, ← dispatch call (← var "st") "[]" [← lit 2]]
  let _ ← dispatch call (← var "st") "[]=" [← lit 2, ← binopM call .add (← dispatch call (← var "st") "[]" [← lit 2]) (← lit 1)]
  let _ ← if (← binopM call .gt (← dispatch call (← var "st") "[]" [← lit 1]) (← dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "size" [])).truthy then (do
      raiseCM "ArgumentError" (← strLit "too few arguments")
    ) else (do
      pure .nil
    )
  dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "[]" [← binopM call .sub (← dispatch call (← var "st") "[]" [← lit 1]) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_next_eq» (call : Callee) : denote call MeterReport.«__sr_format_next».body = «__sr_format_next» call := by
  simp only [MeterReport.«__sr_format_next», «__sr_format_next», denote_unfold] <;> rfl

/-- `def __sr_format_digits(cs, i, what)` を翻訳した Lean のコード（引数はローカル変数 `cs`, `i`, `what`）。 -/
def «__sr_format_digits» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← whileM (do andM (do andM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do binopM call .ge (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "0"))) (do binopM call .le (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "9"))) (do
    let _ ← assign "n" (← binopM call .add (← binopM call .mul (← var "n") (← lit 10)) (← dispatch call (← dispatch call (← var "cs") "[]" [← var "i"]) "to_i" []))
    let _ ← if (← binopM call .gt (← var "n") (← lit 2147483647)).truthy then (do
        raiseCM "ArgumentError" (← interp [← var "what", ← strLit " too big"])
      ) else (do
        pure .nil
      )
    assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  let _ ← if (← binopM call .ge (← var "i") (← dispatch call (← var "cs") "size" [])).truthy then (do
      raiseCM "ArgumentError" (← strLit "malformed format string - %*[0-9]")
    ) else (do
      pure .nil
    )
  arrLit [← var "n", ← var "i"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_digits_eq» (call : Callee) : denote call MeterReport.«__sr_format_digits».body = «__sr_format_digits» call := by
  simp only [MeterReport.«__sr_format_digits», «__sr_format_digits», denote_unfold] <;> rfl

/-- `def __sr_format_star(st, cs, i, what)` を翻訳した Lean のコード（引数はローカル変数 `st`, `cs`, `i`, `what`）。 -/
def «__sr_format_star» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "n"), (.var "t")] [← call "__sr_format_digits" [← var "cs", ← binopM call .add (← var "i") (← lit 1), ← var "what"]]
  let _ ← if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "t"]) (← strLit "$")).truthy then (do
      returnM (← arrLit [← call "__sr_format_narrow" [← call "__sr_format_numbered" [← var "st", ← var "n"]], ← binopM call .add (← var "t") (← lit 1)])
    ) else (do
      pure .nil
    )
  arrLit [← call "__sr_format_narrow" [← call "__sr_format_next" [← var "st"]], ← binopM call .add (← var "i") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_star_eq» (call : Callee) : denote call MeterReport.«__sr_format_star».body = «__sr_format_star» call := by
  simp only [MeterReport.«__sr_format_star», «__sr_format_star», denote_unfold] <;> rfl

/-- `def __sr_format_named(h, key, text)` を翻訳した Lean のコード（引数はローカル変数 `h`, `key`, `text`）。 -/
def «__sr_format_named» (call : Callee) : RubyM Value := do
  let _ ← assign "value" (← dispatch call (← var "h") "[]" [← var "key"])
  let _ ← if (← andM (do isAM "NilClass" (← var "value")) (do notM (← dispatch call (← var "h") "key?" [← var "key"]))).truthy then (do
      raiseCM "KeyError" (← interp [← strLit "key", ← var "text", ← strLit " not found"])
    ) else (do
      pure .nil
    )
  var "value"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_named_eq» (call : Callee) : denote call MeterReport.«__sr_format_named».body = «__sr_format_named» call := by
  simp only [MeterReport.«__sr_format_named», «__sr_format_named», denote_unfold] <;> rfl

/-- `def __sr_format_numbered(st, n)` を翻訳した Lean のコード（引数はローカル変数 `st`, `n`）。 -/
def «__sr_format_numbered» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .gt (← dispatch call (← var "st") "[]" [← lit 1]) (← lit 0)).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "numbered(", ← var "n", ← strLit ") after unnumbered(", ← dispatch call (← var "st") "[]" [← lit 1], ← strLit ")"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← dispatch call (← var "st") "[]" [← lit 1]) (← lit (-2))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "numbered(", ← var "n", ← strLit ") after named"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← var "n") (← lit 1)).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid index - ", ← var "n", ← strLit "$"])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "st") "[]=" [← lit 1, ← lit (-1)]
  let _ ← if (← binopM call .gt (← var "n") (← dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "size" [])).truthy then (do
      raiseCM "ArgumentError" (← strLit "too few arguments")
    ) else (do
      pure .nil
    )
  dispatch call (← dispatch call (← var "st") "[]" [← lit 0]) "[]" [← binopM call .sub (← var "n") (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_numbered_eq» (call : Callee) : denote call MeterReport.«__sr_format_numbered».body = «__sr_format_numbered» call := by
  simp only [MeterReport.«__sr_format_numbered», «__sr_format_numbered», denote_unfold] <;> rfl

/-- `def __sr_format_field(mark, body, flags, width)` を翻訳した Lean のコード（引数はローカル変数 `mark`, `body`, `flags`, `width`）。 -/
def «__sr_format_field» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← isAM "NilClass" (← var "width")).truthy then (do lit 0) else (do binopM call .sub (← binopM call .sub (← var "width") (← dispatch call (← var "mark") "size" [])) (← dispatch call (← var "body") "size" []))))
  let _ ← if (← binopM call .le (← var "n") (← lit 0)).truthy then (do
      returnM (← binopM call .add (← var "mark") (← var "body"))
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "flags") "[]" [← lit 1]).truthy then (do
      returnM (← dispatch call (← binopM call .add (← binopM call .add (← var "mark") (← var "body")) (← binopM call .mul (← strLit " ") (← var "n"))) "%str_new" [])
    ) else (do
      pure .nil
    )
  if (← dispatch call (← var "flags") "[]" [← lit 3]).truthy then
    dispatch call (← binopM call .add (← binopM call .add (← var "mark") (← binopM call .mul (← strLit "0") (← var "n"))) (← var "body")) "%str_new" []
  else
    dispatch call (← binopM call .add (← binopM call .add (← binopM call .mul (← strLit " ") (← var "n")) (← var "mark")) (← var "body")) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_field_eq» (call : Callee) : denote call MeterReport.«__sr_format_field».body = «__sr_format_field» call := by
  simp only [MeterReport.«__sr_format_field», «__sr_format_field», denote_unfold] <;> rfl

/-- `def __sr_format_dtoa(x, n, fixed)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`, `fixed`）。 -/
def «__sr_format_dtoa» (call : Callee) : RubyM Value := do
  let _ ← assign "quick" (← call "__sr_format_quick" [← var "x", ← var "n", ← var "fixed"])
  let _ ← if (← isAM "Array" (← var "quick")).truthy then (do
      returnM (← var "quick")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← var "x") (← floatLitM 22250738585072014 (-324))).truthy then (do
      let _ ← if (← andM (do var "fixed") (do binopM call .lt (← var "n") (← lit 300))).truthy then (do
          returnM (← arrLit [← strLit "", ← lit 0])
        ) else (do
          pure .nil
        )
      dispatch call .nil "%oom:format of a subnormal Float" []
    ) else (do
      pure .nil
    )
  let _ ← assign "places" (← (if (← binopM call .ge (← var "x") (← floatLitM 10 (-1))).truthy then (do lit 60) else (do lit 1074)))
  let _ ← assign "ds" (← dispatch call (← dispatch call (← interp [← strLit "%.", ← var "places", ← strLit "f"]) "%format" [← var "x"]) "delete" [← strLit "."])
  let _ ← assign "zeros" (← lit 0)
  let _ ← whileM (do binopM call .eq (← dispatch call (← var "ds") "[]" [← var "zeros"]) (← strLit "0")) (do
    assign "zeros" (← binopM call .add (← var "zeros") (← lit 1))
  )
  let _ ← assign "ds" (← dispatch call (← var "ds") "[]" [← var "zeros", ← binopM call .sub (← dispatch call (← var "ds") "size" []) (← var "zeros")])
  let _ ← assign "k" (← binopM call .sub (← dispatch call (← var "ds") "size" []) (← var "places"))
  let _ ← if (← var "fixed").truthy then (do
      assign "n" (← binopM call .add (← var "n") (← var "k"))
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← var "n") (← lit 0)).truthy then (do
      returnM (← arrLit [← strLit "", ← lit 0])
    ) else (do
      pure .nil
    )
  let _ ← assign "rest" (← dispatch call (← dispatch call (← var "ds") "[]" [← var "n", ← binopM call .sub (← dispatch call (← var "ds") "size" []) (← var "n")]) "to_s" [])
  let _ ← assign "ds" (← dispatch call (← var "ds") "[]" [← lit 0, ← var "n"])
  let _ ← assign "tie" (← andM (do dispatch call (← var "rest") "start_with?" [← strLit "5"]) (do binopM call .eq (← dispatch call (← var "rest") "delete" [← strLit "0"]) (← strLit "5")))
  let _ ← assign "up" (← andM (do binopM call .ne (← var "quick") (← symLit "half")) (do (if (← var "tie").truthy then (do andM (do binopM call .gt (← var "n") (← lit 0)) (do dispatch call (← dispatch call (← dispatch call (← var "ds") "[]" [← binopM call .sub (← var "n") (← lit 1)]) "to_i" []) "odd?" [])) else (do binopM call .ge (← var "rest") (← strLit "5")))))
  let _ ← if (← andM (do andM (do binopM call .eq (← var "quick") (← symLit "half")) (do binopM call .ge (← var "rest") (← strLit "5"))) (do orM (do notM (← var "tie")) (do andM (do binopM call .le (← var "k") (← lit 15)) (do binopM call .eq (← var "x") (← dispatch call (← dispatch call (← var "x") "floor" []) "to_f" []))))).truthy then (do
      returnM (← arrLit [← var "ds", ← var "k"])
    ) else (do
      pure .nil
    )
  let _ ← if (← var "up").truthy then (do
      let _ ← assign "ds" (← (if (← binopM call .eq (← var "n") (← lit 0)).truthy then (do strLit "1") else (do dispatch call (← var "ds") "succ" [])))
      if (← binopM call .gt (← dispatch call (← var "ds") "size" []) (← var "n")).truthy then
        assign "k" (← binopM call .add (← var "k") (← lit 1))
      else
        pure .nil
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← var "ds") (← strLit "")).truthy then
    arrLit [← strLit "", ← lit 0]
  else
    arrLit [← call "__sr_format_strip" [← var "ds"], ← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_dtoa_eq» (call : Callee) : denote call MeterReport.«__sr_format_dtoa».body = «__sr_format_dtoa» call := by
  simp only [MeterReport.«__sr_format_dtoa», «__sr_format_dtoa», denote_unfold] <;> rfl

/-- `def __sr_format_hex(x, sharp, prec)` を翻訳した Lean のコード（引数はローカル変数 `x`, `sharp`, `prec`）。 -/
def «__sr_format_hex» (call : Callee) : RubyM Value := do
  let _ ← assign "dot" (← orM (do var "sharp") (do andM (do notM (← isAM "NilClass" (← var "prec"))) (do binopM call .gt (← var "prec") (← lit 0))))
  let _ ← if (← binopM call .eq (← var "x") (← floatLitM 0 (-1))).truthy then (do
      returnM (← dispatch call (← binopM call .add (← binopM call .add (← binopM call .add (← strLit "0") (← (if (← var "dot").truthy then (do strLit ".") else (do strLit "")))) (← binopM call .mul (← strLit "0") (← (if (← isAM "NilClass" (← var "prec")).truthy then (do lit 0) else (do var "prec"))))) (← strLit "p+0")) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← masgnM [(.var "one"), (.var "e")] [← call "__sr_format_scale" [← var "x"]]
  let _ ← assign "m" (← dispatch call (← binopM call .mul (← var "one") (← floatLitM 45035996273704960 (-1))) "to_i" [])
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "prec"))) (do binopM call .lt (← var "prec") (← lit 14))).truthy then (do
      let _ ← assign "cut" (← (if (← binopM call .eq (← var "prec") (← lit 13)).truthy then (do lit 1) else (do binopM call .sub (← lit 52) (← binopM call .mul (← lit 4) (← var "prec")))))
      let _ ← assign "low" (← binopM call .mod (← var "m") (← dispatch call (← lit 1) "<<" [← var "cut"]))
      let _ ← assign "m" (← dispatch call (← var "m") ">>" [← var "cut"])
      let _ ← if (← orM (do binopM call .gt (← binopM call .mul (← var "low") (← lit 2)) (← dispatch call (← lit 1) "<<" [← var "cut"])) (do andM (do binopM call .eq (← binopM call .mul (← var "low") (← lit 2)) (← dispatch call (← lit 1) "<<" [← var "cut"])) (do dispatch call (← var "m") "odd?" []))).truthy then (do
          let _ ← assign "m" (← binopM call .add (← var "m") (← lit 1))
          if (← isAM "String" (← var "m")).truthy then
            assign "m" (← dispatch call (← var "m") "%str_new" [])
          else
            var "m"
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .gt (← dispatch call (← var "m") "bit_length" []) (← binopM call .sub (← lit 53) (← var "cut"))).truthy then (do
          let _ ← assign "m" (← dispatch call (← var "m") ">>" [← lit 1])
          assign "e" (← binopM call .add (← var "e") (← lit 1))
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .eq (← var "prec") (← lit 13)).truthy then (do
          assign "m" (← dispatch call (← var "m") "<<" [← lit 1])
        ) else (do
          pure .nil
        )
      assign "s" (← dispatch call (← var "m") "to_s" [← lit 16])
    ) else (do
      let _ ← assign "s" (← dispatch call (← var "m") "to_s" [← lit 16])
      let _ ← whileM (do andM (do isAM "NilClass" (← var "prec")) (do dispatch call (← var "s") "end_with?" [← strLit "0"])) (do
        assign "s" (← dispatch call (← var "s") "[]" [← lit 0, ← binopM call .sub (← dispatch call (← var "s") "size" []) (← lit 1)])
      )
      if (← isAM "NilClass" (← var "prec")).truthy then
        pure .nil
      else
        assign "s" (← dispatch call (← binopM call .add (← var "s") (← binopM call .mul (← strLit "0") (← binopM call .sub (← var "prec") (← lit 13)))) "%str_new" [])
    )
  dispatch call (← binopM call .add (← binopM call .add (← binopM call .add (← binopM call .add (← binopM call .add (← dispatch call (← var "s") "[]" [← lit 0, ← lit 1]) (← (if (← orM (do binopM call .gt (← dispatch call (← var "s") "size" []) (← lit 1)) (do var "dot")).truthy then (do strLit ".") else (do strLit "")))) (← dispatch call (← var "s") "[]" [← lit 1, ← binopM call .sub (← dispatch call (← var "s") "size" []) (← lit 1)])) (← strLit "p")) (← (if (← binopM call .lt (← var "e") (← lit 0)).truthy then (do strLit "-") else (do strLit "+")))) (← dispatch call (← dispatch call (← var "e") "abs" []) "to_s" [])) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_hex_eq» (call : Callee) : denote call MeterReport.«__sr_format_hex».body = «__sr_format_hex» call := by
  simp only [MeterReport.«__sr_format_hex», «__sr_format_hex», denote_unfold] <;> rfl

/-- `def __sr_format_narrow(value)` を翻訳した Lean のコード（引数はローカル変数 `value`）。 -/
def «__sr_format_narrow» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "value")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Float" (← var "value")).truthy then (do
      let _ ← if (← andM (do binopM call .lt (← var "value") (← floatLitM 92233720368547758080 (-1))) (do binopM call .gt (← var "value") (← neg (← floatLitM 92233720368547758090 (-1))))).truthy then (do
          pure .nil
        ) else (do
          raiseCM "RangeError" (← interp [← strLit "float ", ← call "__sr_format_float" [← strLit "g", ← var "value", ← arrLit [(.bool false), (.bool false), (.bool false), (.bool false), (.bool false)], .nil, ← lit 10], ← strLit " out of range of integer"])
        )
      assign "value" (← dispatch call (← var "value") "to_i" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do isAM "Integer" (← var "value")) (do isAM "TrueClass" (← var "value"))) (do isAM "FalseClass" (← var "value"))) (do isAM "Symbol" (← var "value"))) (do isAM "String" (← var "value"))) (do isAM "Array" (← var "value"))) (do isAM "Hash" (← var "value"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:format with an object as an int" []
    )
  let _ ← if (← isAM "Integer" (← var "value")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_format_kind" [← var "value"], ← strLit " into Integer"])
    )
  let _ ← if (← binopM call .gt (← dispatch call (← var "value") "bit_length" []) (← lit 63)).truthy then (do
      raiseCM "RangeError" (← strLit "bignum too big to convert into 'long'")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .gt (← var "value") (← lit 2147483647)) (do binopM call .lt (← var "value") (← lit (-2147483648)))).truthy then (do
      raiseCM "RangeError" (← interp [← strLit "integer ", ← var "value", ← strLit " too ", ← (if (← binopM call .lt (← var "value") (← lit 0)).truthy then (do strLit "small") else (do strLit "big")), ← strLit " to convert to 'int'"])
    ) else (do
      pure .nil
    )
  var "value"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_narrow_eq» (call : Callee) : denote call MeterReport.«__sr_format_narrow».body = «__sr_format_narrow» call := by
  simp only [MeterReport.«__sr_format_narrow», «__sr_format_narrow», denote_unfold] <;> rfl

/-- `def __sr_format_strip(ds)` を翻訳した Lean のコード（引数はローカル変数 `ds`）。 -/
def «__sr_format_strip» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← var "ds") "size" [])
  let _ ← whileM (do andM (do binopM call .gt (← var "n") (← lit 1)) (do binopM call .eq (← dispatch call (← var "ds") "[]" [← binopM call .sub (← var "n") (← lit 1)]) (← strLit "0"))) (do
    assign "n" (← binopM call .sub (← var "n") (← lit 1))
  )
  dispatch call (← var "ds") "[]" [← lit 0, ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_strip_eq» (call : Callee) : denote call MeterReport.«__sr_format_strip».body = «__sr_format_strip» call := by
  simp only [MeterReport.«__sr_format_strip», «__sr_format_strip», denote_unfold] <;> rfl

/-- `def __sr_format_quick(x, n, fixed)` を翻訳した Lean のコード（引数はローカル変数 `x`, `n`, `fixed`）。 -/
def «__sr_format_quick» (call : Callee) : RubyM Value := do
  let _ ← masgnM [(.var "one"), (.var "i")] [← call "__sr_format_scale" [← var "x"]]
  let _ ← if (← binopM call .lt (← var "i") (← lit (-1022))).truthy then (do
      assign "one" (← binopM call .div (← dispatch call (← dispatch call (← binopM call .mul (← var "one") (← floatLitM 21474836480 (-1))) "floor" []) "to_f" []) (← floatLitM 21474836480 (-1)))
    ) else (do
      pure .nil
    )
  let _ ← assign "t" (← binopM call .add (← binopM call .add (← binopM call .mul (← binopM call .sub (← var "one") (← floatLitM 15 (-1))) (← floatLitM 289529654602168 (-15))) (← floatLitM 1760912590558 (-13))) (← binopM call .mul (← var "i") (← floatLitM 301029995663981 (-15))))
  let _ ← assign "k" (← dispatch call (← var "t") "to_i" [])
  let _ ← if (← andM (do binopM call .lt (← var "t") (← floatLitM 0 (-1))) (do binopM call .ne (← var "t") (← dispatch call (← var "k") "to_f" []))).truthy then (do
      assign "k" (← binopM call .sub (← var "k") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← assign "check" (← orM (do binopM call .lt (← var "k") (← lit 0)) (do binopM call .gt (← var "k") (← lit 22)))
  let _ ← if (← andM (do notM (← var "check")) (do binopM call .lt (← var "x") (← call "__sr_format_ten" [← var "k"]))).truthy then (do
      assign "k" (← binopM call .sub (← var "k") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← assign "ilim" (← (if (← var "fixed").truthy then (do binopM call .add (← binopM call .add (← var "n") (← var "k")) (← lit 1)) else (do var "n")))
  let _ ← if (← orM (do binopM call .le (← var "ilim") (← lit 0)) (do binopM call .gt (← var "ilim") (← lit 14))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "big" (← arrLit [← floatLitM 1 16, ← floatLitM 1 32, ← floatLitM 1 64, ← floatLitM 1 128, ← floatLitM 1 256])
  let _ ← assign "d" (← var "x")
  let _ ← assign "eps" (← lit 2)
  let _ ← assign "j" (← binopM call .div (← dispatch call (← var "k") "abs" []) (← lit 16))
  let _ ← if (← binopM call .gt (← var "k") (← lit 0)).truthy then (do
      let _ ← if (← binopM call .ge (← var "j") (← lit 16)).truthy then (do
          let _ ← assign "j" (← binopM call .sub (← var "j") (← lit 16))
          let _ ← assign "d" (← binopM call .div (← var "d") (← floatLitM 1 256))
          assign "eps" (← binopM call .add (← var "eps") (← lit 1))
        ) else (do
          pure .nil
        )
      let _ ← assign "ds" (← call "__sr_format_ten" [← binopM call .mod (← var "k") (← lit 16)])
      let _ ← sendBlock call (← var "big") "each_with_index" [] (blockM ["y", "h"] ["y", "h"] (do
        if (← dispatch call (← dispatch call (← var "j") ">>" [← var "h"]) "odd?" []).truthy then
          let _ ← assign "eps" (← binopM call .add (← var "eps") (← lit 1))
          assign "ds" (← binopM call .mul (← var "ds") (← var "y"))
        else
          pure .nil
      ))
      assign "d" (← binopM call .div (← var "d") (← var "ds"))
    ) else (do
      if (← binopM call .lt (← var "k") (← lit 0)).truthy then
        let _ ← assign "d" (← binopM call .mul (← var "d") (← call "__sr_format_ten" [← binopM call .mod (← dispatch call (← var "k") "-@" []) (← lit 16)]))
        sendBlock call (← var "big") "each_with_index" [] (blockM ["y", "h"] ["y", "h"] (do
          if (← dispatch call (← dispatch call (← var "j") ">>" [← var "h"]) "odd?" []).truthy then
            let _ ← assign "eps" (← binopM call .add (← var "eps") (← lit 1))
            assign "d" (← binopM call .mul (← var "d") (← var "y"))
          else
            pure .nil
        ))
      else
        pure .nil
    )
  let _ ← if (← andM (do var "check") (do binopM call .lt (← var "d") (← floatLitM 10 (-1)))).truthy then (do
      let _ ← if (← var "fixed").truthy then (do
          assign "ilim" (← binopM call .sub (← var "ilim") (← lit 1))
        ) else (do
          pure .nil
        )
      let _ ← if (← binopM call .le (← var "ilim") (← lit 0)).truthy then (do
          returnM .nil
        ) else (do
          pure .nil
        )
      let _ ← assign "k" (← binopM call .sub (← var "k") (← lit 1))
      let _ ← assign "d" (← binopM call .mul (← var "d") (← floatLitM 100 (-1)))
      assign "eps" (← binopM call .add (← var "eps") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← assign "eps" (← binopM call .mul (← binopM call .mul (← binopM call .add (← binopM call .mul (← var "eps") (← var "d")) (← floatLitM 70 (-1))) (← floatLitM 2220446049250313 (-31))) (← call "__sr_format_ten" [← binopM call .sub (← var "ilim") (← lit 1)]))
  let _ ← assign "q" (← lit 0)
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do pure (.bool true)) (do
    let _ ← assign "digit" (← dispatch call (← var "d") "to_i" [])
    let _ ← assign "d" (← binopM call .sub (← var "d") (← dispatch call (← var "digit") "to_f" []))
    let _ ← assign "q" (← binopM call .add (← binopM call .mul (← var "q") (← lit 10)) (← var "digit"))
    let _ ← if (← orM (do binopM call .eq (← var "d") (← floatLitM 0 (-1))) (do binopM call .eq (← var "i") (← var "ilim"))).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← assign "i" (← binopM call .add (← var "i") (← lit 1))
    assign "d" (← binopM call .mul (← var "d") (← floatLitM 100 (-1)))
  )
  let _ ← if (← orM (do binopM call .gt (← var "d") (← binopM call .add (← floatLitM 5 (-1)) (← var "eps"))) (do andM (do binopM call .ge (← var "d") (← binopM call .sub (← floatLitM 5 (-1)) (← var "eps"))) (do dispatch call (← var "digit") "odd?" []))).truthy then (do
      assign "q" (← binopM call .add (← var "q") (← lit 1))
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do binopM call .ge (← var "d") (← binopM call .sub (← floatLitM 5 (-1)) (← var "eps"))) (do binopM call .le (← var "d") (← binopM call .add (← floatLitM 5 (-1)) (← var "eps")))) (do dispatch call (← var "digit") "even?" [])).truthy then (do
      returnM (← symLit "half")
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← var "q") "to_s" [])
  arrLit [← call "__sr_format_strip" [← var "s"], ← binopM call .sub (← binopM call .add (← binopM call .add (← var "k") (← lit 1)) (← dispatch call (← var "s") "size" [])) (← var "i")]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_quick_eq» (call : Callee) : denote call MeterReport.«__sr_format_quick».body = «__sr_format_quick» call := by
  simp only [MeterReport.«__sr_format_quick», «__sr_format_quick», denote_unfold] <;> rfl

/-- `def __sr_format_scale(x)` を翻訳した Lean のコード（引数はローカル変数 `x`）。 -/
def «__sr_format_scale» (call : Callee) : RubyM Value := do
  let _ ← assign "powers" (← arrLit [← arrLit [← lit 512, ← floatLitM 13407807929942597 138], ← arrLit [← lit 512, ← floatLitM 13407807929942597 138], ← arrLit [← lit 256, ← floatLitM 1157920892373162 62], ← arrLit [← lit 128, ← floatLitM 3402823669209385 23], ← arrLit [← lit 64, ← floatLitM 184467440737095516160 (-1)], ← arrLit [← lit 32, ← floatLitM 42949672960 (-1)], ← arrLit [← lit 16, ← floatLitM 655360 (-1)], ← arrLit [← lit 8, ← floatLitM 2560 (-1)], ← arrLit [← lit 4, ← floatLitM 160 (-1)], ← arrLit [← lit 2, ← floatLitM 40 (-1)], ← arrLit [← lit 1, ← floatLitM 20 (-1)]])
  let _ ← assign "e" (← lit 0)
  let _ ← sendBlock call (← var "powers") "each" [] (blockM ["k", "y"] ["k", "y"] (do
    if (← binopM call .ge (← var "x") (← var "y")).truthy then
      let _ ← assign "x" (← binopM call .div (← var "x") (← var "y"))
      assign "e" (← binopM call .add (← var "e") (← var "k"))
    else
      pure .nil
  ))
  let _ ← sendBlock call (← var "powers") "each" [] (blockM ["k", "y"] ["k", "y"] (do
    if (← andM (do binopM call .lt (← var "x") (← floatLitM 10 (-1))) (do binopM call .lt (← binopM call .mul (← var "x") (← var "y")) (← floatLitM 20 (-1)))).truthy then
      let _ ← assign "x" (← binopM call .mul (← var "x") (← var "y"))
      assign "e" (← binopM call .sub (← var "e") (← var "k"))
    else
      pure .nil
  ))
  arrLit [← var "x", ← var "e"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_scale_eq» (call : Callee) : denote call MeterReport.«__sr_format_scale».body = «__sr_format_scale» call := by
  simp only [MeterReport.«__sr_format_scale», «__sr_format_scale», denote_unfold] <;> rfl

/-- `def __sr_format_ten(k)` を翻訳した Lean のコード（引数はローカル変数 `k`）。 -/
def «__sr_format_ten» (call : Callee) : RubyM Value := do
  dispatch call (← arrLit [← floatLitM 10 (-1), ← floatLitM 1 1, ← floatLitM 1 2, ← floatLitM 1 3, ← floatLitM 1 4, ← floatLitM 1 5, ← floatLitM 1 6, ← floatLitM 1 7, ← floatLitM 1 8, ← floatLitM 1 9, ← floatLitM 1 10, ← floatLitM 1 11, ← floatLitM 1 12, ← floatLitM 1 13, ← floatLitM 1 14, ← floatLitM 1 15, ← floatLitM 1 16, ← floatLitM 1 17, ← floatLitM 1 18, ← floatLitM 1 19, ← floatLitM 1 20, ← floatLitM 1 21, ← floatLitM 1 22]) "[]" [← var "k"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_format_ten_eq» (call : Callee) : denote call MeterReport.«__sr_format_ten».body = «__sr_format_ten» call := by
  simp only [MeterReport.«__sr_format_ten», «__sr_format_ten», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Meter` の `def initialize(raw)` を翻訳した Lean のコード。 -/
def Meter.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@raw" (← var "raw")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«initialize_eq» (call : Callee) : denote call MeterReport.Meter.«initialize».body = Meter.«initialize» call := by
  simp only [MeterReport.Meter.«initialize», Meter.«initialize», denote_unfold] <;> rfl

/-- `class Meter` の `def reading()` を翻訳した Lean のコード。 -/
def Meter.«reading» (call : Callee) : RubyM Value := do
  if (← binopM call .lt (← dispatch call (← selfVal) "raw" []) (← lit 0)).truthy then
    lit 0
  else
    if (← binopM call .gt (← dispatch call (← selfVal) "raw" []) (← lit 4095)).truthy then
      lit 4095
    else
      dispatch call (← selfVal) "raw" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Meter.«reading_eq» (call : Callee) : denote call MeterReport.Meter.«reading».body = Meter.«reading» call := by
  simp only [MeterReport.Meter.«reading», Meter.«reading», denote_unfold] <;> rfl

/-- `def line(raw)` を翻訳した Lean のコード（引数はローカル変数 `raw`）。 -/
def «line» (call : Callee) : RubyM Value := do
  let _ ← assign "__sr_1" (← strLit "%#06x")
  let _ ← assign "__sr_2" (← dispatch call (← newObj call "Meter" [← var "raw"]) "reading" [])
  dispatch call (← call "__sr_format" [← var "__sr_1", ← (if (← isAM "Array" (← var "__sr_2")).truthy then (do var "__sr_2") else (do arrLit [← var "__sr_2"]))]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «line_eq» (call : Callee) : denote call MeterReport.«line».body = «line» call := by
  simp only [MeterReport.«line», «line», denote_unfold] <;> rfl

end SpinelSem.FromRuby.MeterReport.Code
