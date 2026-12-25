-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/time_last_day.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TimeLastDay

open SpinelSem

/-- `class Time__sr_v` の `def initialize(s, n, r, z, f)` -/
def Time__sr_v.«initialize» : MethodDef where
  name := "initialize"
  params := ["s", "n", "r", "z", "f"]
  body := (.seq (.ivarSet "@s" (.var "s")) (.seq (.ivarSet "@n" (.var "n")) (.seq (.ivarSet "@r" (.var "r")) (.seq (.ivarSet "@z" (.var "z")) (.ivarSet "@f" (.var "f"))))))

/-- `class Time__sr_v` の `def __sr_time_new()` -/
def Time__sr_v.«__sr_time_new» : MethodDef where
  name := "__sr_time_new"
  params := []
  body := (.seq (.ivarSet "@w" (.bool true)) .self)

/-- `class Time__sr_v` の `def __sr_time_s()` -/
def Time__sr_v.«__sr_time_s» : MethodDef where
  name := "__sr_time_s"
  params := []
  body := (.ivar "@s")

/-- `class Time__sr_v` の `def __sr_time_n()` -/
def Time__sr_v.«__sr_time_n» : MethodDef where
  name := "__sr_time_n"
  params := []
  body := (.ivar "@n")

/-- `class Time__sr_v` の `def __sr_time_r()` -/
def Time__sr_v.«__sr_time_r» : MethodDef where
  name := "__sr_time_r"
  params := []
  body := (.ivar "@r")

/-- `class Time__sr_v` の `def __sr_time_f()` -/
def Time__sr_v.«__sr_time_f» : MethodDef where
  name := "__sr_time_f"
  params := []
  body := (.ivar "@f")

/-- `class Time__sr_v` の `def __sr_time_off()` -/
def Time__sr_v.«__sr_time_off» : MethodDef where
  name := "__sr_time_off"
  params := []
  body := (.seq (.ite (.isA (.ivar "@z") "NilClass") (.ret (.call "Time__sr.here" [])) .nil) (.ite (.opCall .eq (.ivar "@z") (.sym "utc")) (.int 0) (.ivar "@z")))

/-- `class Time__sr_v` の `def __sr_time_day()` -/
def Time__sr_v.«__sr_time_day» : MethodDef where
  name := "__sr_time_day"
  params := []
  body := (.send (.opCall .add (.send .self "__sr_time_s" []) (.send .self "__sr_time_off" [])) "div" [(.int 86400)])

/-- `class Time__sr_v` の `def __sr_time_clock()` -/
def Time__sr_v.«__sr_time_clock» : MethodDef where
  name := "__sr_time_clock"
  params := []
  body := (.opCall .mod (.opCall .add (.send .self "__sr_time_s" []) (.send .self "__sr_time_off" [])) (.int 86400))

/-- `class Time__sr_v` の `def __sr_time_civil()` -/
def Time__sr_v.«__sr_time_civil» : MethodDef where
  name := "__sr_time_civil"
  params := []
  body := (.call "Time__sr.civil" [(.send .self "__sr_time_day" [])])

/-- `class Time__sr_v` の `def __sr_time_exact()` -/
def Time__sr_v.«__sr_time_exact» : MethodDef where
  name := "__sr_time_exact"
  params := []
  body := (.seq (.ite (.ivar "@r") (.send .nil "%oom:a Time with a fraction below the nanosecond" []) .nil) (.ivar "@n"))

/-- `class Time__sr_v` の `def year()` -/
def Time__sr_v.«year» : MethodDef where
  name := "year"
  params := []
  body := (.send (.send .self "__sr_time_civil" []) "[]" [(.int 0)])

/-- `class Time__sr_v` の `def month()` -/
def Time__sr_v.«month» : MethodDef where
  name := "month"
  params := []
  body := (.send (.send .self "__sr_time_civil" []) "[]" [(.int 1)])

/-- `class Time__sr_v` の `def day()` -/
def Time__sr_v.«day» : MethodDef where
  name := "day"
  params := []
  body := (.send (.send .self "__sr_time_civil" []) "[]" [(.int 2)])

/-- `class Time__sr_v` の `def hour()` -/
def Time__sr_v.«hour» : MethodDef where
  name := "hour"
  params := []
  body := (.send (.send .self "__sr_time_clock" []) "div" [(.int 3600)])

/-- `class Time__sr_v` の `def min()` -/
def Time__sr_v.«min» : MethodDef where
  name := "min"
  params := []
  body := (.opCall .mod (.send (.send .self "__sr_time_clock" []) "div" [(.int 60)]) (.int 60))

/-- `class Time__sr_v` の `def sec()` -/
def Time__sr_v.«sec» : MethodDef where
  name := "sec"
  params := []
  body := (.opCall .mod (.send .self "__sr_time_clock" []) (.int 60))

/-- `class Time__sr_v` の `def wday()` -/
def Time__sr_v.«wday» : MethodDef where
  name := "wday"
  params := []
  body := (.opCall .mod (.opCall .add (.send .self "__sr_time_day" []) (.int 4)) (.int 7))

/-- `class Time__sr_v` の `def yday()` -/
def Time__sr_v.«yday» : MethodDef where
  name := "yday"
  params := []
  body := (.opCall .add (.call "__sr_minus" [(.send .self "__sr_time_day" []), (.call "Time__sr.days" [(.send (.send .self "__sr_time_civil" []) "[]" [(.int 0)]), (.int 1), (.int 1)])]) (.int 1))

/-- `class Time__sr_v` の `def __sr_time_shift(x, sign)` -/
def Time__sr_v.«__sr_time_shift» : MethodDef where
  name := "__sr_time_shift"
  params := ["x", "sign"]
  body := (.seq (.ite (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "String")) (.raiseC "TypeError" (.interp [(.str "can't convert "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " into an exact number")])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.isA (.var "x") "Rational")) .nil (.send .nil "%oom:adding this value to a Time" [])) (.seq (.assign "a" (.call "Time__sr.split" [(.var "x")])) (.seq (.ite (.andOp (.ivar "@r") (.send (.var "a") "[]" [(.int 2)])) (.send .nil "%oom:adding two fractions below the nanosecond" []) .nil) (.seq (.ite (.opCall .gt (.var "sign") (.int 0)) (.ret (.call "Time__sr.at_parts" [(.opCall .add (.send .self "__sr_time_s" []) (.send (.var "a") "[]" [(.int 0)])), (.opCall .add (.ivar "@n") (.send (.var "a") "[]" [(.int 1)])), (.orOp (.ivar "@r") (.send (.var "a") "[]" [(.int 2)])), (.ivar "@z")])) .nil) (.seq (.assign "b" (.ite (.orOp (.send (.var "a") "[]" [(.int 2)]) (.ivar "@r")) (.int 1) (.int 0))) (.seq (.ite (.send (.var "a") "[]" [(.int 2)]) .nil (.ret (.call "Time__sr.at_parts" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "a") "[]" [(.int 0)])]), (.call "__sr_minus" [(.ivar "@n"), (.send (.var "a") "[]" [(.int 1)])]), (.ivar "@r"), (.ivar "@z")]))) (.call "Time__sr.at_parts" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "a") "[]" [(.int 0)])]), (.call "__sr_minus" [(.call "__sr_minus" [(.ivar "@n"), (.send (.var "a") "[]" [(.int 1)])]), (.var "b")]), (.bool true), (.ivar "@z")]))))))))

/-- `class Time__sr_v` の `def __sr_op_minus(x)` -/
def Time__sr_v.«__sr_op_minus» : MethodDef where
  name := "__sr_op_minus"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Time__sr_v") (.ret (.call "Time__sr.gap" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "x") "__sr_time_s" [])]), (.call "__sr_minus" [(.send .self "__sr_time_exact" []), (.send (.var "x") "__sr_time_exact" [])])])) .nil) (.send .self "__sr_time_shift" [(.var "x"), (.int (-1))]))

/-- `class Time__sr_v` の `def __sr_time_compare(x)` -/
def Time__sr_v.«__sr_time_compare» : MethodDef where
  name := "__sr_time_compare"
  params := ["x"]
  body := (.seq (.ite (.opCall .eq (.send .self "__sr_time_s" []) (.send (.var "x") "__sr_time_s" [])) .nil (.ret (.send (.send .self "__sr_time_s" []) "<=>" [(.send (.var "x") "__sr_time_s" [])]))) (.seq (.ite (.opCall .eq (.ivar "@n") (.send (.var "x") "__sr_time_n" [])) .nil (.ret (.send (.ivar "@n") "<=>" [(.send (.var "x") "__sr_time_n" [])]))) (.seq (.ite (.andOp (.notOp (.ivar "@r")) (.notOp (.send (.var "x") "__sr_time_r" []))) (.ret (.int 0)) .nil) (.seq (.ite (.send (.var "x") "__sr_time_r" []) .nil (.ret (.int 1))) (.seq (.ite (.ivar "@r") .nil (.ret (.int (-1)))) (.seq (.ite (.orOp (.send .nil "%conv" [(.str "%same"), .self, (.var "x")]) (.andOp (.notOp (.isA (.ivar "@f") "NilClass")) (.opCall .eq (.ivar "@f") (.send (.var "x") "__sr_time_f" [])))) (.ret (.int 0)) .nil) (.send .nil "%oom:comparing two fractions below the nanosecond" [])))))))

/-- `class Time__sr_v` の `def <=>(x)` -/
def Time__sr_v.«<=>» : MethodDef where
  name := "<=>"
  params := ["x"]
  body := (.ite (.isA (.var "x") "Time__sr_v") (.send .self "__sr_time_compare" [(.var "x")]) .nil)

/-- `class Time__sr_v` の `def eql?(x)` -/
def Time__sr_v.«eql?» : MethodDef where
  name := "eql?"
  params := ["x"]
  body := (.andOp (.isA (.var "x") "Time__sr_v") (.opCall .eq (.send .self "__sr_time_compare" [(.var "x")]) (.int 0)))

/-- `class Time__sr_v` の `def hash()` -/
def Time__sr_v.«hash» : MethodDef where
  name := "hash"
  params := []
  body := (.send .nil "%conv" [(.str "%hash"), (.arr [(.send .self "__sr_time_s" []), (.send .self "__sr_time_exact" [])])])

/-- `class Time__sr_v` の `def __sr_time_date()` -/
def Time__sr_v.«__sr_time_date» : MethodDef where
  name := "__sr_time_date"
  params := []
  body := (.send (.interp [(.call "__sr_text" [(.call "Time__sr.year4" [(.send .self "year" [])])]), (.str "-"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "month" [])])]), (.str "-"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "day" [])])])]) "%str_new" [])

/-- `class Time__sr_v` の `def __sr_time_time()` -/
def Time__sr_v.«__sr_time_time» : MethodDef where
  name := "__sr_time_time"
  params := []
  body := (.send (.interp [(.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "hour" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "min" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "sec" [])])])]) "%str_new" [])

/-- `class Time__sr_v` の `def __sr_op_to_s()` -/
def Time__sr_v.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := []
  body := (.send (.interp [(.call "__sr_text" [(.send .self "__sr_time_date" [])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_time" [])]), (.str " "), (.call "__sr_text" [(.ite (.opCall .eq (.ivar "@z") (.sym "utc")) (.str "UTC") (.call "Time__sr.zone" [(.send .self "__sr_time_off" []), (.int 0)]))])]) "%str_new" [])

/-- `class Time__sr_v` の `def __sr_time_fraction()` -/
def Time__sr_v.«__sr_time_fraction» : MethodDef where
  name := "__sr_time_fraction"
  params := []
  body := (.seq (.ite (.opCall .eq (.send .self "__sr_time_exact" []) (.int 0)) (.ret (.str "")) .nil) (.seq (.assign "s" (.send (.call "__sr_to_s" [(.ivar "@n")]) "%fresh" [(.str "rjust"), (.int 9), (.str "0")])) (.seq (.whileLoop (.send (.var "s") "end_with?" [(.str "0")]) (.assign "s" (.send (.var "s") "[]" [(.int 0), (.call "__sr_minus" [(.send (.var "s") "size" []), (.int 1)])]))) (.send (.interp [(.str "."), (.call "__sr_text" [(.var "s")])]) "%str_new" []))))

/-- `class Time__sr_v` の `def inspect()` -/
def Time__sr_v.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.seq (.assign "o" (.send .self "__sr_time_off" [])) (.seq (.assign "z" (.ite (.opCall .eq (.ivar "@z") (.sym "utc")) (.str "UTC") (.interp [(.call "__sr_text" [(.call "Time__sr.zone" [(.var "o"), (.int 0)])]), (.call "__sr_text" [(.ite (.opCall .eq (.opCall .mod (.var "o") (.int 60)) (.int 0)) (.str "") (.call "Time__sr.pad" [(.opCall .mod (.send (.var "o") "abs" []) (.int 60))]))])]))) (.send (.interp [(.call "__sr_text" [(.send .self "__sr_time_date" [])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_time" [])]), (.call "__sr_text" [(.send .self "__sr_time_fraction" [])]), (.str " "), (.call "__sr_text" [(.var "z")])]) "%str_new" [])))

/-- `class Time__sr_v` の `def __sr_time_ctime()` -/
def Time__sr_v.«__sr_time_ctime» : MethodDef where
  name := "__sr_time_ctime"
  params := []
  body := (.send (.interp [(.call "__sr_text" [(.send (.send (.call "Time__sr.days_of_week" []) "[]" [(.send .self "wday" [])]) "[]" [(.int 0), (.int 3)])]), (.str " "), (.call "__sr_text" [(.send (.send (.call "Time__sr.months" []) "[]" [(.call "__sr_minus" [(.send .self "month" []), (.int 1)])]) "[]" [(.int 0), (.int 3)])]), (.str " "), (.call "__sr_text" [(.send (.call "__sr_to_s" [(.send .self "day" [])]) "%fresh" [(.str "rjust"), (.int 2)])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_time" [])]), (.str " "), (.call "__sr_text" [(.call "Time__sr.year4" [(.send .self "year" [])])])]) "%str_new" [])

/-- `class Time__sr_v` の `def strftime(format)` -/
def Time__sr_v.«strftime» : MethodDef where
  name := "strftime"
  params := ["format"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "format") "NilClass") (.isA (.var "format") "Numeric")) (.isA (.var "format") "Symbol")) (.isA (.var "format") "Array")) (.isA (.var "format") "Hash")) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.call "__sr_text" [(.ite (.isA (.var "format") "NilClass") (.str "nil") (.send .nil "%conv" [(.str "%class"), (.var "format")]))]), (.str " into String")])) .nil) (.seq (.ite (.andOp (.isA (.var "format") "String") (.orOp (.send (.var "format") "ascii_only?" []) (.andOp (.opCall .eq (.send (.var "format") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "UTF-8")])) (.send (.var "format") "valid_encoding?" [])))) .nil (.send .nil "%oom:Time#strftime with a format that is not a String in UTF-8" [])) (.seq (.assign "out" (.send (.str "") "%str_new" [])) (.seq (.assign "cs" (.send (.var "format") "%fresh" [(.str "chars")])) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "%")) (.assign "i" (.send .self "__sr_time_directive" [(.var "cs"), (.opCall .add (.var "i") (.int 1)), (.var "out")])) (.seq (.send (.var "out") "<<" [(.send (.var "cs") "[]" [(.var "i")])]) (.assign "i" (.opCall .add (.var "i") (.int 1)))))) (.var "out")))))))

/-- `class Time__sr_v` の `def __sr_time_directive(cs, from, out)` -/
def Time__sr_v.«__sr_time_directive» : MethodDef where
  name := "__sr_time_directive"
  params := ["cs", "from", "out"]
  body := (.seq (.assign "i" (.var "from")) (.seq (.assign "pad" .nil) (.seq (.assign "left" (.bool false)) (.seq (.assign "mixed" (.bool false)) (.seq (.assign "up" (.bool false)) (.seq (.assign "swap" (.bool false)) (.seq (.whileLoop (.andOp (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.send (.str "-0^#_") "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])])) (.seq (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "^")) (.assign "up" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "#")) (.assign "swap" (.bool true)) .nil) (.seq (.ite (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "-")) (.assign "left" (.bool true)) .nil) (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "pad") "NilClass")) (.opCall .ne (.var "pad") (.send (.var "cs") "[]" [(.var "i")]))) (.send (.str "-0_") "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])])) (.assign "mixed" (.bool true)) .nil) (.seq (.ite (.send (.str "-0_") "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])]) (.assign "pad" (.send (.var "cs") "[]" [(.var "i")])) .nil) (.assign "i" (.opCall .add (.var "i") (.int 1))))))))) (.seq (.assign "width" (.int 0)) (.seq (.whileLoop (.andOp (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.send (.str "0123456789") "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])])) (.seq (.assign "width" (.opCall .add (.opCall .mul (.var "width") (.int 10)) (.send (.send (.var "cs") "[]" [(.var "i")]) "to_i" []))) (.seq (.ite (.opCall .gt (.var "width") (.int 1000)) (.send .nil "%oom:Time#strftime with a very large width" []) .nil) (.assign "i" (.opCall .add (.var "i") (.int 1)))))) (.seq (.assign "colons" (.int 0)) (.seq (.whileLoop (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str ":")) (.seq (.assign "colons" (.opCall .add (.var "colons") (.int 1))) (.assign "i" (.opCall .add (.var "i") (.int 1))))) (.seq (.ite (.orOp (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "E")) (.opCall .eq (.send (.var "cs") "[]" [(.var "i")]) (.str "O"))) (.seq (.assign "i" (.opCall .add (.var "i") (.int 1))) (.ite (.andOp (.opCall .lt (.var "i") (.send (.var "cs") "size" [])) (.send (.ite (.opCall .eq (.send (.var "cs") "[]" [(.call "__sr_minus" [(.var "i"), (.int 1)])]) (.str "E")) (.str "cCxXyY") (.str "deHkIlmMSuUVwWy")) "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])])) .nil (.send .nil "%oom:Time#strftime with this E or O" []))) .nil) (.seq (.ite (.andOp (.opCall .ge (.var "i") (.send (.var "cs") "size" [])) (.orOp (.opCall .eq (.var "colons") (.int 0)) (.opCall .gt (.var "colons") (.int 3)))) (.send .nil "%oom:Time#strftime with a format that ends in the middle of a directive" []) .nil) (.seq (.ite (.orOp (.opCall .ge (.var "i") (.send (.var "cs") "size" [])) (.andOp (.opCall .gt (.var "colons") (.int 0)) (.orOp (.opCall .ne (.send (.var "cs") "[]" [(.var "i")]) (.str "z")) (.opCall .gt (.var "colons") (.int 3))))) (.ret (.send .self "__sr_time_verbatim" [(.var "cs"), (.call "__sr_minus" [(.var "from"), (.int 1)]), (.var "i"), (.var "out")])) .nil) (.seq (.ite (.send (.str "YmdHMSekIljyCuwUWVGgsLNzZAaBbhpP%ntFTXRrDxcv") "include?" [(.interp [(.call "__sr_text" [(.send (.var "cs") "[]" [(.var "i")])])])]) .nil (.ret (.send .self "__sr_time_verbatim" [(.var "cs"), (.call "__sr_minus" [(.var "from"), (.int 1)]), (.var "i"), (.var "out")]))) (.seq (.ite (.orOp (.andOp (.opCall .gt (.var "width") (.int 0)) (.opCall .gt (.var "colons") (.int 0))) (.andOp (.var "mixed") (.opCall .ne (.send (.var "cs") "[]" [(.var "i")]) (.str "z")))) (.send .nil "%oom:Time#strftime with these flags" []) .nil) (.seq (.send (.var "out") "<<" [(.send .self "__sr_time_field" [(.send (.var "cs") "[]" [(.var "i")]), (.ite (.var "left") (.str "-") (.var "pad")), (.var "pad"), (.var "width"), (.var "up"), (.var "swap"), (.var "colons")])]) (.opCall .add (.var "i") (.int 1)))))))))))))))))))

/-- `class Time__sr_v` の `def __sr_time_verbatim(cs, first, last, out)` -/
def Time__sr_v.«__sr_time_verbatim» : MethodDef where
  name := "__sr_time_verbatim"
  params := ["cs", "first", "last", "out"]
  body := (.seq (.assign "i" (.var "first")) (.seq (.whileLoop (.andOp (.opCall .le (.var "i") (.var "last")) (.opCall .lt (.var "i") (.send (.var "cs") "size" []))) (.seq (.send (.var "out") "<<" [(.send (.var "cs") "[]" [(.var "i")])]) (.assign "i" (.opCall .add (.var "i") (.int 1))))) (.opCall .add (.var "last") (.int 1))))

/-- `class Time__sr_v` の `def __sr_time_number(x, size, fill, pad, width)` -/
def Time__sr_v.«__sr_time_number» : MethodDef where
  name := "__sr_time_number"
  params := ["x", "size", "fill", "pad", "width"]
  body := (.seq (.ite (.andOp (.andOp (.andOp (.opCall .gt (.var "width") (.int 0)) (.opCall .lt (.var "width") (.var "size"))) (.opCall .lt (.var "size") (.int 4))) (.opCall .lt (.send (.call "__sr_to_s" [(.var "x")]) "size" []) (.var "size"))) (.send .nil "%oom:Time#strftime with a width smaller than the directive" []) .nil) (.seq (.ite (.opCall .eq (.var "pad") (.str "-")) (.ret (.call "__sr_to_s" [(.var "x")])) .nil) (.seq (.assign "w" (.ite (.opCall .gt (.var "width") (.int 0)) (.var "width") (.var "size"))) (.seq (.ite (.orOp (.opCall .eq (.var "pad") (.str "_")) (.andOp (.isA (.var "pad") "NilClass") (.opCall .eq (.var "fill") (.str " ")))) (.ret (.send (.call "__sr_to_s" [(.var "x")]) "%fresh" [(.str "rjust"), (.var "w")])) .nil) (.ite (.opCall .lt (.var "x") (.int 0)) (.send (.interp [(.str "-"), (.call "__sr_text" [(.send (.call "__sr_to_s" [(.send (.var "x") "-@" [])]) "%fresh" [(.str "rjust"), (.call "__sr_minus" [(.var "w"), (.int 1)]), (.str "0")])])]) "%str_new" []) (.send (.call "__sr_to_s" [(.var "x")]) "%fresh" [(.str "rjust"), (.var "w"), (.str "0")]))))))

/-- `class Time__sr_v` の `def __sr_time_text(s, pad, width, up)` -/
def Time__sr_v.«__sr_time_text» : MethodDef where
  name := "__sr_time_text"
  params := ["s", "pad", "width", "up"]
  body := (.seq (.assign "t" (.ite (.var "up") (.send (.var "s") "upcase" []) (.var "s"))) (.ite (.opCall .eq (.var "pad") (.str "-")) (.var "t") (.send (.var "t") "%fresh" [(.str "rjust"), (.var "width"), (.ite (.opCall .eq (.var "pad") (.str "0")) (.str "0") (.str " "))])))

/-- `class Time__sr_v` の `def __sr_time_hour12()` -/
def Time__sr_v.«__sr_time_hour12» : MethodDef where
  name := "__sr_time_hour12"
  params := []
  body := (.opCall .add (.opCall .mod (.opCall .add (.send .self "hour" []) (.int 11)) (.int 12)) (.int 1))

/-- `class Time__sr_v` の `def __sr_time_half()` -/
def Time__sr_v.«__sr_time_half» : MethodDef where
  name := "__sr_time_half"
  params := []
  body := (.ite (.opCall .lt (.send .self "hour" []) (.int 12)) (.str "AM") (.str "PM"))

/-- `class Time__sr_v` の `def __sr_time_day_month()` -/
def Time__sr_v.«__sr_time_day_month» : MethodDef where
  name := "__sr_time_day_month"
  params := []
  body := (.send (.interp [(.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "month" [])])]), (.str "/"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "day" [])])]), (.str "/"), (.call "__sr_text" [(.call "Time__sr.pad" [(.opCall .mod (.send .self "year" []) (.int 100))])])]) "%str_new" [])

/-- `class Time__sr_v` の `def __sr_time_iso()` -/
def Time__sr_v.«__sr_time_iso» : MethodDef where
  name := "__sr_time_iso"
  params := []
  body := (.seq (.assign "d" (.opCall .add (.call "__sr_minus" [(.send .self "__sr_time_day" []), (.opCall .mod (.opCall .add (.send .self "wday" []) (.int 6)) (.int 7))]) (.int 3))) (.seq (.assign "y" (.send (.call "Time__sr.civil" [(.var "d")]) "[]" [(.int 0)])) (.arr [(.var "y"), (.opCall .add (.send (.call "__sr_minus" [(.var "d"), (.call "Time__sr.days" [(.var "y"), (.int 1), (.int 1)])]) "div" [(.int 7)]) (.int 1))])))

/-- `class Time__sr_v` の `def __sr_time_field(c, pad, last, width, up, swap, colons)` -/
def Time__sr_v.«__sr_time_field» : MethodDef where
  name := "__sr_time_field"
  params := ["c", "pad", "last", "width", "up", "swap", "colons"]
  body := (.seq (.ite (.opCall .eq (.var "c") (.str "Y")) (.ret (.send .self "__sr_time_number" [(.send .self "year" []), (.ite (.opCall .lt (.send .self "year" []) (.int 0)) (.int 5) (.int 4)), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "m")) (.ret (.send .self "__sr_time_number" [(.send .self "month" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "d")) (.ret (.send .self "__sr_time_number" [(.send .self "day" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "H")) (.ret (.send .self "__sr_time_number" [(.send .self "hour" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "M")) (.ret (.send .self "__sr_time_number" [(.send .self "min" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "S")) (.ret (.send .self "__sr_time_number" [(.send .self "sec" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "e")) (.ret (.send .self "__sr_time_number" [(.send .self "day" []), (.int 2), (.str " "), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "k")) (.ret (.send .self "__sr_time_number" [(.send .self "hour" []), (.int 2), (.str " "), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "I")) (.ret (.send .self "__sr_time_number" [(.send .self "__sr_time_hour12" []), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "l")) (.ret (.send .self "__sr_time_number" [(.send .self "__sr_time_hour12" []), (.int 2), (.str " "), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "j")) (.ret (.send .self "__sr_time_number" [(.send .self "yday" []), (.int 3), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "y")) (.ret (.send .self "__sr_time_number" [(.opCall .mod (.send .self "year" []) (.int 100)), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "C")) (.ret (.send .self "__sr_time_number" [(.send (.send .self "year" []) "div" [(.int 100)]), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "u")) (.ret (.send .self "__sr_time_number" [(.ite (.opCall .eq (.send .self "wday" []) (.int 0)) (.int 7) (.send .self "wday" [])), (.int 1), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "w")) (.ret (.send .self "__sr_time_number" [(.send .self "wday" []), (.int 1), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "U")) (.ret (.send .self "__sr_time_number" [(.send (.call "__sr_minus" [(.opCall .add (.send .self "yday" []) (.int 6)), (.send .self "wday" [])]) "div" [(.int 7)]), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "W")) (.ret (.send .self "__sr_time_number" [(.send (.call "__sr_minus" [(.opCall .add (.send .self "yday" []) (.int 6)), (.opCall .mod (.opCall .add (.send .self "wday" []) (.int 6)) (.int 7))]) "div" [(.int 7)]), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "V")) (.ret (.send .self "__sr_time_number" [(.send (.send .self "__sr_time_iso" []) "[]" [(.int 1)]), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "G")) (.ret (.send .self "__sr_time_number" [(.send (.send .self "__sr_time_iso" []) "[]" [(.int 0)]), (.ite (.opCall .lt (.send (.send .self "__sr_time_iso" []) "[]" [(.int 0)]) (.int 0)) (.int 5) (.int 4)), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "g")) (.ret (.send .self "__sr_time_number" [(.opCall .mod (.send (.send .self "__sr_time_iso" []) "[]" [(.int 0)]) (.int 100)), (.int 2), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "s")) (.ret (.send .self "__sr_time_number" [(.send .self "__sr_time_s" []), (.int 1), (.str "0"), (.var "pad"), (.var "width")])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "L")) (.ret (.send .self "__sr_time_digits" [(.ite (.opCall .gt (.var "width") (.int 0)) (.var "width") (.int 3))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "N")) (.ret (.send .self "__sr_time_digits" [(.ite (.opCall .gt (.var "width") (.int 0)) (.var "width") (.int 9))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "z")) (.ret (.call "Time__sr.zone_field" [(.send .self "__sr_time_off" []), (.andOp (.opCall .eq (.var "pad") (.str "-")) (.opCall .eq (.ivar "@z") (.sym "utc"))), (.var "colons"), (.var "last"), (.var "width")])) .nil) (.seq (.ite (.andOp (.opCall .eq (.var "c") (.str "Z")) (.opCall .eq (.ivar "@z") (.sym "utc"))) (.ret (.send .self "__sr_time_text" [(.ite (.var "swap") (.str "utc") (.str "UTC")), (.var "pad"), (.var "width"), (.andOp (.var "up") (.notOp (.var "swap")))])) .nil) (.seq (.ite (.andOp (.opCall .eq (.var "c") (.str "Z")) (.isA (.ivar "@z") "NilClass")) (.send .nil "%oom:the name of the local time zone" []) .nil) (.seq (.ite (.andOp (.opCall .eq (.var "c") (.str "Z")) (.opCall .gt (.var "width") (.int 0))) (.send .nil "%oom:Time#strftime with a width for the name of no time zone" []) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "Z")) (.ret (.str "")) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "A")) (.ret (.send .self "__sr_time_text" [(.send (.call "Time__sr.days_of_week" []) "[]" [(.send .self "wday" [])]), (.var "pad"), (.var "width"), (.orOp (.var "up") (.var "swap"))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "a")) (.ret (.send .self "__sr_time_text" [(.send (.send (.call "Time__sr.days_of_week" []) "[]" [(.send .self "wday" [])]) "[]" [(.int 0), (.int 3)]), (.var "pad"), (.var "width"), (.orOp (.var "up") (.var "swap"))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "B")) (.ret (.send .self "__sr_time_text" [(.send (.call "Time__sr.months" []) "[]" [(.call "__sr_minus" [(.send .self "month" []), (.int 1)])]), (.var "pad"), (.var "width"), (.orOp (.var "up") (.var "swap"))])) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "c") (.str "b")) (.opCall .eq (.var "c") (.str "h"))) (.ret (.send .self "__sr_time_text" [(.send (.send (.call "Time__sr.months" []) "[]" [(.call "__sr_minus" [(.send .self "month" []), (.int 1)])]) "[]" [(.int 0), (.int 3)]), (.var "pad"), (.var "width"), (.orOp (.var "up") (.var "swap"))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "p")) (.ret (.send .self "__sr_time_text" [(.ite (.var "swap") (.send (.send .self "__sr_time_half" []) "downcase" []) (.send .self "__sr_time_half" [])), (.var "pad"), (.var "width"), (.andOp (.var "up") (.notOp (.var "swap")))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "P")) (.ret (.send .self "__sr_time_text" [(.send (.send .self "__sr_time_half" []) "%fresh" [(.str "downcase")]), (.var "pad"), (.var "width"), (.orOp (.var "up") (.var "swap"))])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "%")) (.ret (.send .self "__sr_time_text" [(.str "%"), (.var "pad"), (.var "width"), (.bool false)])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "n")) (.ret (.send .self "__sr_time_text" [(.str "\n"), (.var "pad"), (.var "width"), (.bool false)])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "t")) (.ret (.send .self "__sr_time_text" [(.str "\t"), (.var "pad"), (.var "width"), (.bool false)])) .nil) (.send .self "__sr_time_whole" [(.send .self "__sr_time_joined" [(.var "c")]), (.var "last"), (.var "width"), (.var "up")]))))))))))))))))))))))))))))))))))))))

/-- `class Time__sr_v` の `def __sr_time_whole(s, pad, width, up)` -/
def Time__sr_v.«__sr_time_whole» : MethodDef where
  name := "__sr_time_whole"
  params := ["s", "pad", "width", "up"]
  body := (.send (.ite (.var "up") (.send (.var "s") "upcase" []) (.var "s")) "%fresh" [(.str "rjust"), (.var "width"), (.ite (.opCall .eq (.var "pad") (.str "0")) (.str "0") (.str " "))])

/-- `class Time__sr_v` の `def __sr_time_joined(c)` -/
def Time__sr_v.«__sr_time_joined» : MethodDef where
  name := "__sr_time_joined"
  params := ["c"]
  body := (.seq (.ite (.opCall .eq (.var "c") (.str "F")) (.ret (.send .self "__sr_time_date" [])) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "c") (.str "T")) (.opCall .eq (.var "c") (.str "X"))) (.ret (.send .self "__sr_time_time" [])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "R")) (.ret (.send (.interp [(.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "hour" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "min" [])])])]) "%str_new" [])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "r")) (.ret (.send (.interp [(.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "__sr_time_hour12" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "min" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "sec" [])])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_half" [])])]) "%str_new" [])) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "c") (.str "D")) (.opCall .eq (.var "c") (.str "x"))) (.ret (.send .self "__sr_time_day_month" [])) .nil) (.seq (.ite (.opCall .eq (.var "c") (.str "c")) (.ret (.send .self "__sr_time_ctime" [])) .nil) (.send (.interp [(.call "__sr_text" [(.send (.call "__sr_to_s" [(.send .self "day" [])]) "%fresh" [(.str "rjust"), (.int 2)])]), (.str "-"), (.call "__sr_text" [(.send (.send (.send (.call "Time__sr.months" []) "[]" [(.call "__sr_minus" [(.send .self "month" []), (.int 1)])]) "[]" [(.int 0), (.int 3)]) "%fresh" [(.str "upcase")])]), (.str "-"), (.call "__sr_text" [(.send .self "__sr_time_number" [(.send .self "year" []), (.int 4), (.str "0"), .nil, (.int 0)])])]) "%str_new" [])))))))

/-- `class Time__sr_v` の `def __sr_time_digits(width)` -/
def Time__sr_v.«__sr_time_digits» : MethodDef where
  name := "__sr_time_digits"
  params := ["width"]
  body := (.seq (.ite (.opCall .gt (.var "width") (.int 9)) (.send .self "__sr_time_exact" []) .nil) (.send (.send (.send (.call "__sr_to_s" [(.ivar "@n")]) "rjust" [(.int 9), (.str "0")]) "ljust" [(.var "width"), (.str "0")]) "[]" [(.int 0), (.var "width")]))

/-- `class Time__sr_v` -/
def «Time__sr_v» : ClassDef where
  name := "Time__sr_v"
  members := [.defn Time__sr_v.«initialize», .defn Time__sr_v.«__sr_time_new», .defn Time__sr_v.«__sr_time_s», .defn Time__sr_v.«__sr_time_n», .defn Time__sr_v.«__sr_time_r», .defn Time__sr_v.«__sr_time_f», .defn Time__sr_v.«__sr_time_off», .defn Time__sr_v.«__sr_time_day», .defn Time__sr_v.«__sr_time_clock», .defn Time__sr_v.«__sr_time_civil», .defn Time__sr_v.«__sr_time_exact», .defn Time__sr_v.«year», .defn Time__sr_v.«month», .defn Time__sr_v.«day», .defn Time__sr_v.«hour», .defn Time__sr_v.«min», .defn Time__sr_v.«sec», .defn Time__sr_v.«wday», .defn Time__sr_v.«yday», .defn Time__sr_v.«__sr_time_shift», .defn Time__sr_v.«__sr_op_minus», .defn Time__sr_v.«__sr_time_compare», .defn Time__sr_v.«<=>», .defn Time__sr_v.«eql?», .defn Time__sr_v.«hash», .defn Time__sr_v.«__sr_time_date», .defn Time__sr_v.«__sr_time_time», .defn Time__sr_v.«__sr_op_to_s», .defn Time__sr_v.«__sr_time_fraction», .defn Time__sr_v.«inspect», .defn Time__sr_v.«__sr_time_ctime», .defn Time__sr_v.«strftime», .defn Time__sr_v.«__sr_time_directive», .defn Time__sr_v.«__sr_time_verbatim», .defn Time__sr_v.«__sr_time_number», .defn Time__sr_v.«__sr_time_text», .defn Time__sr_v.«__sr_time_hour12», .defn Time__sr_v.«__sr_time_half», .defn Time__sr_v.«__sr_time_day_month», .defn Time__sr_v.«__sr_time_iso», .defn Time__sr_v.«__sr_time_field», .defn Time__sr_v.«__sr_time_whole», .defn Time__sr_v.«__sr_time_joined», .defn Time__sr_v.«__sr_time_digits», .writer "%frozen"]
  includes := ["Comparable"]

/-- `def __sr_text(r)` -/
def «__sr_text» : MethodDef where
  name := "__sr_text"
  params := ["r"]
  body := (.seq (.ite (.isA (.var "r") "Time__sr_v") .nil (.ret (.var "r"))) (.seq (.assign "s" (.send (.var "r") "__sr_op_to_s" [])) (.ite (.isA (.var "s") "String") (.var "s") (.send .nil "%oom:a to_s that does not return a String" []))))

/-- `def __sr_to_s(r)` -/
def «__sr_to_s» : MethodDef where
  name := "__sr_to_s"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Time__sr_v") (.send (.var "r") "__sr_op_to_s" []) (.send (.var "r") "to_s" []))

/-- `def __sr_minus(r, a)` -/
def «__sr_minus» : MethodDef where
  name := "__sr_minus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Time__sr_v") (.send (.var "r") "__sr_op_minus" [(.var "a")]) (.opCall .sub (.var "r") (.var "a")))

/-- `module Time__sr` の `def self.months()` -/
def Time__sr.«self.months» : MethodDef where
  name := "months"
  params := []
  body := (.arr [(.str "January"), (.str "February"), (.str "March"), (.str "April"), (.str "May"), (.str "June"), (.str "July"), (.str "August"), (.str "September"), (.str "October"), (.str "November"), (.str "December")])

/-- `module Time__sr` の `def self.days_of_week()` -/
def Time__sr.«self.days_of_week» : MethodDef where
  name := "days_of_week"
  params := []
  body := (.arr [(.str "Sunday"), (.str "Monday"), (.str "Tuesday"), (.str "Wednesday"), (.str "Thursday"), (.str "Friday"), (.str "Saturday")])

/-- `module Time__sr` の `def self.here()` -/
def Time__sr.«self.here» : MethodDef where
  name := "here"
  params := []
  body := (.send .nil "%oom:a Time in the local time zone" [])

/-- `module Time__sr` の `def self.pad(x)` -/
def Time__sr.«self.pad» : MethodDef where
  name := "pad"
  params := ["x"]
  body := (.send (.call "__sr_to_s" [(.var "x")]) "%fresh" [(.str "rjust"), (.int 2), (.str "0")])

/-- `module Time__sr` の `def self.year4(y)` -/
def Time__sr.«self.year4» : MethodDef where
  name := "year4"
  params := ["y"]
  body := (.ite (.opCall .lt (.var "y") (.int 0)) (.send (.interp [(.str "-"), (.call "__sr_text" [(.send (.call "__sr_to_s" [(.send (.var "y") "-@" [])]) "%fresh" [(.str "rjust"), (.int 4), (.str "0")])])]) "%str_new" []) (.send (.call "__sr_to_s" [(.var "y")]) "%fresh" [(.str "rjust"), (.int 4), (.str "0")]))

/-- `module Time__sr` の `def self.civil(day)` -/
def Time__sr.«self.civil» : MethodDef where
  name := "civil"
  params := ["day"]
  body := (.seq (.assign "z" (.opCall .add (.var "day") (.int 719468))) (.seq (.assign "era" (.send (.var "z") "div" [(.int 146097)])) (.seq (.assign "d" (.opCall .mod (.var "z") (.int 146097))) (.seq (.assign "y" (.send (.call "__sr_minus" [(.opCall .add (.call "__sr_minus" [(.var "d"), (.send (.var "d") "div" [(.int 1460)])]) (.send (.var "d") "div" [(.int 36524)])), (.send (.var "d") "div" [(.int 146096)])]) "div" [(.int 365)])) (.seq (.assign "n" (.call "__sr_minus" [(.var "d"), (.call "__sr_minus" [(.opCall .add (.opCall .mul (.int 365) (.var "y")) (.send (.var "y") "div" [(.int 4)])), (.send (.var "y") "div" [(.int 100)])])])) (.seq (.assign "m" (.send (.opCall .add (.opCall .mul (.int 5) (.var "n")) (.int 2)) "div" [(.int 153)])) (.seq (.assign "mon" (.ite (.opCall .lt (.var "m") (.int 10)) (.opCall .add (.var "m") (.int 3)) (.call "__sr_minus" [(.var "m"), (.int 9)]))) (.arr [(.opCall .add (.opCall .add (.var "y") (.opCall .mul (.var "era") (.int 400))) (.ite (.opCall .le (.var "mon") (.int 2)) (.int 1) (.int 0))), (.var "mon"), (.opCall .add (.call "__sr_minus" [(.var "n"), (.send (.opCall .add (.opCall .mul (.int 153) (.var "m")) (.int 2)) "div" [(.int 5)])]) (.int 1))]))))))))

/-- `module Time__sr` の `def self.days(year, mon, day)` -/
def Time__sr.«self.days» : MethodDef where
  name := "days"
  params := ["year", "mon", "day"]
  body := (.seq (.assign "y" (.ite (.opCall .le (.var "mon") (.int 2)) (.call "__sr_minus" [(.var "year"), (.int 1)]) (.var "year"))) (.seq (.assign "e" (.opCall .mod (.var "y") (.int 400))) (.seq (.assign "n" (.call "__sr_minus" [(.opCall .add (.send (.opCall .add (.opCall .mul (.int 153) (.ite (.opCall .gt (.var "mon") (.int 2)) (.call "__sr_minus" [(.var "mon"), (.int 3)]) (.opCall .add (.var "mon") (.int 9)))) (.int 2)) "div" [(.int 5)]) (.var "day")), (.int 1)])) (.call "__sr_minus" [(.opCall .add (.call "__sr_minus" [(.opCall .add (.opCall .add (.opCall .mul (.send (.var "y") "div" [(.int 400)]) (.int 146097)) (.opCall .mul (.var "e") (.int 365))) (.send (.var "e") "div" [(.int 4)])), (.send (.var "e") "div" [(.int 100)])]) (.var "n")), (.int 719468)]))))

/-- `module Time__sr` の `def self.zone(off, colons)` -/
def Time__sr.«self.zone» : MethodDef where
  name := "zone"
  params := ["off", "colons"]
  body := (.seq (.assign "a" (.send (.var "off") "abs" [])) (.send (.interp [(.call "__sr_text" [(.ite (.opCall .lt (.var "off") (.int 0)) (.str "-") (.str "+"))]), (.call "__sr_text" [(.call "Time__sr.pad" [(.send (.var "a") "div" [(.int 3600)])])]), (.call "__sr_text" [(.ite (.opCall .eq (.var "colons") (.int 0)) (.str "") (.str ":"))]), (.call "__sr_text" [(.call "Time__sr.pad" [(.opCall .mod (.send (.var "a") "div" [(.int 60)]) (.int 60))])])]) "%str_new" []))

/-- `module Time__sr` の `def self.zone_field(off, minus, colons, pad, width)` -/
def Time__sr.«self.zone_field» : MethodDef where
  name := "zone_field"
  params := ["off", "minus", "colons", "pad", "width"]
  body := (.seq (.assign "a" (.send (.var "off") "abs" [])) (.seq (.assign "sign" (.ite (.orOp (.opCall .lt (.var "off") (.int 0)) (.var "minus")) (.str "-") (.str "+"))) (.seq (.assign "m" (.call "Time__sr.pad" [(.opCall .mod (.send (.var "a") "div" [(.int 60)]) (.int 60))])) (.seq (.assign "s" (.call "Time__sr.pad" [(.opCall .mod (.var "a") (.int 60))])) (.seq (.ite (.opCall .eq (.var "colons") (.int 0)) (.assign "rest" (.var "m")) .nil) (.seq (.ite (.opCall .eq (.var "colons") (.int 1)) (.assign "rest" (.send (.interp [(.str ":"), (.call "__sr_text" [(.var "m")])]) "%str_new" [])) .nil) (.seq (.ite (.opCall .eq (.var "colons") (.int 2)) (.assign "rest" (.send (.interp [(.str ":"), (.call "__sr_text" [(.var "m")]), (.str ":"), (.call "__sr_text" [(.var "s")])]) "%str_new" [])) .nil) (.seq (.ite (.opCall .eq (.var "colons") (.int 3)) (.assign "rest" (.ite (.opCall .gt (.opCall .mod (.var "a") (.int 60)) (.int 0)) (.interp [(.str ":"), (.call "__sr_text" [(.var "m")]), (.str ":"), (.call "__sr_text" [(.var "s")])]) (.ite (.opCall .gt (.opCall .mod (.var "a") (.int 3600)) (.int 0)) (.interp [(.str ":"), (.call "__sr_text" [(.var "m")])]) (.str "")))) .nil) (.seq (.assign "w" (.call "__sr_minus" [(.call "__sr_minus" [(.var "width"), (.send (.var "rest") "size" [])]), (.int 1)])) (.seq (.assign "h" (.call "__sr_to_s" [(.send (.var "a") "div" [(.int 3600)])])) (.seq (.ite (.opCall .eq (.var "pad") (.str "_")) .nil (.ret (.send (.interp [(.call "__sr_text" [(.var "sign")]), (.call "__sr_text" [(.send (.var "h") "%fresh" [(.str "rjust"), (.ite (.opCall .gt (.var "w") (.int 2)) (.var "w") (.int 2)), (.str "0")])]), (.call "__sr_text" [(.var "rest")])]) "%str_new" []))) (.opCall .add (.send (.interp [(.call "__sr_text" [(.var "sign")]), (.call "__sr_text" [(.var "h")])]) "rjust" [(.ite (.opCall .gt (.var "w") (.int 2)) (.opCall .add (.var "w") (.int 1)) (.int 3))]) (.var "rest")))))))))))))

/-- `module Time__sr` の `def self.float(s, n)` -/
def Time__sr.«self.float» : MethodDef where
  name := "float"
  params := ["s", "n"]
  body := (.seq (.ite (.opCall .lt (.send (.var "s") "abs" []) (.int 4611686018)) .nil (.send .nil "%oom:the Float of a Time this far from 1970" [])) (.opCall .div (.opCall .add (.opCall .mul (.var "s") (.int 1000000000)) (.var "n")) (.float 10000000000 (-1))))

/-- `module Time__sr` の `def self.gap(s, n)` -/
def Time__sr.«self.gap» : MethodDef where
  name := "gap"
  params := ["s", "n"]
  body := (.call "Time__sr.float" [(.var "s"), (.var "n")])

/-- `module Time__sr` の `def self.at_parts(s, n, r, z)` -/
def Time__sr.«self.at_parts» : MethodDef where
  name := "at_parts"
  params := ["s", "n", "r", "z"]
  body := (.seq (.ite (.opCall .le (.send (.var "s") "abs" []) (.int 4611686018427387904)) .nil (.send .nil "%oom:a Time this far from 1970" [])) (.new "Time__sr_v" [(.opCall .add (.var "s") (.send (.var "n") "div" [(.int 1000000000)])), (.opCall .mod (.var "n") (.int 1000000000)), (.var "r"), (.var "z"), .nil]))

/-- `module Time__sr` の `def self.split(x)` -/
def Time__sr.«self.split» : MethodDef where
  name := "split"
  params := ["x"]
  body := (.seq (.ite (.ite (.isA (.var "x") "Float") (.notOp (.opCall .ge (.send (.var "x") "abs" []) (.float 10 14))) (.ite (.isA (.var "x") "Rational") (.opCall .lt (.send (.send (.send (.var "x") "numerator" []) "div" [(.send (.var "x") "denominator" [])]) "abs" []) (.int 1000000000000000)) (.opCall .le (.send (.var "x") "abs" []) (.int 4611686018427387904)))) .nil (.send .nil "%oom:a Time this far from 1970" [])) (.seq (.ite (.isA (.var "x") "Integer") (.ret (.arr [(.var "x"), (.int 0), (.bool false)])) .nil) (.seq (.ite (.isA (.var "x") "Float") (.ret (.call "Time__sr.split_float" [(.var "x")])) .nil) (.seq (.assign "n" (.opCall .mod (.send (.var "x") "numerator" []) (.send (.var "x") "denominator" []))) (.seq (.ite (.opCall .gt (.send (.var "x") "denominator" []) (.int 1000000000)) (.send .nil "%oom:a Rational with a large denominator as a Time" []) .nil) (.arr [(.send (.send (.var "x") "numerator" []) "div" [(.send (.var "x") "denominator" [])]), (.send (.opCall .mul (.var "n") (.int 1000000000)) "div" [(.send (.var "x") "denominator" [])]), (.opCall .gt (.opCall .mod (.opCall .mul (.var "n") (.int 1000000000)) (.send (.var "x") "denominator" [])) (.int 0))]))))))

/-- `module Time__sr` の `def self.split_float(x)` -/
def Time__sr.«self.split_float» : MethodDef where
  name := "split_float"
  params := ["x"]
  body := (.seq (.ite (.send (.var "x") "nan?" []) (.raiseC "FloatDomainError" (.str "NaN")) .nil) (.seq (.assign "a" (.send (.var "x") "abs" [])) (.seq (.assign "s" (.send (.var "a") "floor" [])) (.seq (.assign "m" (.opCall .mul (.call "__sr_minus" [(.var "a"), (.var "s")]) (.float 90071992547409920 (-1)))) (.seq (.assign "k" (.send (.var "m") "floor" [])) (.seq (.assign "h" (.opCall .mul (.send (.var "k") "div" [(.int 134217728)]) (.int 1000000000))) (.seq (.assign "low" (.opCall .add (.opCall .add (.opCall .mul (.opCall .mod (.var "h") (.int 67108864)) (.int 134217728)) (.opCall .mul (.opCall .mod (.var "k") (.int 134217728)) (.int 1000000000))) (.send (.opCall .mul (.call "__sr_minus" [(.var "m"), (.var "k")]) (.int 1000000000)) "floor" []))) (.seq (.assign "n" (.opCall .add (.send (.var "h") "div" [(.int 67108864)]) (.send (.var "low") "div" [(.int 9007199254740992)]))) (.seq (.assign "r" (.orOp (.opCall .gt (.opCall .mod (.var "low") (.int 9007199254740992)) (.int 0)) (.opCall .gt (.var "m") (.var "k")))) (.seq (.ite (.opCall .ge (.var "x") (.int 0)) (.ret (.arr [(.var "s"), (.var "n"), (.var "r")])) .nil) (.seq (.ite (.var "r") (.assign "n" (.opCall .add (.var "n") (.int 1))) .nil) (.ite (.opCall .eq (.var "n") (.int 0)) (.arr [(.send (.var "s") "-@" []), (.int 0), (.var "r")]) (.arr [(.call "__sr_minus" [(.send (.var "s") "-@" []), (.int 1)]), (.opCall .sub (.int 1000000000) (.var "n")), (.var "r")])))))))))))))

/-- `module Time__sr` の `def self.shift(z)` -/
def Time__sr.«self.shift» : MethodDef where
  name := "shift"
  params := ["z"]
  body := (.seq (.ite (.orOp (.opCall .eq (.var "z") (.sym "utc")) (.isA (.var "z") "Integer")) (.ret (.var "z")) .nil) (.seq (.ite (.isA (.var "z") "String") .nil (.send .nil "%oom:this value as an offset from UTC" [])) (.seq (.ite (.orOp (.orOp (.opCall .eq (.send (.var "z") "upcase" []) (.str "UTC")) (.opCall .eq (.var "z") (.str "Z"))) (.opCall .eq (.var "z") (.str "-00:00"))) (.ret (.sym "utc")) .nil) (.seq (.ite (.send (.var "z") "match?" [(.send (.str "\\A[A-IK-Y]\\z") "%regexp" [(.int 0)])]) (.ret (.opCall .mul (.ite (.opCall .lt (.send (.var "z") "ord" []) (.int 74)) (.call "__sr_minus" [(.send (.var "z") "ord" []), (.int 64)]) (.ite (.opCall .lt (.send (.var "z") "ord" []) (.int 78)) (.call "__sr_minus" [(.send (.var "z") "ord" []), (.int 65)]) (.opCall .sub (.int 77) (.send (.var "z") "ord" [])))) (.int 3600))) .nil) (.seq (.ite (.send (.var "z") "end_with?" [(.str "\n")]) (.send .nil "%oom:this String as an offset from UTC" []) .nil) (.seq (.assign "ok" (.orOp (.orOp (.orOp (.orOp (.send (.var "z") "match?" [(.send (.str "\\A[-+]\\d\\d\\z") "%regexp" [(.int 0)])]) (.send (.var "z") "match?" [(.send (.str "\\A[-+]\\d\\d[0-5]\\d\\z") "%regexp" [(.int 0)])])) (.send (.var "z") "match?" [(.send (.str "\\A[-+]\\d\\d[0-5]\\d[0-5]\\d\\z") "%regexp" [(.int 0)])])) (.send (.var "z") "match?" [(.send (.str "\\A[-+]\\d\\d:[0-5]\\d\\z") "%regexp" [(.int 0)])])) (.send (.var "z") "match?" [(.send (.str "\\A[-+]\\d\\d:[0-5]\\d:[0-5]\\d\\z") "%regexp" [(.int 0)])]))) (.seq (.ite (.var "ok") .nil (.raiseC "ArgumentError" (.interp [(.str "\"+HH:MM\", \"-HH:MM\", \"UTC\" or \"A\"..\"I\",\"K\"..\"Z\" expected for utc_offset: "), (.call "__sr_text" [(.var "z")])]))) (.seq (.assign "d" (.send (.send (.var "z") "delete" [(.str ":")]) "%fresh" [(.str "ljust"), (.int 7), (.str "0")])) (.seq (.assign "s" (.opCall .add (.opCall .add (.opCall .mul (.send (.send (.var "d") "[]" [(.int 1), (.int 2)]) "to_i" []) (.int 3600)) (.opCall .mul (.send (.send (.var "d") "[]" [(.int 3), (.int 2)]) "to_i" []) (.int 60))) (.send (.send (.var "d") "[]" [(.int 5), (.int 2)]) "to_i" []))) (.seq (.ite (.andOp (.opCall .eq (.var "s") (.int 0)) (.send (.var "z") "start_with?" [(.str "-")])) (.send .nil "%oom:an offset of -00" []) .nil) (.ite (.send (.var "z") "start_with?" [(.str "-")]) (.send (.var "s") "-@" []) (.var "s"))))))))))))

/-- `module Time__sr` の `def self.range(s)` -/
def Time__sr.«self.range» : MethodDef where
  name := "range"
  params := ["s"]
  body := (.seq (.ite (.orOp (.opCall .eq (.var "s") (.sym "utc")) (.opCall .lt (.send (.var "s") "abs" []) (.int 86400))) .nil (.raiseC "ArgumentError" (.str "utc_offset out of range"))) (.var "s"))

/-- `module Time__sr` の `def self.whole(x)` -/
def Time__sr.«self.whole» : MethodDef where
  name := "whole"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.send .nil "%oom:nil as a part of a Time" []) .nil) (.seq (.ite (.isA (.var "x") "Integer") (.ret (.var "x")) .nil) (.seq (.ite (.andOp (.isA (.var "x") "Rational") (.opCall .lt (.var "x") (.int 0))) (.send .nil "%oom:a negative fraction as a part of a Time" []) .nil) (.seq (.ite (.orOp (.andOp (.isA (.var "x") "Float") (.send (.var "x") "finite?" [])) (.isA (.var "x") "Rational")) (.ret (.send (.var "x") "to_i" [])) .nil) (.seq (.ite (.isA (.var "x") "String") .nil (.send .nil "%oom:this value as a part of a Time" [])) (.seq (.ite (.send (.var "x") "match?" [(.send (.str "\\A[ -~]*\\z") "%regexp" [(.int 0)])]) .nil (.send .nil "%oom:this String as a part of a Time" [])) (.seq (.ite (.send (.var "x") "match?" [(.send (.str "\\A *[-+]?[0-9]+(_[0-9]+)* *\\z") "%regexp" [(.int 0)])]) .nil (.raiseC "ArgumentError" (.interp [(.str "invalid value for Integer(): "), (.call "__sr_text" [(.send (.var "x") "inspect" [])])]))) (.send (.send (.var "x") "delete" [(.str "_ ")]) "to_i" []))))))))

/-- `module Time__sr` の `def self.month(x)` -/
def Time__sr.«self.month» : MethodDef where
  name := "month"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.ret (.int 1)) .nil) (.seq (.assign "i" (.ite (.andOp (.isA (.var "x") "String") (.opCall .eq (.send (.var "x") "size" []) (.int 3))) (.sendBlock (.call "Time__sr.months" []) "index" [] ["m"] ["m"] (.opCall .eq (.send (.send (.var "m") "[]" [(.int 0), (.int 3)]) "downcase" []) (.send (.var "x") "downcase" []))) .nil)) (.ite (.isA (.var "i") "NilClass") (.call "Time__sr.whole" [(.var "x")]) (.opCall .add (.var "i") (.int 1)))))

/-- `module Time__sr` の `def self.part(xs, i, default)` -/
def Time__sr.«self.part» : MethodDef where
  name := "part"
  params := ["xs", "i", "default"]
  body := (.ite (.isA (.send (.var "xs") "[]" [(.var "i")]) "NilClass") (.var "default") (.call "Time__sr.whole" [(.send (.var "xs") "[]" [(.var "i")])]))

/-- `module Time__sr` の `def self.seconds(x)` -/
def Time__sr.«self.seconds» : MethodDef where
  name := "seconds"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.ret (.arr [(.int 0), (.int 0), (.bool false)])) .nil) (.ite (.orOp (.isA (.var "x") "Float") (.isA (.var "x") "Rational")) (.call "Time__sr.split" [(.var "x")]) (.arr [(.call "Time__sr.whole" [(.var "x")]), (.int 0), (.bool false)])))

/-- `module Time__sr` の `def self.fit(x, max)` -/
def Time__sr.«self.fit» : MethodDef where
  name := "fit"
  params := ["x", "max"]
  body := (.seq (.ite (.orOp (.opCall .lt (.var "x") (.int 0)) (.opCall .gt (.var "x") (.var "max"))) (.send .nil "%oom:a part of a Time far out of range" []) .nil) (.var "x"))

/-- `module Time__sr` の `def self.fields(xs)` -/
def Time__sr.«self.fields» : MethodDef where
  name := "fields"
  params := ["xs"]
  body := (.seq (.assign "y" (.call "Time__sr.whole" [(.send (.var "xs") "[]" [(.int 0)])])) (.seq (.ite (.opCall .gt (.send (.var "y") "abs" []) (.int 100000000000)) (.send .nil "%oom:a Time this far from 1970" []) .nil) (.seq (.assign "m" (.call "Time__sr.fit" [(.call "Time__sr.month" [(.send (.var "xs") "[]" [(.int 1)])]), (.int 15)])) (.seq (.assign "d" (.call "Time__sr.fit" [(.call "Time__sr.part" [(.var "xs"), (.int 2), (.int 1)]), (.int 31)])) (.seq (.assign "h" (.call "Time__sr.fit" [(.call "Time__sr.part" [(.var "xs"), (.int 3), (.int 0)]), (.int 31)])) (.seq (.assign "mi" (.call "Time__sr.fit" [(.call "Time__sr.part" [(.var "xs"), (.int 4), (.int 0)]), (.int 63)])) (.seq (.assign "s" (.call "Time__sr.seconds" [(.send (.var "xs") "[]" [(.int 5)])])) (.seq (.call "Time__sr.fit" [(.send (.var "s") "[]" [(.int 0)]), (.int 63)]) (.arr [(.var "y"), (.var "m"), (.var "d"), (.var "h"), (.var "mi"), (.send (.var "s") "[]" [(.int 0)]), (.send (.var "s") "[]" [(.int 1)]), (.send (.var "s") "[]" [(.int 2)])])))))))))

/-- `module Time__sr` の `def self.outside?(a)` -/
def Time__sr.«self.outside?» : MethodDef where
  name := "outside?"
  params := ["a"]
  body := (.orOp (.orOp (.orOp (.orOp (.orOp (.opCall .lt (.send (.var "a") "[]" [(.int 1)]) (.int 1)) (.opCall .gt (.send (.var "a") "[]" [(.int 1)]) (.int 12))) (.opCall .lt (.send (.var "a") "[]" [(.int 2)]) (.int 1))) (.opCall .gt (.send (.var "a") "[]" [(.int 3)]) (.int 24))) (.opCall .gt (.send (.var "a") "[]" [(.int 4)]) (.int 59))) (.opCall .gt (.send (.var "a") "[]" [(.int 5)]) (.int 60)))

/-- `module Time__sr` の `def self.build(a)` -/
def Time__sr.«self.build» : MethodDef where
  name := "build"
  params := ["a"]
  body := (.seq (.ite (.orOp (.opCall .lt (.send (.var "a") "[]" [(.int 1)]) (.int 1)) (.opCall .gt (.send (.var "a") "[]" [(.int 1)]) (.int 12))) (.raiseC "ArgumentError" (.str "mon out of range")) .nil) (.seq (.ite (.opCall .lt (.send (.var "a") "[]" [(.int 2)]) (.int 1)) (.raiseC "ArgumentError" (.str "mday out of range")) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 3)]) (.int 24)) (.raiseC "ArgumentError" (.str "hour out of range")) .nil) (.seq (.ite (.andOp (.opCall .eq (.send (.var "a") "[]" [(.int 3)]) (.int 24)) (.orOp (.opCall .gt (.send (.var "a") "[]" [(.int 4)]) (.int 0)) (.opCall .gt (.send (.var "a") "[]" [(.int 5)]) (.int 0)))) (.send .nil "%oom:a time after 24:00" []) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 4)]) (.int 59)) (.raiseC "ArgumentError" (.str "min out of range")) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 5)]) (.int 60)) (.raiseC "ArgumentError" (.str "sec out of range")) .nil) (.arr [(.opCall .add (.opCall .add (.opCall .add (.opCall .mul (.call "Time__sr.days" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "a") "[]" [(.int 1)]), (.send (.var "a") "[]" [(.int 2)])]) (.int 86400)) (.opCall .mul (.send (.var "a") "[]" [(.int 3)]) (.int 3600))) (.opCall .mul (.send (.var "a") "[]" [(.int 4)]) (.int 60))) (.send (.var "a") "[]" [(.int 5)])), (.send (.var "a") "[]" [(.int 6)]), (.send (.var "a") "[]" [(.int 7)])])))))))

/-- `module Time__sr` の `def self.spills?(a)` -/
def Time__sr.«self.spills?» : MethodDef where
  name := "spills?"
  params := ["a"]
  body := (.opCall .ne (.send (.call "Time__sr.civil" [(.call "Time__sr.days" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "a") "[]" [(.int 1)]), (.send (.var "a") "[]" [(.int 2)])])]) "[]" [(.int 2)]) (.send (.var "a") "[]" [(.int 2)]))

/-- `module Time__sr` の `def self.zoned(a, o)` -/
def Time__sr.«self.zoned» : MethodDef where
  name := "zoned"
  params := ["a", "o"]
  body := (.seq (.ite (.andOp (.andOp (.andOp (.notOp (.isA (.var "o") "NilClass")) (.opCall .ne (.var "o") (.sym "utc"))) (.opCall .ge (.send (.var "o") "abs" []) (.int 86400))) (.call "Time__sr.outside?" [(.var "a")])) (.send .nil "%oom:Time.new with a part and an offset out of range" []) .nil) (.seq (.assign "s" (.call "Time__sr.build" [(.var "a")])) (.seq (.ite (.isA (.var "o") "NilClass") .nil (.call "Time__sr.range" [(.var "o")])) (.seq (.ite (.andOp (.opCall .eq (.var "o") (.sym "utc")) (.orOp (.opCall .eq (.send (.var "a") "[]" [(.int 3)]) (.int 24)) (.opCall .eq (.send (.var "a") "[]" [(.int 5)]) (.int 60)))) (.send .nil "%oom:Time.new in UTC with an hour or a second past its end" []) .nil) (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "o") "NilClass")) (.orOp (.opCall .eq (.var "o") (.sym "utc")) (.opCall .lt (.var "o") (.int 0)))) (.call "Time__sr.spills?" [(.var "a")])) (.send .nil "%oom:Time.new with a day past the end of its month" []) .nil) (.seq (.assign "t" (.new "Time__sr_v" [(.call "__sr_minus" [(.send (.var "s") "[]" [(.int 0)]), (.ite (.isA (.var "o") "NilClass") (.call "Time__sr.here" []) (.ite (.opCall .eq (.var "o") (.sym "utc")) (.int 0) (.var "o")))]), (.send (.var "s") "[]" [(.int 1)]), (.send (.var "s") "[]" [(.int 2)]), (.var "o"), .nil])) (.ite (.opCall .eq (.var "o") (.sym "utc")) (.send (.var "t") "__sr_time_new" []) (.var "t"))))))))

/-- `module Time__sr` の `def self.make(xs, z)` -/
def Time__sr.«self.make» : MethodDef where
  name := "make"
  params := ["xs", "z"]
  body := (.seq (.ite (.andOp (.opCall .eq (.send (.var "xs") "size" []) (.int 1)) (.isA (.send (.var "xs") "[]" [(.int 0)]) "String")) (.ret (.call "Time__sr.parse" [(.send (.var "xs") "[]" [(.int 0)]), (.var "z")])) .nil) (.seq (.ite (.orOp (.send (.var "xs") "empty?" []) (.andOp (.opCall .gt (.send (.var "xs") "size" []) (.int 7)) (.notOp (.isA (.var "z") "NilClass")))) (.send .nil "%oom:Time.new with this number of arguments" []) .nil) (.seq (.ite (.opCall .gt (.send (.var "xs") "size" []) (.int 7)) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.call "__sr_text" [(.send (.var "xs") "size" [])]), (.str ", expected 0..7)")])) .nil) (.seq (.ite (.andOp (.opCall .eq (.send (.var "xs") "size" []) (.int 7)) (.notOp (.isA (.var "z") "NilClass"))) (.send .nil "%oom:Time.new with two offsets" []) .nil) (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "z") "NilClass")) (.isA (.send (.var "xs") "[]" [(.int 1)]) "String")) (.notOp (.send (.send (.var "xs") "[]" [(.int 1)]) "match?" [(.send (.str "[0-9]") "%regexp" [(.int 0)])]))) (.send .nil "%oom:Time.new with the name of a month and in:" []) .nil) (.seq (.assign "o" (.ite (.opCall .eq (.send (.var "xs") "size" []) (.int 7)) (.send (.var "xs") "[]" [(.int 6)]) (.var "z"))) (.seq (.assign "a" (.call "Time__sr.fields" [(.var "xs")])) (.call "Time__sr.zoned" [(.var "a"), (.ite (.isA (.var "o") "NilClass") .nil (.call "Time__sr.shift" [(.var "o")]))]))))))))

/-- `module Time__sr` の `def self.parse(s, z)` -/
def Time__sr.«self.parse» : MethodDef where
  name := "parse"
  params := ["s", "z"]
  body := (.seq (.assign "m" (.send (.var "s") "match" [(.send (.str "\\A(\\d\\d\\d\\d)-(\\d\\d)-(\\d\\d)[ T](\\d\\d):(\\d\\d):(\\d\\d)(\\.(\\d+))?( ?(UTC|Z|[-+]([01]\\d|2[0-3]):[0-5]\\d))?\\z") "%regexp" [(.int 0)])])) (.seq (.ite (.orOp (.orOp (.isA (.var "m") "NilClass") (.andOp (.notOp (.isA (.send (.var "m") "[]" [(.int 8)]) "NilClass")) (.opCall .gt (.send (.send (.var "m") "[]" [(.int 8)]) "size" []) (.int 9)))) (.opCall .eq (.send (.var "m") "[]" [(.int 10)]) (.str "-00:00"))) (.send .nil "%oom:Time.new with this String" []) .nil) (.seq (.ite (.andOp (.notOp (.isA (.send (.var "m") "[]" [(.int 10)]) "NilClass")) (.notOp (.isA (.var "z") "NilClass"))) (.send .nil "%oom:Time.new with two offsets" []) .nil) (.seq (.assign "a" (.call "Time__sr.fields" [(.arr [(.send (.var "m") "[]" [(.int 1)]), (.send (.var "m") "[]" [(.int 2)]), (.send (.var "m") "[]" [(.int 3)]), (.send (.var "m") "[]" [(.int 4)]), (.send (.var "m") "[]" [(.int 5)]), (.send (.var "m") "[]" [(.int 6)])])])) (.seq (.ite (.isA (.send (.var "m") "[]" [(.int 8)]) "NilClass") .nil (.send (.var "a") "[]=" [(.int 6), (.send (.send (.send (.var "m") "[]" [(.int 8)]) "ljust" [(.int 9), (.str "0")]) "to_i" [])])) (.seq (.assign "o" (.ite (.isA (.send (.var "m") "[]" [(.int 10)]) "NilClass") (.var "z") (.send (.var "m") "[]" [(.int 10)]))) (.call "Time__sr.zoned" [(.var "a"), (.ite (.isA (.var "o") "NilClass") .nil (.call "Time__sr.shift" [(.var "o")]))])))))))

/-- `module Time__sr` -/
def «Time__sr» : ClassDef where
  name := "Time__sr"
  members := []
  isModule := true
  smethods := [Time__sr.«self.months», Time__sr.«self.days_of_week», Time__sr.«self.here», Time__sr.«self.pad», Time__sr.«self.year4», Time__sr.«self.civil», Time__sr.«self.days», Time__sr.«self.zone», Time__sr.«self.zone_field», Time__sr.«self.float», Time__sr.«self.gap», Time__sr.«self.at_parts», Time__sr.«self.split», Time__sr.«self.split_float», Time__sr.«self.shift», Time__sr.«self.range», Time__sr.«self.whole», Time__sr.«self.month», Time__sr.«self.part», Time__sr.«self.seconds», Time__sr.«self.fit», Time__sr.«self.fields», Time__sr.«self.outside?», Time__sr.«self.build», Time__sr.«self.spills?», Time__sr.«self.zoned», Time__sr.«self.make», Time__sr.«self.parse»]

/-- `def last_day(year)` -/
def «last_day» : MethodDef where
  name := "last_day"
  params := ["year"]
  body := (.send (.call "__sr_minus" [(.call "Time__sr.make" [(.arr [(.var "year"), (.int 3), (.int 1), (.int 0), (.int 0), (.int 0), (.str "+09:00")]), .nil]), (.int 86400)]) "strftime" [(.str "%d")])

/-- `tests/programs/time_last_day.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Time__sr_v»,
  .defn «__sr_text»,
  .defn «__sr_to_s»,
  .defn «__sr_minus»,
  .classDef «Time__sr»,
  .defn «last_day»,
  .expr (.pOut [(.call "last_day" [(.int 2023)])]),
  .expr (.pOut [(.call "last_day" [(.int 2024)])]),
  .expr (.pOut [(.call "last_day" [(.int 1900)])]),
  .expr (.pOut [(.call "last_day" [(.int 2000)])])]

end SpinelSem.FromRuby.TimeLastDay

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TimeLastDay.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def initialize(s, n, r, z, f)` を翻訳した Lean のコード。 -/
def Time__sr_v.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@s" (← var "s")
  let _ ← ivarSet "@n" (← var "n")
  let _ ← ivarSet "@r" (← var "r")
  let _ ← ivarSet "@z" (← var "z")
  ivarSet "@f" (← var "f")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«initialize_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«initialize».body = Time__sr_v.«initialize» call := by
  simp only [TimeLastDay.Time__sr_v.«initialize», Time__sr_v.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_new()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_new» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@w" (.bool true)
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_new_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_new».body = Time__sr_v.«__sr_time_new» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_new», Time__sr_v.«__sr_time_new», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_s()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_s» (call : Callee) : RubyM Value := do
  ivar "@s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_s_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_s».body = Time__sr_v.«__sr_time_s» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_s», Time__sr_v.«__sr_time_s», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_n()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_n» (call : Callee) : RubyM Value := do
  ivar "@n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_n_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_n».body = Time__sr_v.«__sr_time_n» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_n», Time__sr_v.«__sr_time_n», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_r()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_r» (call : Callee) : RubyM Value := do
  ivar "@r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_r_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_r».body = Time__sr_v.«__sr_time_r» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_r», Time__sr_v.«__sr_time_r», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_f()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_f» (call : Callee) : RubyM Value := do
  ivar "@f"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_f_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_f».body = Time__sr_v.«__sr_time_f» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_f», Time__sr_v.«__sr_time_f», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_off()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_off» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@z")).truthy then (do
      returnM (← call "Time__sr.here" [])
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← ivar "@z") (← symLit "utc")).truthy then
    lit 0
  else
    ivar "@z"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_off_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_off».body = Time__sr_v.«__sr_time_off» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_off», Time__sr_v.«__sr_time_off», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_day()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_day» (call : Callee) : RubyM Value := do
  dispatch call (← binopM call .add (← dispatch call (← selfVal) "__sr_time_s" []) (← dispatch call (← selfVal) "__sr_time_off" [])) "div" [← lit 86400]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_day_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_day».body = Time__sr_v.«__sr_time_day» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_day», Time__sr_v.«__sr_time_day», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_clock()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_clock» (call : Callee) : RubyM Value := do
  binopM call .mod (← binopM call .add (← dispatch call (← selfVal) "__sr_time_s" []) (← dispatch call (← selfVal) "__sr_time_off" [])) (← lit 86400)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_clock_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_clock».body = Time__sr_v.«__sr_time_clock» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_clock», Time__sr_v.«__sr_time_clock», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_civil()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_civil» (call : Callee) : RubyM Value := do
  call "Time__sr.civil" [← dispatch call (← selfVal) "__sr_time_day" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_civil_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_civil».body = Time__sr_v.«__sr_time_civil» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_civil», Time__sr_v.«__sr_time_civil», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_exact()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_exact» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@r").truthy then (do
      dispatch call .nil "%oom:a Time with a fraction below the nanosecond" []
    ) else (do
      pure .nil
    )
  ivar "@n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_exact_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_exact».body = Time__sr_v.«__sr_time_exact» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_exact», Time__sr_v.«__sr_time_exact», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def year()` を翻訳した Lean のコード。 -/
def Time__sr_v.«year» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«year_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«year».body = Time__sr_v.«year» call := by
  simp only [TimeLastDay.Time__sr_v.«year», Time__sr_v.«year», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def month()` を翻訳した Lean のコード。 -/
def Time__sr_v.«month» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«month_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«month».body = Time__sr_v.«month» call := by
  simp only [TimeLastDay.Time__sr_v.«month», Time__sr_v.«month», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def day()` を翻訳した Lean のコード。 -/
def Time__sr_v.«day» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 2]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«day_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«day».body = Time__sr_v.«day» call := by
  simp only [TimeLastDay.Time__sr_v.«day», Time__sr_v.«day», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def hour()` を翻訳した Lean のコード。 -/
def Time__sr_v.«hour» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_clock" []) "div" [← lit 3600]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«hour_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«hour».body = Time__sr_v.«hour» call := by
  simp only [TimeLastDay.Time__sr_v.«hour», Time__sr_v.«hour», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def min()` を翻訳した Lean のコード。 -/
def Time__sr_v.«min» (call : Callee) : RubyM Value := do
  binopM call .mod (← dispatch call (← dispatch call (← selfVal) "__sr_time_clock" []) "div" [← lit 60]) (← lit 60)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«min_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«min».body = Time__sr_v.«min» call := by
  simp only [TimeLastDay.Time__sr_v.«min», Time__sr_v.«min», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def sec()` を翻訳した Lean のコード。 -/
def Time__sr_v.«sec» (call : Callee) : RubyM Value := do
  binopM call .mod (← dispatch call (← selfVal) "__sr_time_clock" []) (← lit 60)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«sec_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«sec».body = Time__sr_v.«sec» call := by
  simp only [TimeLastDay.Time__sr_v.«sec», Time__sr_v.«sec», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def wday()` を翻訳した Lean のコード。 -/
def Time__sr_v.«wday» (call : Callee) : RubyM Value := do
  binopM call .mod (← binopM call .add (← dispatch call (← selfVal) "__sr_time_day" []) (← lit 4)) (← lit 7)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«wday_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«wday».body = Time__sr_v.«wday» call := by
  simp only [TimeLastDay.Time__sr_v.«wday», Time__sr_v.«wday», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def yday()` を翻訳した Lean のコード。 -/
def Time__sr_v.«yday» (call : Callee) : RubyM Value := do
  binopM call .add (← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_day" [], ← call "Time__sr.days" [← dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 0], ← lit 1, ← lit 1]]) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«yday_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«yday».body = Time__sr_v.«yday» call := by
  simp only [TimeLastDay.Time__sr_v.«yday», Time__sr_v.«yday», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_shift(x, sign)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_shift» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "NilClass" (← var "x")) (do isAM "String" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " into an exact number"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))) (do isAM "Rational" (← var "x"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:adding this value to a Time" []
    )
  let _ ← assign "a" (← call "Time__sr.split" [← var "x"])
  let _ ← if (← andM (do ivar "@r") (do dispatch call (← var "a") "[]" [← lit 2])).truthy then (do
      dispatch call .nil "%oom:adding two fractions below the nanosecond" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← var "sign") (← lit 0)).truthy then (do
      returnM (← call "Time__sr.at_parts" [← binopM call .add (← dispatch call (← selfVal) "__sr_time_s" []) (← dispatch call (← var "a") "[]" [← lit 0]), ← binopM call .add (← ivar "@n") (← dispatch call (← var "a") "[]" [← lit 1]), ← orM (do ivar "@r") (do dispatch call (← var "a") "[]" [← lit 2]), ← ivar "@z"])
    ) else (do
      pure .nil
    )
  let _ ← assign "b" (← (if (← orM (do dispatch call (← var "a") "[]" [← lit 2]) (do ivar "@r")).truthy then (do lit 1) else (do lit 0)))
  let _ ← if (← dispatch call (← var "a") "[]" [← lit 2]).truthy then (do
      pure .nil
    ) else (do
      returnM (← call "Time__sr.at_parts" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "a") "[]" [← lit 0]], ← call "__sr_minus" [← ivar "@n", ← dispatch call (← var "a") "[]" [← lit 1]], ← ivar "@r", ← ivar "@z"])
    )
  call "Time__sr.at_parts" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "a") "[]" [← lit 0]], ← call "__sr_minus" [← call "__sr_minus" [← ivar "@n", ← dispatch call (← var "a") "[]" [← lit 1]], ← var "b"], (.bool true), ← ivar "@z"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_shift_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_shift».body = Time__sr_v.«__sr_time_shift» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_shift», Time__sr_v.«__sr_time_shift», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_op_minus(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_op_minus» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Time__sr_v" (← var "x")).truthy then (do
      returnM (← call "Time__sr.gap" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "x") "__sr_time_s" []], ← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_exact" [], ← dispatch call (← var "x") "__sr_time_exact" []]])
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_time_shift" [← var "x", ← lit (-1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_op_minus_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_op_minus».body = Time__sr_v.«__sr_op_minus» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_op_minus», Time__sr_v.«__sr_op_minus», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_compare(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_compare» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← selfVal) "__sr_time_s" []) (← dispatch call (← var "x") "__sr_time_s" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← dispatch call (← selfVal) "__sr_time_s" []) "<=>" [← dispatch call (← var "x") "__sr_time_s" []])
    )
  let _ ← if (← binopM call .eq (← ivar "@n") (← dispatch call (← var "x") "__sr_time_n" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← ivar "@n") "<=>" [← dispatch call (← var "x") "__sr_time_n" []])
    )
  let _ ← if (← andM (do notM (← ivar "@r")) (do notM (← dispatch call (← var "x") "__sr_time_r" []))).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "x") "__sr_time_r" []).truthy then (do
      pure .nil
    ) else (do
      returnM (← lit 1)
    )
  let _ ← if (← ivar "@r").truthy then (do
      pure .nil
    ) else (do
      returnM (← lit (-1))
    )
  let _ ← if (← orM (do dispatch call .nil "%conv" [← strLit "%same", ← selfVal, ← var "x"]) (do andM (do notM (← isAM "NilClass" (← ivar "@f"))) (do binopM call .eq (← ivar "@f") (← dispatch call (← var "x") "__sr_time_f" [])))).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:comparing two fractions below the nanosecond" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_compare_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_compare».body = Time__sr_v.«__sr_time_compare» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_compare», Time__sr_v.«__sr_time_compare», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def <=>(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«<=>» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "x")).truthy then
    dispatch call (← selfVal) "__sr_time_compare" [← var "x"]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«<=>_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«<=>».body = Time__sr_v.«<=>» call := by
  simp only [TimeLastDay.Time__sr_v.«<=>», Time__sr_v.«<=>», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def eql?(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«eql?» (call : Callee) : RubyM Value := do
  andM (do isAM "Time__sr_v" (← var "x")) (do binopM call .eq (← dispatch call (← selfVal) "__sr_time_compare" [← var "x"]) (← lit 0))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«eql?_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«eql?».body = Time__sr_v.«eql?» call := by
  simp only [TimeLastDay.Time__sr_v.«eql?», Time__sr_v.«eql?», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def hash()` を翻訳した Lean のコード。 -/
def Time__sr_v.«hash» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%hash", ← arrLit [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← selfVal) "__sr_time_exact" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«hash_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«hash».body = Time__sr_v.«hash» call := by
  simp only [TimeLastDay.Time__sr_v.«hash», Time__sr_v.«hash», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_date()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_date» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_text" [← call "Time__sr.year4" [← dispatch call (← selfVal) "year" []]], ← strLit "-", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "month" []]], ← strLit "-", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "day" []]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_date_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_date».body = Time__sr_v.«__sr_time_date» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_date», Time__sr_v.«__sr_time_date», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_time()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_time» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "hour" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "min" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "sec" []]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_time_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_time».body = Time__sr_v.«__sr_time_time» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_time», Time__sr_v.«__sr_time_time», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_op_to_s()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_date" []], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_time" []], ← strLit " ", ← call "__sr_text" [← (if (← binopM call .eq (← ivar "@z") (← symLit "utc")).truthy then (do strLit "UTC") else (do call "Time__sr.zone" [← dispatch call (← selfVal) "__sr_time_off" [], ← lit 0]))]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_op_to_s_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_op_to_s».body = Time__sr_v.«__sr_op_to_s» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_op_to_s», Time__sr_v.«__sr_op_to_s», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_fraction()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_fraction» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← selfVal) "__sr_time_exact" []) (← lit 0)).truthy then (do
      returnM (← strLit "")
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← call "__sr_to_s" [← ivar "@n"]) "%fresh" [← strLit "rjust", ← lit 9, ← strLit "0"])
  let _ ← whileM (do dispatch call (← var "s") "end_with?" [← strLit "0"]) (do
    assign "s" (← dispatch call (← var "s") "[]" [← lit 0, ← call "__sr_minus" [← dispatch call (← var "s") "size" [], ← lit 1]])
  )
  dispatch call (← interp [← strLit ".", ← call "__sr_text" [← var "s"]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_fraction_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_fraction».body = Time__sr_v.«__sr_time_fraction» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_fraction», Time__sr_v.«__sr_time_fraction», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def inspect()` を翻訳した Lean のコード。 -/
def Time__sr_v.«inspect» (call : Callee) : RubyM Value := do
  let _ ← assign "o" (← dispatch call (← selfVal) "__sr_time_off" [])
  let _ ← assign "z" (← (if (← binopM call .eq (← ivar "@z") (← symLit "utc")).truthy then (do strLit "UTC") else (do interp [← call "__sr_text" [← call "Time__sr.zone" [← var "o", ← lit 0]], ← call "__sr_text" [← (if (← binopM call .eq (← binopM call .mod (← var "o") (← lit 60)) (← lit 0)).truthy then (do strLit "") else (do call "Time__sr.pad" [← binopM call .mod (← dispatch call (← var "o") "abs" []) (← lit 60)]))]])))
  dispatch call (← interp [← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_date" []], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_time" []], ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_fraction" []], ← strLit " ", ← call "__sr_text" [← var "z"]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«inspect_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«inspect».body = Time__sr_v.«inspect» call := by
  simp only [TimeLastDay.Time__sr_v.«inspect», Time__sr_v.«inspect», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_ctime()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_ctime» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_text" [← dispatch call (← dispatch call (← call "Time__sr.days_of_week" []) "[]" [← dispatch call (← selfVal) "wday" []]) "[]" [← lit 0, ← lit 3]], ← strLit " ", ← call "__sr_text" [← dispatch call (← dispatch call (← call "Time__sr.months" []) "[]" [← call "__sr_minus" [← dispatch call (← selfVal) "month" [], ← lit 1]]) "[]" [← lit 0, ← lit 3]], ← strLit " ", ← call "__sr_text" [← dispatch call (← call "__sr_to_s" [← dispatch call (← selfVal) "day" []]) "%fresh" [← strLit "rjust", ← lit 2]], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_time" []], ← strLit " ", ← call "__sr_text" [← call "Time__sr.year4" [← dispatch call (← selfVal) "year" []]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_ctime_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_ctime».body = Time__sr_v.«__sr_time_ctime» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_ctime», Time__sr_v.«__sr_time_ctime», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def strftime(format)` を翻訳した Lean のコード。 -/
def Time__sr_v.«strftime» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "format")) (do isAM "Numeric" (← var "format"))) (do isAM "Symbol" (← var "format"))) (do isAM "Array" (← var "format"))) (do isAM "Hash" (← var "format"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← call "__sr_text" [← (if (← isAM "NilClass" (← var "format")).truthy then (do strLit "nil") else (do dispatch call .nil "%conv" [← strLit "%class", ← var "format"]))], ← strLit " into String"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "String" (← var "format")) (do orM (do dispatch call (← var "format") "ascii_only?" []) (do andM (do binopM call .eq (← dispatch call (← var "format") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "UTF-8"])) (do dispatch call (← var "format") "valid_encoding?" [])))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Time#strftime with a format that is not a String in UTF-8" []
    )
  let _ ← assign "out" (← dispatch call (← strLit "") "%str_new" [])
  let _ ← assign "cs" (← dispatch call (← var "format") "%fresh" [← strLit "chars"])
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do
    if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "%")).truthy then
      assign "i" (← dispatch call (← selfVal) "__sr_time_directive" [← var "cs", ← binopM call .add (← var "i") (← lit 1), ← var "out"])
    else
      let _ ← dispatch call (← var "out") "<<" [← dispatch call (← var "cs") "[]" [← var "i"]]
      assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«strftime_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«strftime».body = Time__sr_v.«strftime» call := by
  simp only [TimeLastDay.Time__sr_v.«strftime», Time__sr_v.«strftime», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_directive(cs, from, out)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_directive» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← var "from")
  let _ ← assign "pad" .nil
  let _ ← assign "left" (.bool false)
  let _ ← assign "mixed" (.bool false)
  let _ ← assign "up" (.bool false)
  let _ ← assign "swap" (.bool false)
  let _ ← whileM (do andM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do dispatch call (← strLit "-0^#_") "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]])) (do
    let _ ← if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "^")).truthy then (do
        assign "up" (.bool true)
      ) else (do
        pure .nil
      )
    let _ ← if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "#")).truthy then (do
        assign "swap" (.bool true)
      ) else (do
        pure .nil
      )
    let _ ← if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "-")).truthy then (do
        assign "left" (.bool true)
      ) else (do
        pure .nil
      )
    let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "pad"))) (do binopM call .ne (← var "pad") (← dispatch call (← var "cs") "[]" [← var "i"]))) (do dispatch call (← strLit "-0_") "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]])).truthy then (do
        assign "mixed" (.bool true)
      ) else (do
        pure .nil
      )
    let _ ← if (← dispatch call (← strLit "-0_") "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]]).truthy then (do
        assign "pad" (← dispatch call (← var "cs") "[]" [← var "i"])
      ) else (do
        pure .nil
      )
    assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  let _ ← assign "width" (← lit 0)
  let _ ← whileM (do andM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do dispatch call (← strLit "0123456789") "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]])) (do
    let _ ← assign "width" (← binopM call .add (← binopM call .mul (← var "width") (← lit 10)) (← dispatch call (← dispatch call (← var "cs") "[]" [← var "i"]) "to_i" []))
    let _ ← if (← binopM call .gt (← var "width") (← lit 1000)).truthy then (do
        dispatch call .nil "%oom:Time#strftime with a very large width" []
      ) else (do
        pure .nil
      )
    assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  let _ ← assign "colons" (← lit 0)
  let _ ← whileM (do binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit ":")) (do
    let _ ← assign "colons" (← binopM call .add (← var "colons") (← lit 1))
    assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  let _ ← if (← orM (do binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "E")) (do binopM call .eq (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "O"))).truthy then (do
      let _ ← assign "i" (← binopM call .add (← var "i") (← lit 1))
      if (← andM (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" [])) (do dispatch call (← (if (← binopM call .eq (← dispatch call (← var "cs") "[]" [← call "__sr_minus" [← var "i", ← lit 1]]) (← strLit "E")).truthy then (do strLit "cCxXyY") else (do strLit "deHkIlmMSuUVwWy"))) "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]])).truthy then
        pure .nil
      else
        dispatch call .nil "%oom:Time#strftime with this E or O" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .ge (← var "i") (← dispatch call (← var "cs") "size" [])) (do orM (do binopM call .eq (← var "colons") (← lit 0)) (do binopM call .gt (← var "colons") (← lit 3)))).truthy then (do
      dispatch call .nil "%oom:Time#strftime with a format that ends in the middle of a directive" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .ge (← var "i") (← dispatch call (← var "cs") "size" [])) (do andM (do binopM call .gt (← var "colons") (← lit 0)) (do orM (do binopM call .ne (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "z")) (do binopM call .gt (← var "colons") (← lit 3))))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_verbatim" [← var "cs", ← call "__sr_minus" [← var "from", ← lit 1], ← var "i", ← var "out"])
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← strLit "YmdHMSekIljyCuwUWVGgsLNzZAaBbhpP%ntFTXRrDxcv") "include?" [← interp [← call "__sr_text" [← dispatch call (← var "cs") "[]" [← var "i"]]]]).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← selfVal) "__sr_time_verbatim" [← var "cs", ← call "__sr_minus" [← var "from", ← lit 1], ← var "i", ← var "out"])
    )
  let _ ← if (← orM (do andM (do binopM call .gt (← var "width") (← lit 0)) (do binopM call .gt (← var "colons") (← lit 0))) (do andM (do var "mixed") (do binopM call .ne (← dispatch call (← var "cs") "[]" [← var "i"]) (← strLit "z")))).truthy then (do
      dispatch call .nil "%oom:Time#strftime with these flags" []
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "out") "<<" [← dispatch call (← selfVal) "__sr_time_field" [← dispatch call (← var "cs") "[]" [← var "i"], ← (if (← var "left").truthy then (do strLit "-") else (do var "pad")), ← var "pad", ← var "width", ← var "up", ← var "swap", ← var "colons"]]
  binopM call .add (← var "i") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_directive_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_directive».body = Time__sr_v.«__sr_time_directive» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_directive», Time__sr_v.«__sr_time_directive», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_verbatim(cs, first, last, out)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_verbatim» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← var "first")
  let _ ← whileM (do andM (do binopM call .le (← var "i") (← var "last")) (do binopM call .lt (← var "i") (← dispatch call (← var "cs") "size" []))) (do
    let _ ← dispatch call (← var "out") "<<" [← dispatch call (← var "cs") "[]" [← var "i"]]
    assign "i" (← binopM call .add (← var "i") (← lit 1))
  )
  binopM call .add (← var "last") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_verbatim_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_verbatim».body = Time__sr_v.«__sr_time_verbatim» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_verbatim», Time__sr_v.«__sr_time_verbatim», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_number(x, size, fill, pad, width)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_number» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do andM (do binopM call .gt (← var "width") (← lit 0)) (do binopM call .lt (← var "width") (← var "size"))) (do binopM call .lt (← var "size") (← lit 4))) (do binopM call .lt (← dispatch call (← call "__sr_to_s" [← var "x"]) "size" []) (← var "size"))).truthy then (do
      dispatch call .nil "%oom:Time#strftime with a width smaller than the directive" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "pad") (← strLit "-")).truthy then (do
      returnM (← call "__sr_to_s" [← var "x"])
    ) else (do
      pure .nil
    )
  let _ ← assign "w" (← (if (← binopM call .gt (← var "width") (← lit 0)).truthy then (do var "width") else (do var "size")))
  let _ ← if (← orM (do binopM call .eq (← var "pad") (← strLit "_")) (do andM (do isAM "NilClass" (← var "pad")) (do binopM call .eq (← var "fill") (← strLit " ")))).truthy then (do
      returnM (← dispatch call (← call "__sr_to_s" [← var "x"]) "%fresh" [← strLit "rjust", ← var "w"])
    ) else (do
      pure .nil
    )
  if (← binopM call .lt (← var "x") (← lit 0)).truthy then
    dispatch call (← interp [← strLit "-", ← call "__sr_text" [← dispatch call (← call "__sr_to_s" [← dispatch call (← var "x") "-@" []]) "%fresh" [← strLit "rjust", ← call "__sr_minus" [← var "w", ← lit 1], ← strLit "0"]]]) "%str_new" []
  else
    dispatch call (← call "__sr_to_s" [← var "x"]) "%fresh" [← strLit "rjust", ← var "w", ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_number_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_number».body = Time__sr_v.«__sr_time_number» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_number», Time__sr_v.«__sr_time_number», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_text(s, pad, width, up)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_text» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← (if (← var "up").truthy then (do dispatch call (← var "s") "upcase" []) else (do var "s")))
  if (← binopM call .eq (← var "pad") (← strLit "-")).truthy then
    var "t"
  else
    dispatch call (← var "t") "%fresh" [← strLit "rjust", ← var "width", ← (if (← binopM call .eq (← var "pad") (← strLit "0")).truthy then (do strLit "0") else (do strLit " "))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_text_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_text».body = Time__sr_v.«__sr_time_text» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_text», Time__sr_v.«__sr_time_text», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_hour12()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_hour12» (call : Callee) : RubyM Value := do
  binopM call .add (← binopM call .mod (← binopM call .add (← dispatch call (← selfVal) "hour" []) (← lit 11)) (← lit 12)) (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_hour12_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_hour12».body = Time__sr_v.«__sr_time_hour12» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_hour12», Time__sr_v.«__sr_time_hour12», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_half()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_half» (call : Callee) : RubyM Value := do
  if (← binopM call .lt (← dispatch call (← selfVal) "hour" []) (← lit 12)).truthy then
    strLit "AM"
  else
    strLit "PM"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_half_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_half».body = Time__sr_v.«__sr_time_half» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_half», Time__sr_v.«__sr_time_half», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_day_month()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_day_month» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "month" []]], ← strLit "/", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "day" []]], ← strLit "/", ← call "__sr_text" [← call "Time__sr.pad" [← binopM call .mod (← dispatch call (← selfVal) "year" []) (← lit 100)]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_day_month_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_day_month».body = Time__sr_v.«__sr_time_day_month» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_day_month», Time__sr_v.«__sr_time_day_month», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_iso()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_iso» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← binopM call .add (← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_day" [], ← binopM call .mod (← binopM call .add (← dispatch call (← selfVal) "wday" []) (← lit 6)) (← lit 7)]) (← lit 3))
  let _ ← assign "y" (← dispatch call (← call "Time__sr.civil" [← var "d"]) "[]" [← lit 0])
  arrLit [← var "y", ← binopM call .add (← dispatch call (← call "__sr_minus" [← var "d", ← call "Time__sr.days" [← var "y", ← lit 1, ← lit 1]]) "div" [← lit 7]) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_iso_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_iso».body = Time__sr_v.«__sr_time_iso» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_iso», Time__sr_v.«__sr_time_iso», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_field(c, pad, last, width, up, swap, colons)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_field» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← var "c") (← strLit "Y")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "year" [], ← (if (← binopM call .lt (← dispatch call (← selfVal) "year" []) (← lit 0)).truthy then (do lit 5) else (do lit 4)), ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "m")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "month" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "d")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "day" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "H")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "hour" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "M")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "min" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "S")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "sec" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "e")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "day" [], ← lit 2, ← strLit " ", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "k")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "hour" [], ← lit 2, ← strLit " ", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "I")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "__sr_time_hour12" [], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "l")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "__sr_time_hour12" [], ← lit 2, ← strLit " ", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "j")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "yday" [], ← lit 3, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "y")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← binopM call .mod (← dispatch call (← selfVal) "year" []) (← lit 100), ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "C")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← dispatch call (← selfVal) "year" []) "div" [← lit 100], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "u")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← (if (← binopM call .eq (← dispatch call (← selfVal) "wday" []) (← lit 0)).truthy then (do lit 7) else (do dispatch call (← selfVal) "wday" [])), ← lit 1, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "w")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "wday" [], ← lit 1, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "U")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← call "__sr_minus" [← binopM call .add (← dispatch call (← selfVal) "yday" []) (← lit 6), ← dispatch call (← selfVal) "wday" []]) "div" [← lit 7], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "W")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← call "__sr_minus" [← binopM call .add (← dispatch call (← selfVal) "yday" []) (← lit 6), ← binopM call .mod (← binopM call .add (← dispatch call (← selfVal) "wday" []) (← lit 6)) (← lit 7)]) "div" [← lit 7], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "V")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← dispatch call (← selfVal) "__sr_time_iso" []) "[]" [← lit 1], ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "G")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← dispatch call (← selfVal) "__sr_time_iso" []) "[]" [← lit 0], ← (if (← binopM call .lt (← dispatch call (← dispatch call (← selfVal) "__sr_time_iso" []) "[]" [← lit 0]) (← lit 0)).truthy then (do lit 5) else (do lit 4)), ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "g")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← binopM call .mod (← dispatch call (← dispatch call (← selfVal) "__sr_time_iso" []) "[]" [← lit 0]) (← lit 100), ← lit 2, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "s")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "__sr_time_s" [], ← lit 1, ← strLit "0", ← var "pad", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "L")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_digits" [← (if (← binopM call .gt (← var "width") (← lit 0)).truthy then (do var "width") else (do lit 3))])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "N")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_digits" [← (if (← binopM call .gt (← var "width") (← lit 0)).truthy then (do var "width") else (do lit 9))])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "z")).truthy then (do
      returnM (← call "Time__sr.zone_field" [← dispatch call (← selfVal) "__sr_time_off" [], ← andM (do binopM call .eq (← var "pad") (← strLit "-")) (do binopM call .eq (← ivar "@z") (← symLit "utc")), ← var "colons", ← var "last", ← var "width"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← var "c") (← strLit "Z")) (do binopM call .eq (← ivar "@z") (← symLit "utc"))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← (if (← var "swap").truthy then (do strLit "utc") else (do strLit "UTC")), ← var "pad", ← var "width", ← andM (do var "up") (do notM (← var "swap"))])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← var "c") (← strLit "Z")) (do isAM "NilClass" (← ivar "@z"))).truthy then (do
      dispatch call .nil "%oom:the name of the local time zone" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← var "c") (← strLit "Z")) (do binopM call .gt (← var "width") (← lit 0))).truthy then (do
      dispatch call .nil "%oom:Time#strftime with a width for the name of no time zone" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "Z")).truthy then (do
      returnM (← strLit "")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "A")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← dispatch call (← call "Time__sr.days_of_week" []) "[]" [← dispatch call (← selfVal) "wday" []], ← var "pad", ← var "width", ← orM (do var "up") (do var "swap")])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "a")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← dispatch call (← dispatch call (← call "Time__sr.days_of_week" []) "[]" [← dispatch call (← selfVal) "wday" []]) "[]" [← lit 0, ← lit 3], ← var "pad", ← var "width", ← orM (do var "up") (do var "swap")])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "B")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← dispatch call (← call "Time__sr.months" []) "[]" [← call "__sr_minus" [← dispatch call (← selfVal) "month" [], ← lit 1]], ← var "pad", ← var "width", ← orM (do var "up") (do var "swap")])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "c") (← strLit "b")) (do binopM call .eq (← var "c") (← strLit "h"))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← dispatch call (← dispatch call (← call "Time__sr.months" []) "[]" [← call "__sr_minus" [← dispatch call (← selfVal) "month" [], ← lit 1]]) "[]" [← lit 0, ← lit 3], ← var "pad", ← var "width", ← orM (do var "up") (do var "swap")])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "p")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← (if (← var "swap").truthy then (do dispatch call (← dispatch call (← selfVal) "__sr_time_half" []) "downcase" []) else (do dispatch call (← selfVal) "__sr_time_half" [])), ← var "pad", ← var "width", ← andM (do var "up") (do notM (← var "swap"))])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "P")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← dispatch call (← dispatch call (← selfVal) "__sr_time_half" []) "%fresh" [← strLit "downcase"], ← var "pad", ← var "width", ← orM (do var "up") (do var "swap")])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "%")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← strLit "%", ← var "pad", ← var "width", (.bool false)])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "n")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← strLit "\n", ← var "pad", ← var "width", (.bool false)])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "t")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_text" [← strLit "\t", ← var "pad", ← var "width", (.bool false)])
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_time_whole" [← dispatch call (← selfVal) "__sr_time_joined" [← var "c"], ← var "last", ← var "width", ← var "up"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_field_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_field».body = Time__sr_v.«__sr_time_field» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_field», Time__sr_v.«__sr_time_field», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_whole(s, pad, width, up)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_whole» (call : Callee) : RubyM Value := do
  dispatch call (← (if (← var "up").truthy then (do dispatch call (← var "s") "upcase" []) else (do var "s"))) "%fresh" [← strLit "rjust", ← var "width", ← (if (← binopM call .eq (← var "pad") (← strLit "0")).truthy then (do strLit "0") else (do strLit " "))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_whole_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_whole».body = Time__sr_v.«__sr_time_whole» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_whole», Time__sr_v.«__sr_time_whole», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_joined(c)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_joined» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← var "c") (← strLit "F")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_date" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "c") (← strLit "T")) (do binopM call .eq (← var "c") (← strLit "X"))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_time" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "R")).truthy then (do
      returnM (← dispatch call (← interp [← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "hour" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "min" []]]]) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "r")).truthy then (do
      returnM (← dispatch call (← interp [← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "__sr_time_hour12" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "min" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "sec" []]], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_half" []]]) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "c") (← strLit "D")) (do binopM call .eq (← var "c") (← strLit "x"))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_day_month" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "c") (← strLit "c")).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_time_ctime" [])
    ) else (do
      pure .nil
    )
  dispatch call (← interp [← call "__sr_text" [← dispatch call (← call "__sr_to_s" [← dispatch call (← selfVal) "day" []]) "%fresh" [← strLit "rjust", ← lit 2]], ← strLit "-", ← call "__sr_text" [← dispatch call (← dispatch call (← dispatch call (← call "Time__sr.months" []) "[]" [← call "__sr_minus" [← dispatch call (← selfVal) "month" [], ← lit 1]]) "[]" [← lit 0, ← lit 3]) "%fresh" [← strLit "upcase"]], ← strLit "-", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_number" [← dispatch call (← selfVal) "year" [], ← lit 4, ← strLit "0", .nil, ← lit 0]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_joined_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_joined».body = Time__sr_v.«__sr_time_joined» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_joined», Time__sr_v.«__sr_time_joined», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_digits(width)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_digits» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .gt (← var "width") (← lit 9)).truthy then (do
      dispatch call (← selfVal) "__sr_time_exact" []
    ) else (do
      pure .nil
    )
  dispatch call (← dispatch call (← dispatch call (← call "__sr_to_s" [← ivar "@n"]) "rjust" [← lit 9, ← strLit "0"]) "ljust" [← var "width", ← strLit "0"]) "[]" [← lit 0, ← var "width"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_digits_eq» (call : Callee) : denote call TimeLastDay.Time__sr_v.«__sr_time_digits».body = Time__sr_v.«__sr_time_digits» call := by
  simp only [TimeLastDay.Time__sr_v.«__sr_time_digits», Time__sr_v.«__sr_time_digits», denote_unfold] <;> rfl

/-- `def __sr_text(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_text» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Time__sr_v" (← var "r")).truthy then (do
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
theorem «__sr_text_eq» (call : Callee) : denote call TimeLastDay.«__sr_text».body = «__sr_text» call := by
  simp only [TimeLastDay.«__sr_text», «__sr_text», denote_unfold] <;> rfl

/-- `def __sr_to_s(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_to_s» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_to_s" []
  else
    dispatch call (← var "r") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_to_s_eq» (call : Callee) : denote call TimeLastDay.«__sr_to_s».body = «__sr_to_s» call := by
  simp only [TimeLastDay.«__sr_to_s», «__sr_to_s», denote_unfold] <;> rfl

/-- `def __sr_minus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_minus» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_minus" [← var "a"]
  else
    binopM call .sub (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_minus_eq» (call : Callee) : denote call TimeLastDay.«__sr_minus».body = «__sr_minus» call := by
  simp only [TimeLastDay.«__sr_minus», «__sr_minus», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Time__sr` の `def self.months()` を翻訳した Lean のコード。 -/
def Time__sr.«self.months» (call : Callee) : RubyM Value := do
  arrLit [← strLit "January", ← strLit "February", ← strLit "March", ← strLit "April", ← strLit "May", ← strLit "June", ← strLit "July", ← strLit "August", ← strLit "September", ← strLit "October", ← strLit "November", ← strLit "December"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.months_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.months».body = Time__sr.«self.months» call := by
  simp only [TimeLastDay.Time__sr.«self.months», Time__sr.«self.months», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Time__sr` の `def self.days_of_week()` を翻訳した Lean のコード。 -/
def Time__sr.«self.days_of_week» (call : Callee) : RubyM Value := do
  arrLit [← strLit "Sunday", ← strLit "Monday", ← strLit "Tuesday", ← strLit "Wednesday", ← strLit "Thursday", ← strLit "Friday", ← strLit "Saturday"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.days_of_week_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.days_of_week».body = Time__sr.«self.days_of_week» call := by
  simp only [TimeLastDay.Time__sr.«self.days_of_week», Time__sr.«self.days_of_week», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.here()` を翻訳した Lean のコード。 -/
def Time__sr.«self.here» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:a Time in the local time zone" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.here_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.here».body = Time__sr.«self.here» call := by
  simp only [TimeLastDay.Time__sr.«self.here», Time__sr.«self.here», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.pad(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.pad» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_to_s" [← var "x"]) "%fresh" [← strLit "rjust", ← lit 2, ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.pad_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.pad».body = Time__sr.«self.pad» call := by
  simp only [TimeLastDay.Time__sr.«self.pad», Time__sr.«self.pad», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.year4(y)` を翻訳した Lean のコード。 -/
def Time__sr.«self.year4» (call : Callee) : RubyM Value := do
  if (← binopM call .lt (← var "y") (← lit 0)).truthy then
    dispatch call (← interp [← strLit "-", ← call "__sr_text" [← dispatch call (← call "__sr_to_s" [← dispatch call (← var "y") "-@" []]) "%fresh" [← strLit "rjust", ← lit 4, ← strLit "0"]]]) "%str_new" []
  else
    dispatch call (← call "__sr_to_s" [← var "y"]) "%fresh" [← strLit "rjust", ← lit 4, ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.year4_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.year4».body = Time__sr.«self.year4» call := by
  simp only [TimeLastDay.Time__sr.«self.year4», Time__sr.«self.year4», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.civil(day)` を翻訳した Lean のコード。 -/
def Time__sr.«self.civil» (call : Callee) : RubyM Value := do
  let _ ← assign "z" (← binopM call .add (← var "day") (← lit 719468))
  let _ ← assign "era" (← dispatch call (← var "z") "div" [← lit 146097])
  let _ ← assign "d" (← binopM call .mod (← var "z") (← lit 146097))
  let _ ← assign "y" (← dispatch call (← call "__sr_minus" [← binopM call .add (← call "__sr_minus" [← var "d", ← dispatch call (← var "d") "div" [← lit 1460]]) (← dispatch call (← var "d") "div" [← lit 36524]), ← dispatch call (← var "d") "div" [← lit 146096]]) "div" [← lit 365])
  let _ ← assign "n" (← call "__sr_minus" [← var "d", ← call "__sr_minus" [← binopM call .add (← binopM call .mul (← lit 365) (← var "y")) (← dispatch call (← var "y") "div" [← lit 4]), ← dispatch call (← var "y") "div" [← lit 100]]])
  let _ ← assign "m" (← dispatch call (← binopM call .add (← binopM call .mul (← lit 5) (← var "n")) (← lit 2)) "div" [← lit 153])
  let _ ← assign "mon" (← (if (← binopM call .lt (← var "m") (← lit 10)).truthy then (do binopM call .add (← var "m") (← lit 3)) else (do call "__sr_minus" [← var "m", ← lit 9])))
  arrLit [← binopM call .add (← binopM call .add (← var "y") (← binopM call .mul (← var "era") (← lit 400))) (← (if (← binopM call .le (← var "mon") (← lit 2)).truthy then (do lit 1) else (do lit 0))), ← var "mon", ← binopM call .add (← call "__sr_minus" [← var "n", ← dispatch call (← binopM call .add (← binopM call .mul (← lit 153) (← var "m")) (← lit 2)) "div" [← lit 5]]) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.civil_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.civil».body = Time__sr.«self.civil» call := by
  simp only [TimeLastDay.Time__sr.«self.civil», Time__sr.«self.civil», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.days(year, mon, day)` を翻訳した Lean のコード。 -/
def Time__sr.«self.days» (call : Callee) : RubyM Value := do
  let _ ← assign "y" (← (if (← binopM call .le (← var "mon") (← lit 2)).truthy then (do call "__sr_minus" [← var "year", ← lit 1]) else (do var "year")))
  let _ ← assign "e" (← binopM call .mod (← var "y") (← lit 400))
  let _ ← assign "n" (← call "__sr_minus" [← binopM call .add (← dispatch call (← binopM call .add (← binopM call .mul (← lit 153) (← (if (← binopM call .gt (← var "mon") (← lit 2)).truthy then (do call "__sr_minus" [← var "mon", ← lit 3]) else (do binopM call .add (← var "mon") (← lit 9))))) (← lit 2)) "div" [← lit 5]) (← var "day"), ← lit 1])
  call "__sr_minus" [← binopM call .add (← call "__sr_minus" [← binopM call .add (← binopM call .add (← binopM call .mul (← dispatch call (← var "y") "div" [← lit 400]) (← lit 146097)) (← binopM call .mul (← var "e") (← lit 365))) (← dispatch call (← var "e") "div" [← lit 4]), ← dispatch call (← var "e") "div" [← lit 100]]) (← var "n"), ← lit 719468]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.days_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.days».body = Time__sr.«self.days» call := by
  simp only [TimeLastDay.Time__sr.«self.days», Time__sr.«self.days», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.zone(off, colons)` を翻訳した Lean のコード。 -/
def Time__sr.«self.zone» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "off") "abs" [])
  dispatch call (← interp [← call "__sr_text" [← (if (← binopM call .lt (← var "off") (← lit 0)).truthy then (do strLit "-") else (do strLit "+"))], ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← var "a") "div" [← lit 3600]]], ← call "__sr_text" [← (if (← binopM call .eq (← var "colons") (← lit 0)).truthy then (do strLit "") else (do strLit ":"))], ← call "__sr_text" [← call "Time__sr.pad" [← binopM call .mod (← dispatch call (← var "a") "div" [← lit 60]) (← lit 60)]]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.zone_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.zone».body = Time__sr.«self.zone» call := by
  simp only [TimeLastDay.Time__sr.«self.zone», Time__sr.«self.zone», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.zone_field(off, minus, colons, pad, width)` を翻訳した Lean のコード。 -/
def Time__sr.«self.zone_field» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "off") "abs" [])
  let _ ← assign "sign" (← (if (← orM (do binopM call .lt (← var "off") (← lit 0)) (do var "minus")).truthy then (do strLit "-") else (do strLit "+")))
  let _ ← assign "m" (← call "Time__sr.pad" [← binopM call .mod (← dispatch call (← var "a") "div" [← lit 60]) (← lit 60)])
  let _ ← assign "s" (← call "Time__sr.pad" [← binopM call .mod (← var "a") (← lit 60)])
  let _ ← if (← binopM call .eq (← var "colons") (← lit 0)).truthy then (do
      assign "rest" (← var "m")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "colons") (← lit 1)).truthy then (do
      assign "rest" (← dispatch call (← interp [← strLit ":", ← call "__sr_text" [← var "m"]]) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "colons") (← lit 2)).truthy then (do
      assign "rest" (← dispatch call (← interp [← strLit ":", ← call "__sr_text" [← var "m"], ← strLit ":", ← call "__sr_text" [← var "s"]]) "%str_new" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "colons") (← lit 3)).truthy then (do
      assign "rest" (← (if (← binopM call .gt (← binopM call .mod (← var "a") (← lit 60)) (← lit 0)).truthy then (do interp [← strLit ":", ← call "__sr_text" [← var "m"], ← strLit ":", ← call "__sr_text" [← var "s"]]) else (do (if (← binopM call .gt (← binopM call .mod (← var "a") (← lit 3600)) (← lit 0)).truthy then (do interp [← strLit ":", ← call "__sr_text" [← var "m"]]) else (do strLit "")))))
    ) else (do
      pure .nil
    )
  let _ ← assign "w" (← call "__sr_minus" [← call "__sr_minus" [← var "width", ← dispatch call (← var "rest") "size" []], ← lit 1])
  let _ ← assign "h" (← call "__sr_to_s" [← dispatch call (← var "a") "div" [← lit 3600]])
  let _ ← if (← binopM call .eq (← var "pad") (← strLit "_")).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← interp [← call "__sr_text" [← var "sign"], ← call "__sr_text" [← dispatch call (← var "h") "%fresh" [← strLit "rjust", ← (if (← binopM call .gt (← var "w") (← lit 2)).truthy then (do var "w") else (do lit 2)), ← strLit "0"]], ← call "__sr_text" [← var "rest"]]) "%str_new" [])
    )
  binopM call .add (← dispatch call (← interp [← call "__sr_text" [← var "sign"], ← call "__sr_text" [← var "h"]]) "rjust" [← (if (← binopM call .gt (← var "w") (← lit 2)).truthy then (do binopM call .add (← var "w") (← lit 1)) else (do lit 3))]) (← var "rest")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.zone_field_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.zone_field».body = Time__sr.«self.zone_field» call := by
  simp only [TimeLastDay.Time__sr.«self.zone_field», Time__sr.«self.zone_field», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.float(s, n)` を翻訳した Lean のコード。 -/
def Time__sr.«self.float» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .lt (← dispatch call (← var "s") "abs" []) (← lit 4611686018)).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:the Float of a Time this far from 1970" []
    )
  binopM call .div (← binopM call .add (← binopM call .mul (← var "s") (← lit 1000000000)) (← var "n")) (← floatLitM 10000000000 (-1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.float_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.float».body = Time__sr.«self.float» call := by
  simp only [TimeLastDay.Time__sr.«self.float», Time__sr.«self.float», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.gap(s, n)` を翻訳した Lean のコード。 -/
def Time__sr.«self.gap» (call : Callee) : RubyM Value := do
  call "Time__sr.float" [← var "s", ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.gap_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.gap».body = Time__sr.«self.gap» call := by
  simp only [TimeLastDay.Time__sr.«self.gap», Time__sr.«self.gap», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.at_parts(s, n, r, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.at_parts» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .le (← dispatch call (← var "s") "abs" []) (← lit 4611686018427387904)).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a Time this far from 1970" []
    )
  newObj call "Time__sr_v" [← binopM call .add (← var "s") (← dispatch call (← var "n") "div" [← lit 1000000000]), ← binopM call .mod (← var "n") (← lit 1000000000), ← var "r", ← var "z", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.at_parts_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.at_parts».body = Time__sr.«self.at_parts» call := by
  simp only [TimeLastDay.Time__sr.«self.at_parts», Time__sr.«self.at_parts», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.split(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.split» (call : Callee) : RubyM Value := do
  let _ ← if (← (if (← isAM "Float" (← var "x")).truthy then (do notM (← binopM call .ge (← dispatch call (← var "x") "abs" []) (← floatLitM 10 14))) else (do (if (← isAM "Rational" (← var "x")).truthy then (do binopM call .lt (← dispatch call (← dispatch call (← dispatch call (← var "x") "numerator" []) "div" [← dispatch call (← var "x") "denominator" []]) "abs" []) (← lit 1000000000000000)) else (do binopM call .le (← dispatch call (← var "x") "abs" []) (← lit 4611686018427387904)))))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a Time this far from 1970" []
    )
  let _ ← if (← isAM "Integer" (← var "x")).truthy then (do
      returnM (← arrLit [← var "x", ← lit 0, (.bool false)])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Float" (← var "x")).truthy then (do
      returnM (← call "Time__sr.split_float" [← var "x"])
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← binopM call .mod (← dispatch call (← var "x") "numerator" []) (← dispatch call (← var "x") "denominator" []))
  let _ ← if (← binopM call .gt (← dispatch call (← var "x") "denominator" []) (← lit 1000000000)).truthy then (do
      dispatch call .nil "%oom:a Rational with a large denominator as a Time" []
    ) else (do
      pure .nil
    )
  arrLit [← dispatch call (← dispatch call (← var "x") "numerator" []) "div" [← dispatch call (← var "x") "denominator" []], ← dispatch call (← binopM call .mul (← var "n") (← lit 1000000000)) "div" [← dispatch call (← var "x") "denominator" []], ← binopM call .gt (← binopM call .mod (← binopM call .mul (← var "n") (← lit 1000000000)) (← dispatch call (← var "x") "denominator" [])) (← lit 0)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.split_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.split».body = Time__sr.«self.split» call := by
  simp only [TimeLastDay.Time__sr.«self.split», Time__sr.«self.split», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.split_float(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.split_float» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "x") "nan?" []).truthy then (do
      raiseCM "FloatDomainError" (← strLit "NaN")
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← dispatch call (← var "x") "abs" [])
  let _ ← assign "s" (← dispatch call (← var "a") "floor" [])
  let _ ← assign "m" (← binopM call .mul (← call "__sr_minus" [← var "a", ← var "s"]) (← floatLitM 90071992547409920 (-1)))
  let _ ← assign "k" (← dispatch call (← var "m") "floor" [])
  let _ ← assign "h" (← binopM call .mul (← dispatch call (← var "k") "div" [← lit 134217728]) (← lit 1000000000))
  let _ ← assign "low" (← binopM call .add (← binopM call .add (← binopM call .mul (← binopM call .mod (← var "h") (← lit 67108864)) (← lit 134217728)) (← binopM call .mul (← binopM call .mod (← var "k") (← lit 134217728)) (← lit 1000000000))) (← dispatch call (← binopM call .mul (← call "__sr_minus" [← var "m", ← var "k"]) (← lit 1000000000)) "floor" []))
  let _ ← assign "n" (← binopM call .add (← dispatch call (← var "h") "div" [← lit 67108864]) (← dispatch call (← var "low") "div" [← lit 9007199254740992]))
  let _ ← assign "r" (← orM (do binopM call .gt (← binopM call .mod (← var "low") (← lit 9007199254740992)) (← lit 0)) (do binopM call .gt (← var "m") (← var "k")))
  let _ ← if (← binopM call .ge (← var "x") (← lit 0)).truthy then (do
      returnM (← arrLit [← var "s", ← var "n", ← var "r"])
    ) else (do
      pure .nil
    )
  let _ ← if (← var "r").truthy then (do
      assign "n" (← binopM call .add (← var "n") (← lit 1))
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← var "n") (← lit 0)).truthy then
    arrLit [← dispatch call (← var "s") "-@" [], ← lit 0, ← var "r"]
  else
    arrLit [← call "__sr_minus" [← dispatch call (← var "s") "-@" [], ← lit 1], ← binopM call .sub (← lit 1000000000) (← var "n"), ← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.split_float_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.split_float».body = Time__sr.«self.split_float» call := by
  simp only [TimeLastDay.Time__sr.«self.split_float», Time__sr.«self.split_float», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.shift(z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.shift» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binopM call .eq (← var "z") (← symLit "utc")) (do isAM "Integer" (← var "z"))).truthy then (do
      returnM (← var "z")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "z")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:this value as an offset from UTC" []
    )
  let _ ← if (← orM (do orM (do binopM call .eq (← dispatch call (← var "z") "upcase" []) (← strLit "UTC")) (do binopM call .eq (← var "z") (← strLit "Z"))) (do binopM call .eq (← var "z") (← strLit "-00:00"))).truthy then (do
      returnM (← symLit "utc")
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[A-IK-Y]\\z") "%regexp" [← lit 0]]).truthy then (do
      returnM (← binopM call .mul (← (if (← binopM call .lt (← dispatch call (← var "z") "ord" []) (← lit 74)).truthy then (do call "__sr_minus" [← dispatch call (← var "z") "ord" [], ← lit 64]) else (do (if (← binopM call .lt (← dispatch call (← var "z") "ord" []) (← lit 78)).truthy then (do call "__sr_minus" [← dispatch call (← var "z") "ord" [], ← lit 65]) else (do binopM call .sub (← lit 77) (← dispatch call (← var "z") "ord" [])))))) (← lit 3600))
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "z") "end_with?" [← strLit "\n"]).truthy then (do
      dispatch call .nil "%oom:this String as an offset from UTC" []
    ) else (do
      pure .nil
    )
  let _ ← assign "ok" (← orM (do orM (do orM (do orM (do dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[-+]\\d\\d\\z") "%regexp" [← lit 0]]) (do dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[-+]\\d\\d[0-5]\\d\\z") "%regexp" [← lit 0]])) (do dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[-+]\\d\\d[0-5]\\d[0-5]\\d\\z") "%regexp" [← lit 0]])) (do dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[-+]\\d\\d:[0-5]\\d\\z") "%regexp" [← lit 0]])) (do dispatch call (← var "z") "match?" [← dispatch call (← strLit "\\A[-+]\\d\\d:[0-5]\\d:[0-5]\\d\\z") "%regexp" [← lit 0]]))
  let _ ← if (← var "ok").truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "\"+HH:MM\", \"-HH:MM\", \"UTC\" or \"A\"..\"I\",\"K\"..\"Z\" expected for utc_offset: ", ← call "__sr_text" [← var "z"]])
    )
  let _ ← assign "d" (← dispatch call (← dispatch call (← var "z") "delete" [← strLit ":"]) "%fresh" [← strLit "ljust", ← lit 7, ← strLit "0"])
  let _ ← assign "s" (← binopM call .add (← binopM call .add (← binopM call .mul (← dispatch call (← dispatch call (← var "d") "[]" [← lit 1, ← lit 2]) "to_i" []) (← lit 3600)) (← binopM call .mul (← dispatch call (← dispatch call (← var "d") "[]" [← lit 3, ← lit 2]) "to_i" []) (← lit 60))) (← dispatch call (← dispatch call (← var "d") "[]" [← lit 5, ← lit 2]) "to_i" []))
  let _ ← if (← andM (do binopM call .eq (← var "s") (← lit 0)) (do dispatch call (← var "z") "start_with?" [← strLit "-"])).truthy then (do
      dispatch call .nil "%oom:an offset of -00" []
    ) else (do
      pure .nil
    )
  if (← dispatch call (← var "z") "start_with?" [← strLit "-"]).truthy then
    dispatch call (← var "s") "-@" []
  else
    var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.shift_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.shift».body = Time__sr.«self.shift» call := by
  simp only [TimeLastDay.Time__sr.«self.shift», Time__sr.«self.shift», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.range(s)` を翻訳した Lean のコード。 -/
def Time__sr.«self.range» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binopM call .eq (← var "s") (← symLit "utc")) (do binopM call .lt (← dispatch call (← var "s") "abs" []) (← lit 86400))).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← strLit "utc_offset out of range")
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.range_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.range».body = Time__sr.«self.range» call := by
  simp only [TimeLastDay.Time__sr.«self.range», Time__sr.«self.range», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.whole(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.whole» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      dispatch call .nil "%oom:nil as a part of a Time" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Rational" (← var "x")) (do binopM call .lt (← var "x") (← lit 0))).truthy then (do
      dispatch call .nil "%oom:a negative fraction as a part of a Time" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do andM (do isAM "Float" (← var "x")) (do dispatch call (← var "x") "finite?" [])) (do isAM "Rational" (← var "x"))).truthy then (do
      returnM (← dispatch call (← var "x") "to_i" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "x")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:this value as a part of a Time" []
    )
  let _ ← if (← dispatch call (← var "x") "match?" [← dispatch call (← strLit "\\A[ -~]*\\z") "%regexp" [← lit 0]]).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:this String as a part of a Time" []
    )
  let _ ← if (← dispatch call (← var "x") "match?" [← dispatch call (← strLit "\\A *[-+]?[0-9]+(_[0-9]+)* *\\z") "%regexp" [← lit 0]]).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid value for Integer(): ", ← call "__sr_text" [← dispatch call (← var "x") "inspect" []]])
    )
  dispatch call (← dispatch call (← var "x") "delete" [← strLit "_ "]) "to_i" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.whole_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.whole».body = Time__sr.«self.whole» call := by
  simp only [TimeLastDay.Time__sr.«self.whole», Time__sr.«self.whole», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.month(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.month» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      returnM (← lit 1)
    ) else (do
      pure .nil
    )
  let _ ← assign "i" (← (if (← andM (do isAM "String" (← var "x")) (do binopM call .eq (← dispatch call (← var "x") "size" []) (← lit 3))).truthy then (do sendBlock call (← call "Time__sr.months" []) "index" [] (blockM ["m"] ["m"] (do
    binopM call .eq (← dispatch call (← dispatch call (← var "m") "[]" [← lit 0, ← lit 3]) "downcase" []) (← dispatch call (← var "x") "downcase" [])
  ))) else (do pure .nil)))
  if (← isAM "NilClass" (← var "i")).truthy then
    call "Time__sr.whole" [← var "x"]
  else
    binopM call .add (← var "i") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.month_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.month».body = Time__sr.«self.month» call := by
  simp only [TimeLastDay.Time__sr.«self.month», Time__sr.«self.month», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.part(xs, i, default)` を翻訳した Lean のコード。 -/
def Time__sr.«self.part» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← dispatch call (← var "xs") "[]" [← var "i"])).truthy then
    var "default"
  else
    call "Time__sr.whole" [← dispatch call (← var "xs") "[]" [← var "i"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.part_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.part».body = Time__sr.«self.part» call := by
  simp only [TimeLastDay.Time__sr.«self.part», Time__sr.«self.part», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.seconds(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.seconds» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      returnM (← arrLit [← lit 0, ← lit 0, (.bool false)])
    ) else (do
      pure .nil
    )
  if (← orM (do isAM "Float" (← var "x")) (do isAM "Rational" (← var "x"))).truthy then
    call "Time__sr.split" [← var "x"]
  else
    arrLit [← call "Time__sr.whole" [← var "x"], ← lit 0, (.bool false)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.seconds_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.seconds».body = Time__sr.«self.seconds» call := by
  simp only [TimeLastDay.Time__sr.«self.seconds», Time__sr.«self.seconds», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.fit(x, max)` を翻訳した Lean のコード。 -/
def Time__sr.«self.fit» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binopM call .lt (← var "x") (← lit 0)) (do binopM call .gt (← var "x") (← var "max"))).truthy then (do
      dispatch call .nil "%oom:a part of a Time far out of range" []
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.fit_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.fit».body = Time__sr.«self.fit» call := by
  simp only [TimeLastDay.Time__sr.«self.fit», Time__sr.«self.fit», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.fields(xs)` を翻訳した Lean のコード。 -/
def Time__sr.«self.fields» (call : Callee) : RubyM Value := do
  let _ ← assign "y" (← call "Time__sr.whole" [← dispatch call (← var "xs") "[]" [← lit 0]])
  let _ ← if (← binopM call .gt (← dispatch call (← var "y") "abs" []) (← lit 100000000000)).truthy then (do
      dispatch call .nil "%oom:a Time this far from 1970" []
    ) else (do
      pure .nil
    )
  let _ ← assign "m" (← call "Time__sr.fit" [← call "Time__sr.month" [← dispatch call (← var "xs") "[]" [← lit 1]], ← lit 15])
  let _ ← assign "d" (← call "Time__sr.fit" [← call "Time__sr.part" [← var "xs", ← lit 2, ← lit 1], ← lit 31])
  let _ ← assign "h" (← call "Time__sr.fit" [← call "Time__sr.part" [← var "xs", ← lit 3, ← lit 0], ← lit 31])
  let _ ← assign "mi" (← call "Time__sr.fit" [← call "Time__sr.part" [← var "xs", ← lit 4, ← lit 0], ← lit 63])
  let _ ← assign "s" (← call "Time__sr.seconds" [← dispatch call (← var "xs") "[]" [← lit 5]])
  let _ ← call "Time__sr.fit" [← dispatch call (← var "s") "[]" [← lit 0], ← lit 63]
  arrLit [← var "y", ← var "m", ← var "d", ← var "h", ← var "mi", ← dispatch call (← var "s") "[]" [← lit 0], ← dispatch call (← var "s") "[]" [← lit 1], ← dispatch call (← var "s") "[]" [← lit 2]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.fields_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.fields».body = Time__sr.«self.fields» call := by
  simp only [TimeLastDay.Time__sr.«self.fields», Time__sr.«self.fields», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.outside?(a)` を翻訳した Lean のコード。 -/
def Time__sr.«self.outside?» (call : Callee) : RubyM Value := do
  orM (do orM (do orM (do orM (do orM (do binopM call .lt (← dispatch call (← var "a") "[]" [← lit 1]) (← lit 1)) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 1]) (← lit 12))) (do binopM call .lt (← dispatch call (← var "a") "[]" [← lit 2]) (← lit 1))) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 24))) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 4]) (← lit 59))) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 5]) (← lit 60))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.outside?_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.outside?».body = Time__sr.«self.outside?» call := by
  simp only [TimeLastDay.Time__sr.«self.outside?», Time__sr.«self.outside?», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.build(a)` を翻訳した Lean のコード。 -/
def Time__sr.«self.build» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binopM call .lt (← dispatch call (← var "a") "[]" [← lit 1]) (← lit 1)) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 1]) (← lit 12))).truthy then (do
      raiseCM "ArgumentError" (← strLit "mon out of range")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← dispatch call (← var "a") "[]" [← lit 2]) (← lit 1)).truthy then (do
      raiseCM "ArgumentError" (← strLit "mday out of range")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 24)).truthy then (do
      raiseCM "ArgumentError" (← strLit "hour out of range")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 24)) (do orM (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 4]) (← lit 0)) (do binopM call .gt (← dispatch call (← var "a") "[]" [← lit 5]) (← lit 0)))).truthy then (do
      dispatch call .nil "%oom:a time after 24:00" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← dispatch call (← var "a") "[]" [← lit 4]) (← lit 59)).truthy then (do
      raiseCM "ArgumentError" (← strLit "min out of range")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← dispatch call (← var "a") "[]" [← lit 5]) (← lit 60)).truthy then (do
      raiseCM "ArgumentError" (← strLit "sec out of range")
    ) else (do
      pure .nil
    )
  arrLit [← binopM call .add (← binopM call .add (← binopM call .add (← binopM call .mul (← call "Time__sr.days" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "a") "[]" [← lit 1], ← dispatch call (← var "a") "[]" [← lit 2]]) (← lit 86400)) (← binopM call .mul (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 3600))) (← binopM call .mul (← dispatch call (← var "a") "[]" [← lit 4]) (← lit 60))) (← dispatch call (← var "a") "[]" [← lit 5]), ← dispatch call (← var "a") "[]" [← lit 6], ← dispatch call (← var "a") "[]" [← lit 7]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.build_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.build».body = Time__sr.«self.build» call := by
  simp only [TimeLastDay.Time__sr.«self.build», Time__sr.«self.build», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.spills?(a)` を翻訳した Lean のコード。 -/
def Time__sr.«self.spills?» (call : Callee) : RubyM Value := do
  binopM call .ne (← dispatch call (← call "Time__sr.civil" [← call "Time__sr.days" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "a") "[]" [← lit 1], ← dispatch call (← var "a") "[]" [← lit 2]]]) "[]" [← lit 2]) (← dispatch call (← var "a") "[]" [← lit 2])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.spills?_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.spills?».body = Time__sr.«self.spills?» call := by
  simp only [TimeLastDay.Time__sr.«self.spills?», Time__sr.«self.spills?», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.zoned(a, o)` を翻訳した Lean のコード。 -/
def Time__sr.«self.zoned» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do andM (do notM (← isAM "NilClass" (← var "o"))) (do binopM call .ne (← var "o") (← symLit "utc"))) (do binopM call .ge (← dispatch call (← var "o") "abs" []) (← lit 86400))) (do call "Time__sr.outside?" [← var "a"])).truthy then (do
      dispatch call .nil "%oom:Time.new with a part and an offset out of range" []
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← call "Time__sr.build" [← var "a"])
  let _ ← if (← isAM "NilClass" (← var "o")).truthy then (do
      pure .nil
    ) else (do
      call "Time__sr.range" [← var "o"]
    )
  let _ ← if (← andM (do binopM call .eq (← var "o") (← symLit "utc")) (do orM (do binopM call .eq (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 24)) (do binopM call .eq (← dispatch call (← var "a") "[]" [← lit 5]) (← lit 60)))).truthy then (do
      dispatch call .nil "%oom:Time.new in UTC with an hour or a second past its end" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "o"))) (do orM (do binopM call .eq (← var "o") (← symLit "utc")) (do binopM call .lt (← var "o") (← lit 0)))) (do call "Time__sr.spills?" [← var "a"])).truthy then (do
      dispatch call .nil "%oom:Time.new with a day past the end of its month" []
    ) else (do
      pure .nil
    )
  let _ ← assign "t" (← newObj call "Time__sr_v" [← call "__sr_minus" [← dispatch call (← var "s") "[]" [← lit 0], ← (if (← isAM "NilClass" (← var "o")).truthy then (do call "Time__sr.here" []) else (do (if (← binopM call .eq (← var "o") (← symLit "utc")).truthy then (do lit 0) else (do var "o"))))], ← dispatch call (← var "s") "[]" [← lit 1], ← dispatch call (← var "s") "[]" [← lit 2], ← var "o", .nil])
  if (← binopM call .eq (← var "o") (← symLit "utc")).truthy then
    dispatch call (← var "t") "__sr_time_new" []
  else
    var "t"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.zoned_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.zoned».body = Time__sr.«self.zoned» call := by
  simp only [TimeLastDay.Time__sr.«self.zoned», Time__sr.«self.zoned», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.make(xs, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.make» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 1)) (do isAM "String" (← dispatch call (← var "xs") "[]" [← lit 0]))).truthy then (do
      returnM (← call "Time__sr.parse" [← dispatch call (← var "xs") "[]" [← lit 0], ← var "z"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do dispatch call (← var "xs") "empty?" []) (do andM (do binopM call .gt (← dispatch call (← var "xs") "size" []) (← lit 7)) (do notM (← isAM "NilClass" (← var "z"))))).truthy then (do
      dispatch call .nil "%oom:Time.new with this number of arguments" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← dispatch call (← var "xs") "size" []) (← lit 7)).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← call "__sr_text" [← dispatch call (← var "xs") "size" []], ← strLit ", expected 0..7)"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 7)) (do notM (← isAM "NilClass" (← var "z")))).truthy then (do
      dispatch call .nil "%oom:Time.new with two offsets" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "z"))) (do isAM "String" (← dispatch call (← var "xs") "[]" [← lit 1]))) (do notM (← dispatch call (← dispatch call (← var "xs") "[]" [← lit 1]) "match?" [← dispatch call (← strLit "[0-9]") "%regexp" [← lit 0]]))).truthy then (do
      dispatch call .nil "%oom:Time.new with the name of a month and in:" []
    ) else (do
      pure .nil
    )
  let _ ← assign "o" (← (if (← binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 7)).truthy then (do dispatch call (← var "xs") "[]" [← lit 6]) else (do var "z")))
  let _ ← assign "a" (← call "Time__sr.fields" [← var "xs"])
  call "Time__sr.zoned" [← var "a", ← (if (← isAM "NilClass" (← var "o")).truthy then (do pure .nil) else (do call "Time__sr.shift" [← var "o"]))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.make_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.make».body = Time__sr.«self.make» call := by
  simp only [TimeLastDay.Time__sr.«self.make», Time__sr.«self.make», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.parse(s, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.parse» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← dispatch call (← var "s") "match" [← dispatch call (← strLit "\\A(\\d\\d\\d\\d)-(\\d\\d)-(\\d\\d)[ T](\\d\\d):(\\d\\d):(\\d\\d)(\\.(\\d+))?( ?(UTC|Z|[-+]([01]\\d|2[0-3]):[0-5]\\d))?\\z") "%regexp" [← lit 0]])
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "m")) (do andM (do notM (← isAM "NilClass" (← dispatch call (← var "m") "[]" [← lit 8]))) (do binopM call .gt (← dispatch call (← dispatch call (← var "m") "[]" [← lit 8]) "size" []) (← lit 9)))) (do binopM call .eq (← dispatch call (← var "m") "[]" [← lit 10]) (← strLit "-00:00"))).truthy then (do
      dispatch call .nil "%oom:Time.new with this String" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← dispatch call (← var "m") "[]" [← lit 10]))) (do notM (← isAM "NilClass" (← var "z")))).truthy then (do
      dispatch call .nil "%oom:Time.new with two offsets" []
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← call "Time__sr.fields" [← arrLit [← dispatch call (← var "m") "[]" [← lit 1], ← dispatch call (← var "m") "[]" [← lit 2], ← dispatch call (← var "m") "[]" [← lit 3], ← dispatch call (← var "m") "[]" [← lit 4], ← dispatch call (← var "m") "[]" [← lit 5], ← dispatch call (← var "m") "[]" [← lit 6]]])
  let _ ← if (← isAM "NilClass" (← dispatch call (← var "m") "[]" [← lit 8])).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← var "a") "[]=" [← lit 6, ← dispatch call (← dispatch call (← dispatch call (← var "m") "[]" [← lit 8]) "ljust" [← lit 9, ← strLit "0"]) "to_i" []]
    )
  let _ ← assign "o" (← (if (← isAM "NilClass" (← dispatch call (← var "m") "[]" [← lit 10])).truthy then (do var "z") else (do dispatch call (← var "m") "[]" [← lit 10])))
  call "Time__sr.zoned" [← var "a", ← (if (← isAM "NilClass" (← var "o")).truthy then (do pure .nil) else (do call "Time__sr.shift" [← var "o"]))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.parse_eq» (call : Callee) : denote call TimeLastDay.Time__sr.«self.parse».body = Time__sr.«self.parse» call := by
  simp only [TimeLastDay.Time__sr.«self.parse», Time__sr.«self.parse», denote_unfold] <;> rfl

/-- `def last_day(year)` を翻訳した Lean のコード（引数はローカル変数 `year`）。 -/
def «last_day» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_minus" [← call "Time__sr.make" [← arrLit [← var "year", ← lit 3, ← lit 1, ← lit 0, ← lit 0, ← lit 0, ← strLit "+09:00"], .nil], ← lit 86400]) "strftime" [← strLit "%d"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «last_day_eq» (call : Callee) : denote call TimeLastDay.«last_day».body = «last_day» call := by
  simp only [TimeLastDay.«last_day», «last_day», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TimeLastDay.Code
