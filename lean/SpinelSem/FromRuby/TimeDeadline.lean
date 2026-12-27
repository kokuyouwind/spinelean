-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/time_deadline.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.TimeDeadline

open SpinelSem

/-- `class Time__sr_parts` の `def initialize(s, n, r, z, f, w)` -/
def Time__sr_parts.«initialize» : MethodDef where
  name := "initialize"
  params := ["s", "n", "r", "z", "f", "w"]
  body := (.seq (.ivarSet "@s" (.var "s")) (.seq (.ivarSet "@n" (.var "n")) (.seq (.ivarSet "@r" (.var "r")) (.seq (.ivarSet "@z" (.var "z")) (.seq (.ivarSet "@f" (.var "f")) (.ivarSet "@w" (.var "w")))))))

/-- `class Time__sr_parts` の `def s()` -/
def Time__sr_parts.«s» : MethodDef where
  name := "s"
  params := []
  body := (.ivar "@s")

/-- `class Time__sr_parts` の `def n()` -/
def Time__sr_parts.«n» : MethodDef where
  name := "n"
  params := []
  body := (.ivar "@n")

/-- `class Time__sr_parts` の `def r()` -/
def Time__sr_parts.«r» : MethodDef where
  name := "r"
  params := []
  body := (.ivar "@r")

/-- `class Time__sr_parts` の `def z()` -/
def Time__sr_parts.«z» : MethodDef where
  name := "z"
  params := []
  body := (.ivar "@z")

/-- `class Time__sr_parts` の `def f()` -/
def Time__sr_parts.«f» : MethodDef where
  name := "f"
  params := []
  body := (.ivar "@f")

/-- `class Time__sr_parts` の `def w()` -/
def Time__sr_parts.«w» : MethodDef where
  name := "w"
  params := []
  body := (.ivar "@w")

/-- `class Time__sr_parts` -/
def «Time__sr_parts» : ClassDef where
  name := "Time__sr_parts"
  members := [.defn Time__sr_parts.«initialize», .defn Time__sr_parts.«s», .defn Time__sr_parts.«n», .defn Time__sr_parts.«r», .defn Time__sr_parts.«z», .defn Time__sr_parts.«f», .defn Time__sr_parts.«w», .writer "%frozen"]

/-- `class Time__sr_v` の `def initialize(*xs)` -/
def Time__sr_v.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ite (.andOp (.opCall .eq (.send (.var "xs") "size" []) (.int 1)) (.isA (.send (.var "xs") "[]" [(.int 0)]) "Time__sr_parts")) (.send .self "__sr_time_set" [(.send (.var "xs") "[]" [(.int 0)])]) (.send .self "__sr_time_init" [(.call "__sr_plus" [(.arr []), (.send .nil "%conv" [(.str "Array"), (.var "xs")])])]))
  rest := some "xs"

/-- `class Time__sr_v` の `def __sr_time_set(x)` -/
def Time__sr_v.«__sr_time_set» : MethodDef where
  name := "__sr_time_set"
  params := ["x"]
  body := (.seq (.ivarSet "@__sr_s" (.send (.var "x") "s" [])) (.seq (.ivarSet "@__sr_n" (.send (.var "x") "n" [])) (.seq (.ivarSet "@__sr_r" (.send (.var "x") "r" [])) (.seq (.ivarSet "@__sr_z" (.send (.var "x") "z" [])) (.seq (.ivarSet "@__sr_f" (.send (.var "x") "f" [])) (.seq (.ivarSet "@__sr_w" (.send (.var "x") "w" [])) .self))))))

/-- `class Time__sr_v` の `def __sr_time_parts()` -/
def Time__sr_v.«__sr_time_parts» : MethodDef where
  name := "__sr_time_parts"
  params := []
  body := (.new "Time__sr_parts" [(.ivar "@__sr_s"), (.ivar "@__sr_n"), (.ivar "@__sr_r"), (.ivar "@__sr_z"), (.ivar "@__sr_f"), (.ivar "@__sr_w")])

/-- `class Time__sr_v` の `def __sr_time_init(xs)` -/
def Time__sr_v.«__sr_time_init» : MethodDef where
  name := "__sr_time_init"
  params := ["xs"]
  body := (.send .nil "%oom:Time.new of a class that is not known from the source" [])

/-- `class Time__sr_v` の `def __sr_time_s()` -/
def Time__sr_v.«__sr_time_s» : MethodDef where
  name := "__sr_time_s"
  params := []
  body := (.ivar "@__sr_s")

/-- `class Time__sr_v` の `def __sr_time_n()` -/
def Time__sr_v.«__sr_time_n» : MethodDef where
  name := "__sr_time_n"
  params := []
  body := (.ivar "@__sr_n")

/-- `class Time__sr_v` の `def __sr_time_r()` -/
def Time__sr_v.«__sr_time_r» : MethodDef where
  name := "__sr_time_r"
  params := []
  body := (.ivar "@__sr_r")

/-- `class Time__sr_v` の `def __sr_time_z()` -/
def Time__sr_v.«__sr_time_z» : MethodDef where
  name := "__sr_time_z"
  params := []
  body := (.ivar "@__sr_z")

/-- `class Time__sr_v` の `def __sr_time_f()` -/
def Time__sr_v.«__sr_time_f» : MethodDef where
  name := "__sr_time_f"
  params := []
  body := (.ivar "@__sr_f")

/-- `class Time__sr_v` の `def __sr_time_off()` -/
def Time__sr_v.«__sr_time_off» : MethodDef where
  name := "__sr_time_off"
  params := []
  body := (.seq (.ite (.isA (.ivar "@__sr_z") "NilClass") (.ret (.call "Time__sr.here" [])) .nil) (.ite (.opCall .eq (.ivar "@__sr_z") (.sym "utc")) (.int 0) (.ivar "@__sr_z")))

/-- `class Time__sr_v` の `def __sr_time_day()` -/
def Time__sr_v.«__sr_time_day» : MethodDef where
  name := "__sr_time_day"
  params := []
  body := (.send (.call "__sr_plus" [(.send .self "__sr_time_s" []), (.send .self "__sr_time_off" [])]) "div" [(.int 86400)])

/-- `class Time__sr_v` の `def __sr_time_clock()` -/
def Time__sr_v.«__sr_time_clock» : MethodDef where
  name := "__sr_time_clock"
  params := []
  body := (.opCall .mod (.call "__sr_plus" [(.send .self "__sr_time_s" []), (.send .self "__sr_time_off" [])]) (.int 86400))

/-- `class Time__sr_v` の `def __sr_time_civil()` -/
def Time__sr_v.«__sr_time_civil» : MethodDef where
  name := "__sr_time_civil"
  params := []
  body := (.call "Time__sr.civil" [(.send .self "__sr_time_day" [])])

/-- `class Time__sr_v` の `def __sr_time_exact()` -/
def Time__sr_v.«__sr_time_exact» : MethodDef where
  name := "__sr_time_exact"
  params := []
  body := (.seq (.ite (.ivar "@__sr_r") (.send .nil "%oom:a Time with a fraction below the nanosecond" []) .nil) (.ivar "@__sr_n"))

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

/-- `class Time__sr_v` の `def to_i()` -/
def Time__sr_v.«to_i» : MethodDef where
  name := "to_i"
  params := []
  body := (.send .self "__sr_time_s" [])

/-- `class Time__sr_v` の `def __sr_time_move(z)` -/
def Time__sr_v.«__sr_time_move» : MethodDef where
  name := "__sr_time_move"
  params := ["z"]
  body := (.seq (.ite (.send .nil "%conv" [(.str "%frozen?"), .self]) (.send .nil "%oom:changing the time zone of a frozen Time" []) .nil) (.seq (.ivarSet "@__sr_z" (.var "z")) .self))

/-- `class Time__sr_v` の `def utc()` -/
def Time__sr_v.«utc» : MethodDef where
  name := "utc"
  params := []
  body := (.ite (.opCall .eq (.ivar "@__sr_z") (.sym "utc")) .self (.send .self "__sr_time_move" [(.sym "utc")]))

/-- `class Time__sr_v` の `def __sr_time_with(z)` -/
def Time__sr_v.«__sr_time_with» : MethodDef where
  name := "__sr_time_with"
  params := ["z"]
  body := (.send (.send .nil "%conv" [(.str "%class"), .self]) "__sr_time_into" [(.call "Time__sr.raw" [(.ivar "@__sr_s"), (.ivar "@__sr_n"), (.ivar "@__sr_r"), (.var "z"), (.ivar "@__sr_f")])])

/-- `class Time__sr_v` の `def __sr_time_shift(x, sign)` -/
def Time__sr_v.«__sr_time_shift» : MethodDef where
  name := "__sr_time_shift"
  params := ["x", "sign"]
  body := (.seq (.ite (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "String")) (.raiseC "TypeError" (.interp [(.str "can't convert "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " into an exact number")])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.isA (.var "x") "Rational")) .nil (.send .nil "%oom:adding this value to a Time" [])) (.seq (.assign "a" (.call "Time__sr.split" [(.var "x")])) (.seq (.ite (.andOp (.ivar "@__sr_r") (.send (.var "a") "[]" [(.int 2)])) (.send .nil "%oom:adding two fractions below the nanosecond" []) .nil) (.seq (.ite (.opCall .gt (.var "sign") (.int 0)) (.ret (.call "Time__sr.at_parts" [(.call "__sr_plus" [(.send .self "__sr_time_s" []), (.send (.var "a") "[]" [(.int 0)])]), (.call "__sr_plus" [(.ivar "@__sr_n"), (.send (.var "a") "[]" [(.int 1)])]), (.orOp (.ivar "@__sr_r") (.send (.var "a") "[]" [(.int 2)])), (.ivar "@__sr_z")])) .nil) (.seq (.assign "b" (.ite (.orOp (.send (.var "a") "[]" [(.int 2)]) (.ivar "@__sr_r")) (.int 1) (.int 0))) (.seq (.ite (.send (.var "a") "[]" [(.int 2)]) .nil (.ret (.call "Time__sr.at_parts" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "a") "[]" [(.int 0)])]), (.call "__sr_minus" [(.ivar "@__sr_n"), (.send (.var "a") "[]" [(.int 1)])]), (.ivar "@__sr_r"), (.ivar "@__sr_z")]))) (.call "Time__sr.at_parts" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "a") "[]" [(.int 0)])]), (.call "__sr_minus" [(.call "__sr_minus" [(.ivar "@__sr_n"), (.send (.var "a") "[]" [(.int 1)])]), (.var "b")]), (.bool true), (.ivar "@__sr_z")]))))))))

/-- `class Time__sr_v` の `def __sr_op_plus(x)` -/
def Time__sr_v.«__sr_op_plus» : MethodDef where
  name := "__sr_op_plus"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Time__sr_v") (.send .nil "%oom:Time + Time" []) .nil) (.send .self "__sr_time_shift" [(.var "x"), (.int 1)]))

/-- `class Time__sr_v` の `def __sr_op_minus(x)` -/
def Time__sr_v.«__sr_op_minus» : MethodDef where
  name := "__sr_op_minus"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "Time__sr_v") (.ret (.call "Time__sr.gap" [(.call "__sr_minus" [(.send .self "__sr_time_s" []), (.send (.var "x") "__sr_time_s" [])]), (.call "__sr_minus" [(.send .self "__sr_time_exact" []), (.send (.var "x") "__sr_time_exact" [])])])) .nil) (.send .self "__sr_time_shift" [(.var "x"), (.int (-1))]))

/-- `class Time__sr_v` の `def __sr_time_compare(x)` -/
def Time__sr_v.«__sr_time_compare» : MethodDef where
  name := "__sr_time_compare"
  params := ["x"]
  body := (.seq (.ite (.opCall .eq (.send .self "__sr_time_s" []) (.send (.var "x") "__sr_time_s" [])) .nil (.ret (.send (.send .self "__sr_time_s" []) "<=>" [(.send (.var "x") "__sr_time_s" [])]))) (.seq (.ite (.opCall .eq (.ivar "@__sr_n") (.send (.var "x") "__sr_time_n" [])) .nil (.ret (.send (.ivar "@__sr_n") "<=>" [(.send (.var "x") "__sr_time_n" [])]))) (.seq (.ite (.andOp (.notOp (.ivar "@__sr_r")) (.notOp (.send (.var "x") "__sr_time_r" []))) (.ret (.int 0)) .nil) (.seq (.ite (.send (.var "x") "__sr_time_r" []) .nil (.ret (.int 1))) (.seq (.ite (.ivar "@__sr_r") .nil (.ret (.int (-1)))) (.seq (.ite (.orOp (.send .nil "%conv" [(.str "%same"), .self, (.var "x")]) (.andOp (.notOp (.isA (.ivar "@__sr_f") "NilClass")) (.opCall .eq (.ivar "@__sr_f") (.send (.var "x") "__sr_time_f" [])))) (.ret (.int 0)) .nil) (.send .nil "%oom:comparing two fractions below the nanosecond" [])))))))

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
  body := (.interp [(.call "__sr_text" [(.call "Time__sr.year4" [(.send .self "year" [])])]), (.str "-"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "month" [])])]), (.str "-"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "day" [])])])])

/-- `class Time__sr_v` の `def __sr_time_time()` -/
def Time__sr_v.«__sr_time_time» : MethodDef where
  name := "__sr_time_time"
  params := []
  body := (.interp [(.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "hour" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "min" [])])]), (.str ":"), (.call "__sr_text" [(.call "Time__sr.pad" [(.send .self "sec" [])])])])

/-- `class Time__sr_v` の `def __sr_op_to_s()` -/
def Time__sr_v.«__sr_op_to_s» : MethodDef where
  name := "__sr_op_to_s"
  params := []
  body := (.interp [(.call "__sr_text" [(.send .self "__sr_time_date" [])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_time" [])]), (.str " "), (.call "__sr_text" [(.ite (.opCall .eq (.ivar "@__sr_z") (.sym "utc")) (.str "UTC") (.call "Time__sr.zone" [(.send .self "__sr_time_off" []), (.int 0)]))])])

/-- `class Time__sr_v` の `def __sr_time_fraction()` -/
def Time__sr_v.«__sr_time_fraction» : MethodDef where
  name := "__sr_time_fraction"
  params := []
  body := (.seq (.ite (.opCall .eq (.send .self "__sr_time_exact" []) (.int 0)) (.ret (.str "")) .nil) (.seq (.assign "s" (.send (.call "__sr_to_s" [(.ivar "@__sr_n")]) "rjust" [(.int 9), (.str "0")])) (.seq (.whileLoop (.send (.var "s") "end_with?" [(.str "0")]) (.assign "s" (.send (.var "s") "[]" [(.int 0), (.call "__sr_minus" [(.send (.var "s") "size" []), (.int 1)])]))) (.interp [(.str "."), (.call "__sr_text" [(.var "s")])]))))

/-- `class Time__sr_v` の `def inspect()` -/
def Time__sr_v.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.seq (.assign "o" (.send .self "__sr_time_off" [])) (.seq (.assign "z" (.ite (.opCall .eq (.ivar "@__sr_z") (.sym "utc")) (.str "UTC") (.interp [(.call "__sr_text" [(.call "Time__sr.zone" [(.var "o"), (.int 0)])]), (.call "__sr_text" [(.ite (.opCall .eq (.opCall .mod (.var "o") (.int 60)) (.int 0)) (.str "") (.call "Time__sr.pad" [(.opCall .mod (.send (.var "o") "abs" []) (.int 60))]))])]))) (.interp [(.call "__sr_text" [(.send .self "__sr_time_date" [])]), (.str " "), (.call "__sr_text" [(.send .self "__sr_time_time" [])]), (.call "__sr_text" [(.send .self "__sr_time_fraction" [])]), (.str " "), (.call "__sr_text" [(.var "z")])])))

/-- `class Time__sr_v` の `def self.__sr_time_into(t)` -/
def Time__sr_v.«self.__sr_time_into» : MethodDef where
  name := "__sr_time_into"
  params := ["t"]
  body := (.new "Time__sr_v" [(.send (.var "t") "__sr_time_parts" [])])

/-- `class Time__sr_v` の `def self.at(*xs)` -/
def Time__sr_v.«self.at» : MethodDef where
  name := "at"
  params := []
  body := (.call "Time__sr_v.__sr_time_into" [(.call "Time__sr.at_list" [(.var "xs"), (.sym "keep")])])
  rest := some "xs"

/-- `class Time__sr_v` の `def self.utc(*xs)` -/
def Time__sr_v.«self.utc» : MethodDef where
  name := "utc"
  params := []
  body := (.call "Time__sr_v.__sr_time_into" [(.call "Time__sr.utc" [(.var "xs")])])
  rest := some "xs"

/-- `class Time__sr_v` -/
def «Time__sr_v» : ClassDef where
  name := "Time__sr_v"
  members := [.defn Time__sr_v.«initialize», .defn Time__sr_v.«__sr_time_set», .defn Time__sr_v.«__sr_time_parts», .defn Time__sr_v.«__sr_time_init», .defn Time__sr_v.«__sr_time_s», .defn Time__sr_v.«__sr_time_n», .defn Time__sr_v.«__sr_time_r», .defn Time__sr_v.«__sr_time_z», .defn Time__sr_v.«__sr_time_f», .defn Time__sr_v.«__sr_time_off», .defn Time__sr_v.«__sr_time_day», .defn Time__sr_v.«__sr_time_clock», .defn Time__sr_v.«__sr_time_civil», .defn Time__sr_v.«__sr_time_exact», .defn Time__sr_v.«year», .defn Time__sr_v.«month», .defn Time__sr_v.«day», .defn Time__sr_v.«hour», .defn Time__sr_v.«min», .defn Time__sr_v.«sec», .defn Time__sr_v.«to_i», .defn Time__sr_v.«__sr_time_move», .defn Time__sr_v.«utc», .defn Time__sr_v.«__sr_time_with», .defn Time__sr_v.«__sr_time_shift», .defn Time__sr_v.«__sr_op_plus», .defn Time__sr_v.«__sr_op_minus», .defn Time__sr_v.«__sr_time_compare», .defn Time__sr_v.«<=>», .defn Time__sr_v.«eql?», .defn Time__sr_v.«hash», .defn Time__sr_v.«__sr_time_date», .defn Time__sr_v.«__sr_time_time», .defn Time__sr_v.«__sr_op_to_s», .defn Time__sr_v.«__sr_time_fraction», .defn Time__sr_v.«inspect», .writer "%frozen"]
  includes := ["Comparable"]
  smethods := [Time__sr_v.«self.__sr_time_into», Time__sr_v.«self.at», Time__sr_v.«self.utc»]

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

/-- `def __sr_join(r, a)` -/
def «__sr_join» : MethodDef where
  name := "__sr_join"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Array") (.send (.sendBlock (.var "r") "map" [] ["v"] ["v"] (.ite (.isA (.var "v") "Array") (.call "__sr_join" [(.var "v"), (.var "a")]) (.call "__sr_text" [(.var "v")]))) "join" [(.var "a")]) (.send (.var "r") "join" [(.var "a")]))

/-- `def __sr_plus(r, a)` -/
def «__sr_plus» : MethodDef where
  name := "__sr_plus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Time__sr_v") (.send (.var "r") "__sr_op_plus" [(.var "a")]) (.opCall .add (.var "r") (.var "a")))

/-- `def __sr_minus(r, a)` -/
def «__sr_minus» : MethodDef where
  name := "__sr_minus"
  params := ["r", "a"]
  body := (.ite (.isA (.var "r") "Time__sr_v") (.send (.var "r") "__sr_op_minus" [(.var "a")]) (.opCall .sub (.var "r") (.var "a")))

/-- `def __sr_show(r)` -/
def «__sr_show» : MethodDef where
  name := "__sr_show"
  params := ["r"]
  body := (.ite (.isA (.var "r") "Array") (.sendBlock (.var "r") "map" [] ["v"] ["v"] (.call "__sr_show" [(.var "v")])) (.call "__sr_text" [(.var "r")]))

/-- `module Time__sr` の `def self.months()` -/
def Time__sr.«self.months» : MethodDef where
  name := "months"
  params := []
  body := (.arr [(.str "January"), (.str "February"), (.str "March"), (.str "April"), (.str "May"), (.str "June"), (.str "July"), (.str "August"), (.str "September"), (.str "October"), (.str "November"), (.str "December")])

/-- `module Time__sr` の `def self.here()` -/
def Time__sr.«self.here» : MethodDef where
  name := "here"
  params := []
  body := (.const "$%zone")

/-- `module Time__sr` の `def self.pad(x)` -/
def Time__sr.«self.pad» : MethodDef where
  name := "pad"
  params := ["x"]
  body := (.send (.call "__sr_to_s" [(.var "x")]) "rjust" [(.int 2), (.str "0")])

/-- `module Time__sr` の `def self.year4(y)` -/
def Time__sr.«self.year4» : MethodDef where
  name := "year4"
  params := ["y"]
  body := (.ite (.opCall .lt (.var "y") (.int 0)) (.interp [(.str "-"), (.call "__sr_text" [(.send (.call "__sr_to_s" [(.send (.var "y") "-@" [])]) "rjust" [(.int 4), (.str "0")])])]) (.send (.call "__sr_to_s" [(.var "y")]) "rjust" [(.int 4), (.str "0")]))

/-- `module Time__sr` の `def self.civil(day)` -/
def Time__sr.«self.civil» : MethodDef where
  name := "civil"
  params := ["day"]
  body := (.seq (.assign "z" (.call "__sr_plus" [(.var "day"), (.int 719468)])) (.seq (.assign "era" (.send (.var "z") "div" [(.int 146097)])) (.seq (.assign "d" (.opCall .mod (.var "z") (.int 146097))) (.seq (.assign "y" (.send (.call "__sr_minus" [(.call "__sr_plus" [(.call "__sr_minus" [(.var "d"), (.send (.var "d") "div" [(.int 1460)])]), (.send (.var "d") "div" [(.int 36524)])]), (.send (.var "d") "div" [(.int 146096)])]) "div" [(.int 365)])) (.seq (.assign "n" (.call "__sr_minus" [(.var "d"), (.call "__sr_minus" [(.call "__sr_plus" [(.opCall .mul (.int 365) (.var "y")), (.send (.var "y") "div" [(.int 4)])]), (.send (.var "y") "div" [(.int 100)])])])) (.seq (.assign "m" (.send (.call "__sr_plus" [(.opCall .mul (.int 5) (.var "n")), (.int 2)]) "div" [(.int 153)])) (.seq (.assign "mon" (.ite (.opCall .lt (.var "m") (.int 10)) (.call "__sr_plus" [(.var "m"), (.int 3)]) (.call "__sr_minus" [(.var "m"), (.int 9)]))) (.arr [(.call "__sr_plus" [(.call "__sr_plus" [(.var "y"), (.opCall .mul (.var "era") (.int 400))]), (.ite (.opCall .le (.var "mon") (.int 2)) (.int 1) (.int 0))]), (.var "mon"), (.call "__sr_plus" [(.call "__sr_minus" [(.var "n"), (.send (.call "__sr_plus" [(.opCall .mul (.int 153) (.var "m")), (.int 2)]) "div" [(.int 5)])]), (.int 1)])]))))))))

/-- `module Time__sr` の `def self.days(year, mon, day)` -/
def Time__sr.«self.days» : MethodDef where
  name := "days"
  params := ["year", "mon", "day"]
  body := (.seq (.assign "y" (.ite (.opCall .le (.var "mon") (.int 2)) (.call "__sr_minus" [(.var "year"), (.int 1)]) (.var "year"))) (.seq (.assign "e" (.opCall .mod (.var "y") (.int 400))) (.seq (.assign "n" (.call "__sr_minus" [(.call "__sr_plus" [(.send (.call "__sr_plus" [(.opCall .mul (.int 153) (.ite (.opCall .gt (.var "mon") (.int 2)) (.call "__sr_minus" [(.var "mon"), (.int 3)]) (.call "__sr_plus" [(.var "mon"), (.int 9)]))), (.int 2)]) "div" [(.int 5)]), (.var "day")]), (.int 1)])) (.call "__sr_minus" [(.call "__sr_plus" [(.call "__sr_minus" [(.call "__sr_plus" [(.call "__sr_plus" [(.opCall .mul (.send (.var "y") "div" [(.int 400)]) (.int 146097)), (.opCall .mul (.var "e") (.int 365))]), (.send (.var "e") "div" [(.int 4)])]), (.send (.var "e") "div" [(.int 100)])]), (.var "n")]), (.int 719468)]))))

/-- `module Time__sr` の `def self.zone(off, colons)` -/
def Time__sr.«self.zone» : MethodDef where
  name := "zone"
  params := ["off", "colons"]
  body := (.seq (.assign "a" (.send (.var "off") "abs" [])) (.interp [(.call "__sr_text" [(.ite (.opCall .lt (.var "off") (.int 0)) (.str "-") (.str "+"))]), (.call "__sr_text" [(.call "Time__sr.pad" [(.send (.var "a") "div" [(.int 3600)])])]), (.call "__sr_text" [(.ite (.opCall .eq (.var "colons") (.int 0)) (.str "") (.str ":"))]), (.call "__sr_text" [(.call "Time__sr.pad" [(.opCall .mod (.send (.var "a") "div" [(.int 60)]) (.int 60))])])]))

/-- `module Time__sr` の `def self.float(s, n)` -/
def Time__sr.«self.float» : MethodDef where
  name := "float"
  params := ["s", "n"]
  body := (.seq (.ite (.opCall .lt (.send (.var "s") "abs" []) (.int 4611686018)) .nil (.send .nil "%oom:the Float of a Time this far from 1970" [])) (.opCall .div (.call "__sr_plus" [(.opCall .mul (.var "s") (.int 1000000000)), (.var "n")]) (.float 10000000000 (-1))))

/-- `module Time__sr` の `def self.gap(s, n)` -/
def Time__sr.«self.gap» : MethodDef where
  name := "gap"
  params := ["s", "n"]
  body := (.call "Time__sr.float" [(.var "s"), (.var "n")])

/-- `module Time__sr` の `def self.at_parts(s, n, r, z)` -/
def Time__sr.«self.at_parts» : MethodDef where
  name := "at_parts"
  params := ["s", "n", "r", "z"]
  body := (.seq (.ite (.opCall .le (.send (.var "s") "abs" []) (.int 4611686018427387904)) .nil (.send .nil "%oom:a Time this far from 1970" [])) (.call "Time__sr.raw" [(.call "__sr_plus" [(.var "s"), (.send (.var "n") "div" [(.int 1000000000)])]), (.opCall .mod (.var "n") (.int 1000000000)), (.var "r"), (.var "z"), .nil]))

/-- `module Time__sr` の `def self.split(x)` -/
def Time__sr.«self.split» : MethodDef where
  name := "split"
  params := ["x"]
  body := (.seq (.ite (.ite (.isA (.var "x") "Float") (.notOp (.opCall .ge (.send (.var "x") "abs" []) (.float 10 14))) (.ite (.isA (.var "x") "Rational") (.opCall .lt (.send (.send (.send (.var "x") "numerator" []) "div" [(.send (.var "x") "denominator" [])]) "abs" []) (.int 1000000000000000)) (.opCall .le (.send (.var "x") "abs" []) (.int 4611686018427387904)))) .nil (.send .nil "%oom:a Time this far from 1970" [])) (.seq (.ite (.isA (.var "x") "Integer") (.ret (.arr [(.var "x"), (.int 0), (.bool false)])) .nil) (.seq (.ite (.isA (.var "x") "Float") (.ret (.call "Time__sr.split_float" [(.var "x")])) .nil) (.seq (.assign "n" (.opCall .mod (.send (.var "x") "numerator" []) (.send (.var "x") "denominator" []))) (.seq (.ite (.opCall .gt (.send (.var "x") "denominator" []) (.int 1000000000)) (.send .nil "%oom:a Rational with a large denominator as a Time" []) .nil) (.arr [(.send (.send (.var "x") "numerator" []) "div" [(.send (.var "x") "denominator" [])]), (.send (.opCall .mul (.var "n") (.int 1000000000)) "div" [(.send (.var "x") "denominator" [])]), (.opCall .gt (.opCall .mod (.opCall .mul (.var "n") (.int 1000000000)) (.send (.var "x") "denominator" [])) (.int 0))]))))))

/-- `module Time__sr` の `def self.split_float(x)` -/
def Time__sr.«self.split_float» : MethodDef where
  name := "split_float"
  params := ["x"]
  body := (.seq (.ite (.send (.var "x") "nan?" []) (.raiseC "FloatDomainError" (.str "NaN")) .nil) (.seq (.assign "a" (.send (.var "x") "abs" [])) (.seq (.assign "s" (.send (.var "a") "floor" [])) (.seq (.assign "m" (.opCall .mul (.call "__sr_minus" [(.var "a"), (.var "s")]) (.float 90071992547409920 (-1)))) (.seq (.assign "k" (.send (.var "m") "floor" [])) (.seq (.assign "h" (.opCall .mul (.send (.var "k") "div" [(.int 134217728)]) (.int 1000000000))) (.seq (.assign "low" (.call "__sr_plus" [(.call "__sr_plus" [(.opCall .mul (.opCall .mod (.var "h") (.int 67108864)) (.int 134217728)), (.opCall .mul (.opCall .mod (.var "k") (.int 134217728)) (.int 1000000000))]), (.send (.opCall .mul (.call "__sr_minus" [(.var "m"), (.var "k")]) (.int 1000000000)) "floor" [])])) (.seq (.assign "n" (.call "__sr_plus" [(.send (.var "h") "div" [(.int 67108864)]), (.send (.var "low") "div" [(.int 9007199254740992)])])) (.seq (.assign "r" (.orOp (.opCall .gt (.opCall .mod (.var "low") (.int 9007199254740992)) (.int 0)) (.opCall .gt (.var "m") (.var "k")))) (.seq (.ite (.opCall .ge (.var "x") (.int 0)) (.ret (.arr [(.var "s"), (.var "n"), (.var "r")])) .nil) (.seq (.ite (.var "r") (.assign "n" (.call "__sr_plus" [(.var "n"), (.int 1)])) .nil) (.ite (.opCall .eq (.var "n") (.int 0)) (.arr [(.send (.var "s") "-@" []), (.int 0), (.var "r")]) (.arr [(.call "__sr_minus" [(.send (.var "s") "-@" []), (.int 1)]), (.opCall .sub (.int 1000000000) (.var "n")), (.var "r")])))))))))))))

/-- `module Time__sr` の `def self.at(x, z)` -/
def Time__sr.«self.at» : MethodDef where
  name := "at"
  params := ["x", "z"]
  body := (.seq (.ite (.isA (.var "x") "Time__sr_v") (.ret (.send (.var "x") "__sr_time_with" [(.ite (.opCall .eq (.var "z") (.sym "keep")) (.send (.var "x") "__sr_time_z" []) (.var "z"))])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "x") "NilClass") (.isA (.var "x") "String")) (.isA (.var "x") "Symbol")) (.raiseC "TypeError" (.interp [(.str "can't convert "), (.call "__sr_text" [(.send .nil "%conv" [(.str "%class"), (.var "x")])]), (.str " into an exact number")])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "x") "Integer") (.isA (.var "x") "Float")) (.isA (.var "x") "Rational")) .nil (.send .nil "%oom:Time.at with this value" [])) (.seq (.assign "a" (.call "Time__sr.split" [(.var "x")])) (.call "Time__sr.raw" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "a") "[]" [(.int 1)]), (.send (.var "a") "[]" [(.int 2)]), (.ite (.opCall .eq (.var "z") (.sym "keep")) .nil (.var "z")), (.ite (.andOp (.isA (.var "x") "Float") (.send (.var "a") "[]" [(.int 2)])) (.var "x") .nil)])))))

/-- `module Time__sr` の `def self.at_sub(x, sub, unit, z)` -/
def Time__sr.«self.at_sub» : MethodDef where
  name := "at_sub"
  params := ["x", "sub", "unit", "z"]
  body := (.seq (.ite (.isA (.var "x") "Integer") .nil (.send .nil "%oom:Time.at with this value and a fraction" [])) (.seq (.ite (.orOp (.opCall .eq (.var "unit") (.sym "microsecond")) (.opCall .eq (.var "unit") (.sym "usec"))) (.assign "k" (.int 1000)) .nil) (.seq (.ite (.opCall .eq (.var "unit") (.sym "millisecond")) (.assign "k" (.int 1000000)) .nil) (.seq (.ite (.orOp (.opCall .eq (.var "unit") (.sym "nsec")) (.opCall .eq (.var "unit") (.sym "nanosecond"))) (.assign "k" (.int 1)) .nil) (.seq (.ite (.isA (.var "k") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "unexpected unit: "), (.call "__sr_text" [(.var "unit")])])) .nil) (.seq (.ite (.orOp (.orOp (.isA (.var "sub") "Integer") (.isA (.var "sub") "Float")) (.isA (.var "sub") "Rational")) .nil (.send .nil "%oom:Time.at with this fraction" [])) (.seq (.assign "a" (.call "Time__sr.split" [(.var "sub")])) (.seq (.assign "b" (.call "Time__sr.split" [(.var "x")])) (.seq (.assign "n" (.call "Time__sr.nanos" [(.var "a"), (.var "k")])) (.call "Time__sr.raw" [(.call "__sr_plus" [(.call "__sr_plus" [(.send (.var "b") "[]" [(.int 0)]), (.send (.var "n") "[]" [(.int 0)])]), (.send (.send (.var "n") "[]" [(.int 1)]) "div" [(.int 1000000000)])]), (.opCall .mod (.send (.var "n") "[]" [(.int 1)]) (.int 1000000000)), (.send (.var "n") "[]" [(.int 2)]), (.ite (.opCall .eq (.var "z") (.sym "keep")) .nil (.var "z")), .nil]))))))))))

/-- `module Time__sr` の `def self.nanos(a, k)` -/
def Time__sr.«self.nanos» : MethodDef where
  name := "nanos"
  params := ["a", "k"]
  body := (.seq (.assign "per" (.send (.int 1000000000) "div" [(.var "k")])) (.seq (.assign "t" (.opCall .mul (.send (.var "a") "[]" [(.int 1)]) (.var "k"))) (.arr [(.send (.send (.var "a") "[]" [(.int 0)]) "div" [(.var "per")]), (.call "__sr_plus" [(.opCall .mul (.opCall .mod (.send (.var "a") "[]" [(.int 0)]) (.var "per")) (.var "k")), (.send (.var "t") "div" [(.int 1000000000)])]), (.orOp (.send (.var "a") "[]" [(.int 2)]) (.opCall .gt (.opCall .mod (.var "t") (.int 1000000000)) (.int 0)))])))

/-- `module Time__sr` の `def self.at_list(xs, z)` -/
def Time__sr.«self.at_list» : MethodDef where
  name := "at_list"
  params := ["xs", "z"]
  body := (.seq (.ite (.orOp (.send (.var "xs") "empty?" []) (.opCall .gt (.send (.var "xs") "size" []) (.int 3))) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.call "__sr_text" [(.send (.var "xs") "size" [])]), (.str ", expected 1..3)")])) .nil) (.ite (.opCall .eq (.send (.var "xs") "size" []) (.int 1)) (.call "Time__sr.at" [(.send (.var "xs") "[]" [(.int 0)]), (.var "z")]) (.call "Time__sr.at_sub" [(.send (.var "xs") "[]" [(.int 0)]), (.send (.var "xs") "[]" [(.int 1)]), (.ite (.opCall .eq (.send (.var "xs") "size" []) (.int 3)) (.send (.var "xs") "[]" [(.int 2)]) (.sym "microsecond")), (.var "z")])))

/-- `module Time__sr` の `def self.whole(x)` -/
def Time__sr.«self.whole» : MethodDef where
  name := "whole"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.send .nil "%oom:nil as a part of a Time" []) .nil) (.seq (.ite (.isA (.var "x") "Integer") (.ret (.var "x")) .nil) (.seq (.ite (.andOp (.isA (.var "x") "Rational") (.opCall .lt (.var "x") (.int 0))) (.send .nil "%oom:a negative fraction as a part of a Time" []) .nil) (.seq (.ite (.orOp (.andOp (.isA (.var "x") "Float") (.send (.var "x") "finite?" [])) (.isA (.var "x") "Rational")) (.ret (.send (.var "x") "to_i" [])) .nil) (.seq (.ite (.isA (.var "x") "String") .nil (.send .nil "%oom:this value as a part of a Time" [])) (.seq (.ite (.send (.var "x") "match?" [(.send (.str "\\A[ -~]*\\z") "%regexp" [(.int 0)])]) .nil (.send .nil "%oom:this String as a part of a Time" [])) (.seq (.ite (.send (.var "x") "match?" [(.send (.str "\\A *[-+]?[0-9]+(_[0-9]+)* *\\z") "%regexp" [(.int 0)])]) .nil (.raiseC "ArgumentError" (.interp [(.str "invalid value for Integer(): "), (.call "__sr_text" [(.send (.var "x") "inspect" [])])]))) (.send (.send (.var "x") "delete" [(.str "_ ")]) "to_i" []))))))))

/-- `module Time__sr` の `def self.month(x)` -/
def Time__sr.«self.month» : MethodDef where
  name := "month"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.ret (.int 1)) .nil) (.seq (.assign "i" (.ite (.andOp (.isA (.var "x") "String") (.opCall .eq (.send (.var "x") "size" []) (.int 3))) (.sendBlock (.call "Time__sr.months" []) "index" [] ["m"] ["m"] (.opCall .eq (.send (.send (.var "m") "[]" [(.int 0), (.int 3)]) "downcase" []) (.send (.var "x") "downcase" []))) .nil)) (.ite (.isA (.var "i") "NilClass") (.call "Time__sr.whole" [(.var "x")]) (.call "__sr_plus" [(.var "i"), (.int 1)]))))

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

/-- `module Time__sr` の `def self.build(a)` -/
def Time__sr.«self.build» : MethodDef where
  name := "build"
  params := ["a"]
  body := (.seq (.ite (.orOp (.opCall .lt (.send (.var "a") "[]" [(.int 1)]) (.int 1)) (.opCall .gt (.send (.var "a") "[]" [(.int 1)]) (.int 12))) (.raiseC "ArgumentError" (.str "mon out of range")) .nil) (.seq (.ite (.opCall .lt (.send (.var "a") "[]" [(.int 2)]) (.int 1)) (.raiseC "ArgumentError" (.str "mday out of range")) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 3)]) (.int 24)) (.raiseC "ArgumentError" (.str "hour out of range")) .nil) (.seq (.ite (.andOp (.opCall .eq (.send (.var "a") "[]" [(.int 3)]) (.int 24)) (.orOp (.opCall .gt (.send (.var "a") "[]" [(.int 4)]) (.int 0)) (.opCall .gt (.send (.var "a") "[]" [(.int 5)]) (.int 0)))) (.send .nil "%oom:a time after 24:00" []) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 4)]) (.int 59)) (.raiseC "ArgumentError" (.str "min out of range")) .nil) (.seq (.ite (.opCall .gt (.send (.var "a") "[]" [(.int 5)]) (.int 60)) (.raiseC "ArgumentError" (.str "sec out of range")) .nil) (.arr [(.call "__sr_plus" [(.call "__sr_plus" [(.call "__sr_plus" [(.opCall .mul (.call "Time__sr.days" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "a") "[]" [(.int 1)]), (.send (.var "a") "[]" [(.int 2)])]) (.int 86400)), (.opCall .mul (.send (.var "a") "[]" [(.int 3)]) (.int 3600))]), (.opCall .mul (.send (.var "a") "[]" [(.int 4)]) (.int 60))]), (.send (.var "a") "[]" [(.int 5)])]), (.send (.var "a") "[]" [(.int 6)]), (.send (.var "a") "[]" [(.int 7)])])))))))

/-- `module Time__sr` の `def self.ordered(xs)` -/
def Time__sr.«self.ordered» : MethodDef where
  name := "ordered"
  params := ["xs"]
  body := (.seq (.ite (.opCall .eq (.send (.var "xs") "size" []) (.int 10)) .nil (.ret (.var "xs"))) (.arr [(.send (.var "xs") "[]" [(.int 5)]), (.send (.var "xs") "[]" [(.int 4)]), (.send (.var "xs") "[]" [(.int 3)]), (.send (.var "xs") "[]" [(.int 2)]), (.send (.var "xs") "[]" [(.int 1)]), (.send (.var "xs") "[]" [(.int 0)])]))

/-- `module Time__sr` の `def self.utc(xs)` -/
def Time__sr.«self.utc» : MethodDef where
  name := "utc"
  params := ["xs"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.send (.var "xs") "empty?" []) (.opCall .eq (.send (.var "xs") "size" []) (.int 8))) (.opCall .eq (.send (.var "xs") "size" []) (.int 9))) (.opCall .gt (.send (.var "xs") "size" []) (.int 10))) (.send .nil "%oom:Time.utc with this number of arguments" []) .nil) (.call "Time__sr.fraction" [(.call "Time__sr.build" [(.call "Time__sr.fields" [(.call "Time__sr.ordered" [(.var "xs")])])]), (.ite (.opCall .eq (.send (.var "xs") "size" []) (.int 7)) (.send (.var "xs") "[]" [(.int 6)]) .nil), (.sym "utc")]))

/-- `module Time__sr` の `def self.fraction(a, usec, z)` -/
def Time__sr.«self.fraction» : MethodDef where
  name := "fraction"
  params := ["a", "usec", "z"]
  body := (.seq (.ite (.isA (.var "usec") "NilClass") (.ret (.call "Time__sr.raw" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "a") "[]" [(.int 1)]), (.send (.var "a") "[]" [(.int 2)]), (.var "z"), .nil])) .nil) (.seq (.assign "u" (.ite (.isA (.var "usec") "String") (.call "Time__sr.whole" [(.var "usec")]) (.var "usec"))) (.seq (.ite (.orOp (.orOp (.isA (.var "u") "Integer") (.isA (.var "u") "Float")) (.isA (.var "u") "Rational")) .nil (.send .nil "%oom:this value as microseconds" [])) (.seq (.ite (.orOp (.opCall .lt (.var "u") (.int 0)) (.opCall .ge (.var "u") (.int 1000000))) (.raiseC "ArgumentError" (.str "subsecx out of range")) .nil) (.seq (.assign "n" (.call "Time__sr.nanos" [(.call "Time__sr.split" [(.var "u")]), (.int 1000)])) (.call "Time__sr.raw" [(.send (.var "a") "[]" [(.int 0)]), (.send (.var "n") "[]" [(.int 1)]), (.send (.var "n") "[]" [(.int 2)]), (.var "z"), .nil]))))))

/-- `module Time__sr` の `def self.raw(s, n, r, z, f)` -/
def Time__sr.«self.raw» : MethodDef where
  name := "raw"
  params := ["s", "n", "r", "z", "f"]
  body := (.new "Time__sr_v" [(.new "Time__sr_parts" [(.var "s"), (.var "n"), (.var "r"), (.var "z"), (.var "f"), .nil])])

/-- `module Time__sr` の `def self.text(x, d = 0)` -/
def Time__sr.«self.text» : MethodDef where
  name := "text"
  params := ["x", "d"]
  body := (.seq (.ite (.opCall .gt (.var "d") (.int 20)) (.send .nil "%oom:a deeply nested value as a String" []) .nil) (.seq (.ite (.isA (.var "x") "Array") (.ret (.call "__sr_plus" [(.opCall .add (.str "[") (.call "__sr_join" [(.sendBlock (.var "x") "map" [] ["y"] ["y"] (.call "Time__sr.text" [(.var "y"), (.call "__sr_plus" [(.var "d"), (.int 1)])])), (.str ", ")])), (.str "]")])) .nil) (.seq (.ite (.orOp (.notOp (.isA (.var "x") "Hash")) (.send (.var "x") "empty?" [])) (.ret (.send (.var "x") "inspect" [])) .nil) (.call "__sr_plus" [(.opCall .add (.str "{") (.call "__sr_join" [(.sendBlock (.var "x") "map" [] ["k", "v"] ["k", "v"] (.call "__sr_plus" [(.ite (.isA (.var "k") "Symbol") (.send (.send (.send (.send .nil "%conv" [(.str "%hash_lit"), (.var "k"), (.int 0)]) "inspect" []) "delete_prefix" [(.str "{")]) "delete_suffix" [(.str "0}")]) (.call "__sr_plus" [(.call "Time__sr.text" [(.var "k"), (.call "__sr_plus" [(.var "d"), (.int 1)])]), (.str " => ")])), (.call "Time__sr.text" [(.var "v"), (.call "__sr_plus" [(.var "d"), (.int 1)])])])), (.str ", ")])), (.str "}")]))))
  defaults := [(.int 0)]

/-- `module Time__sr` -/
def «Time__sr» : ClassDef where
  name := "Time__sr"
  members := []
  isModule := true
  smethods := [Time__sr.«self.months», Time__sr.«self.here», Time__sr.«self.pad», Time__sr.«self.year4», Time__sr.«self.civil», Time__sr.«self.days», Time__sr.«self.zone», Time__sr.«self.float», Time__sr.«self.gap», Time__sr.«self.at_parts», Time__sr.«self.split», Time__sr.«self.split_float», Time__sr.«self.at», Time__sr.«self.at_sub», Time__sr.«self.nanos», Time__sr.«self.at_list», Time__sr.«self.whole», Time__sr.«self.month», Time__sr.«self.part», Time__sr.«self.seconds», Time__sr.«self.fit», Time__sr.«self.fields», Time__sr.«self.build», Time__sr.«self.ordered», Time__sr.«self.utc», Time__sr.«self.fraction», Time__sr.«self.raw», Time__sr.«self.text»]

/-- `class Deadline` の `def days_left(today)` -/
def Deadline.«days_left» : MethodDef where
  name := "days_left"
  params := ["today"]
  body := (.send (.call "__sr_minus" [(.send .self "to_i" []), (.send (.var "today") "to_i" [])]) "div" [(.int 86400)])

/-- `class Deadline` の `def self.end_of(year, month)` -/
def Deadline.«self.end_of» : MethodDef where
  name := "end_of"
  params := ["year", "month"]
  body := (.seq (.assign "after" (.ite (.opCall .eq (.var "month") (.int 12)) (.call "Deadline.utc" [(.call "__sr_plus" [(.var "year"), (.int 1)]), (.int 1), (.int 1)]) (.call "Deadline.utc" [(.var "year"), (.call "__sr_plus" [(.var "month"), (.int 1)]), (.int 1)]))) (.send (.call "Deadline.at" [(.call "__sr_minus" [(.var "after"), (.int 1)])]) "utc" []))

/-- `class Deadline` の `def self.__sr_time_into(t)` -/
def Deadline.«self.__sr_time_into» : MethodDef where
  name := "__sr_time_into"
  params := ["t"]
  body := (.new "Deadline" [(.send (.var "t") "__sr_time_parts" [])])

/-- `class Deadline` の `def self.at(*xs)` -/
def Deadline.«self.at» : MethodDef where
  name := "at"
  params := []
  body := (.call "Deadline.__sr_time_into" [(.call "Time__sr.at_list" [(.var "xs"), (.sym "keep")])])
  rest := some "xs"

/-- `class Deadline` の `def self.utc(*xs)` -/
def Deadline.«self.utc» : MethodDef where
  name := "utc"
  params := []
  body := (.call "Deadline.__sr_time_into" [(.call "Time__sr.utc" [(.var "xs")])])
  rest := some "xs"

/-- `class Deadline < Time__sr_v` -/
def «Deadline» : ClassDef where
  name := "Deadline"
  members := [.defn Deadline.«days_left», .writer "%frozen"]
  parent := some "Time__sr_v"
  smethods := [Deadline.«self.end_of», Deadline.«self.__sr_time_into», Deadline.«self.at», Deadline.«self.utc»]

/-- `def make(klass, seconds)` -/
def «make» : MethodDef where
  name := "make"
  params := ["klass", "seconds"]
  body := (.send (.var "klass") "at" [(.var "seconds")])

/-- `tests/programs/time_deadline.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数・環境の時差）。 -/
def programWith (input : ProgramInput) : Program := [
  .classDef «Time__sr_parts»,
  .classDef «Time__sr_v»,
  .defn «__sr_text»,
  .defn «__sr_to_s»,
  .defn «__sr_join»,
  .defn «__sr_plus»,
  .defn «__sr_minus»,
  .defn «__sr_show»,
  .classDef «Time__sr»,
  .classDef «Deadline»,
  .defn «make»,
  .expr (.seq (.constSet "$%zone" (.int input.zone)) (.puts [(.call "__sr_show" [(.send (.call "Time__sr.text" [(.send (.call "Deadline.end_of" [(.int 2024), (.int 2)]) "day" [])]) "gsub" [(.str "Time__sr_v"), (.str "Time")])])])),
  .expr (.puts [(.call "__sr_show" [(.send (.call "Time__sr.text" [(.send (.call "Deadline.end_of" [(.int 2024), (.int 12)]) "days_left" [(.call "Time__sr_v.utc" [(.int 2024), (.int 12), (.int 1)])])]) "gsub" [(.str "Time__sr_v"), (.str "Time")])])]),
  .expr (.puts [(.call "__sr_show" [(.send (.call "Time__sr.text" [(.sendBlock (.arr [(.send .nil "%conv" [(.str "%class_const"), (.str "Time__sr_v")]), (.send .nil "%conv" [(.str "%class_const"), (.str "Deadline")])]) "map" [] ["k"] ["k"] (.send .nil "%conv" [(.str "%class"), (.call "make" [(.var "k"), (.int 0)])]))]) "gsub" [(.str "Time__sr_v"), (.str "Time")])])])]

/-- `tests/programs/time_deadline.rb` を、引数も標準入力も環境変数もなしで、時差のない環境で起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.TimeDeadline

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TimeDeadline.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def initialize(s, n, r, z, f, w)` を翻訳した Lean のコード。 -/
def Time__sr_parts.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@s" (← var "s")
  let _ ← ivarSet "@n" (← var "n")
  let _ ← ivarSet "@r" (← var "r")
  let _ ← ivarSet "@z" (← var "z")
  let _ ← ivarSet "@f" (← var "f")
  ivarSet "@w" (← var "w")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«initialize_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«initialize».body = Time__sr_parts.«initialize» call := by
  simp only [TimeDeadline.Time__sr_parts.«initialize», Time__sr_parts.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def s()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«s» (call : Callee) : RubyM Value := do
  ivar "@s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«s_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«s».body = Time__sr_parts.«s» call := by
  simp only [TimeDeadline.Time__sr_parts.«s», Time__sr_parts.«s», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def n()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«n» (call : Callee) : RubyM Value := do
  ivar "@n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«n_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«n».body = Time__sr_parts.«n» call := by
  simp only [TimeDeadline.Time__sr_parts.«n», Time__sr_parts.«n», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def r()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«r» (call : Callee) : RubyM Value := do
  ivar "@r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«r_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«r».body = Time__sr_parts.«r» call := by
  simp only [TimeDeadline.Time__sr_parts.«r», Time__sr_parts.«r», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def z()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«z» (call : Callee) : RubyM Value := do
  ivar "@z"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«z_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«z».body = Time__sr_parts.«z» call := by
  simp only [TimeDeadline.Time__sr_parts.«z», Time__sr_parts.«z», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def f()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«f» (call : Callee) : RubyM Value := do
  ivar "@f"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«f_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«f».body = Time__sr_parts.«f» call := by
  simp only [TimeDeadline.Time__sr_parts.«f», Time__sr_parts.«f», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_parts` の `def w()` を翻訳した Lean のコード。 -/
def Time__sr_parts.«w» (call : Callee) : RubyM Value := do
  ivar "@w"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_parts.«w_eq» (call : Callee) : denote call TimeDeadline.Time__sr_parts.«w».body = Time__sr_parts.«w» call := by
  simp only [TimeDeadline.Time__sr_parts.«w», Time__sr_parts.«w», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def initialize(*xs)` を翻訳した Lean のコード。 -/
def Time__sr_v.«initialize» (call : Callee) : RubyM Value := do
  if (← andM (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 1)) (do isAM "Time__sr_parts" (← dispatch call (← var "xs") "[]" [← lit 0]))).truthy then
    dispatch call (← selfVal) "__sr_time_set" [← dispatch call (← var "xs") "[]" [← lit 0]]
  else
    dispatch call (← selfVal) "__sr_time_init" [← call "__sr_plus" [← arrLit [], ← dispatch call .nil "%conv" [← strLit "Array", ← var "xs"]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«initialize_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«initialize».body = Time__sr_v.«initialize» call := by
  simp only [TimeDeadline.Time__sr_v.«initialize», Time__sr_v.«initialize», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_set(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_set» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@__sr_s" (← dispatch call (← var "x") "s" [])
  let _ ← ivarSet "@__sr_n" (← dispatch call (← var "x") "n" [])
  let _ ← ivarSet "@__sr_r" (← dispatch call (← var "x") "r" [])
  let _ ← ivarSet "@__sr_z" (← dispatch call (← var "x") "z" [])
  let _ ← ivarSet "@__sr_f" (← dispatch call (← var "x") "f" [])
  let _ ← ivarSet "@__sr_w" (← dispatch call (← var "x") "w" [])
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_set_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_set».body = Time__sr_v.«__sr_time_set» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_set», Time__sr_v.«__sr_time_set», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_parts()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_parts» (call : Callee) : RubyM Value := do
  newObj call "Time__sr_parts" [← ivar "@__sr_s", ← ivar "@__sr_n", ← ivar "@__sr_r", ← ivar "@__sr_z", ← ivar "@__sr_f", ← ivar "@__sr_w"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_parts_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_parts».body = Time__sr_v.«__sr_time_parts» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_parts», Time__sr_v.«__sr_time_parts», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_init(xs)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_init» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:Time.new of a class that is not known from the source" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_init_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_init».body = Time__sr_v.«__sr_time_init» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_init», Time__sr_v.«__sr_time_init», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_s()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_s» (call : Callee) : RubyM Value := do
  ivar "@__sr_s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_s_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_s».body = Time__sr_v.«__sr_time_s» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_s», Time__sr_v.«__sr_time_s», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_n()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_n» (call : Callee) : RubyM Value := do
  ivar "@__sr_n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_n_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_n».body = Time__sr_v.«__sr_time_n» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_n», Time__sr_v.«__sr_time_n», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_r()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_r» (call : Callee) : RubyM Value := do
  ivar "@__sr_r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_r_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_r».body = Time__sr_v.«__sr_time_r» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_r», Time__sr_v.«__sr_time_r», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_z()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_z» (call : Callee) : RubyM Value := do
  ivar "@__sr_z"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_z_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_z».body = Time__sr_v.«__sr_time_z» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_z», Time__sr_v.«__sr_time_z», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Time__sr_v` の `def __sr_time_f()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_f» (call : Callee) : RubyM Value := do
  ivar "@__sr_f"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_f_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_f».body = Time__sr_v.«__sr_time_f» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_f», Time__sr_v.«__sr_time_f», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_off()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_off» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@__sr_z")).truthy then (do
      returnM (← call "Time__sr.here" [])
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← ivar "@__sr_z") (← symLit "utc")).truthy then
    lit 0
  else
    ivar "@__sr_z"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_off_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_off».body = Time__sr_v.«__sr_time_off» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_off», Time__sr_v.«__sr_time_off», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_day()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_day» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_plus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← selfVal) "__sr_time_off" []]) "div" [← lit 86400]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_day_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_day».body = Time__sr_v.«__sr_time_day» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_day», Time__sr_v.«__sr_time_day», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_clock()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_clock» (call : Callee) : RubyM Value := do
  binopM call .mod (← call "__sr_plus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← selfVal) "__sr_time_off" []]) (← lit 86400)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_clock_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_clock».body = Time__sr_v.«__sr_time_clock» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_clock», Time__sr_v.«__sr_time_clock», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_civil()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_civil» (call : Callee) : RubyM Value := do
  call "Time__sr.civil" [← dispatch call (← selfVal) "__sr_time_day" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_civil_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_civil».body = Time__sr_v.«__sr_time_civil» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_civil», Time__sr_v.«__sr_time_civil», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_exact()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_exact» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@__sr_r").truthy then (do
      dispatch call .nil "%oom:a Time with a fraction below the nanosecond" []
    ) else (do
      pure .nil
    )
  ivar "@__sr_n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_exact_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_exact».body = Time__sr_v.«__sr_time_exact» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_exact», Time__sr_v.«__sr_time_exact», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def year()` を翻訳した Lean のコード。 -/
def Time__sr_v.«year» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«year_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«year».body = Time__sr_v.«year» call := by
  simp only [TimeDeadline.Time__sr_v.«year», Time__sr_v.«year», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def month()` を翻訳した Lean のコード。 -/
def Time__sr_v.«month» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«month_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«month».body = Time__sr_v.«month» call := by
  simp only [TimeDeadline.Time__sr_v.«month», Time__sr_v.«month», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def day()` を翻訳した Lean のコード。 -/
def Time__sr_v.«day» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_civil" []) "[]" [← lit 2]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«day_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«day».body = Time__sr_v.«day» call := by
  simp only [TimeDeadline.Time__sr_v.«day», Time__sr_v.«day», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def hour()` を翻訳した Lean のコード。 -/
def Time__sr_v.«hour» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "__sr_time_clock" []) "div" [← lit 3600]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«hour_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«hour».body = Time__sr_v.«hour» call := by
  simp only [TimeDeadline.Time__sr_v.«hour», Time__sr_v.«hour», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def min()` を翻訳した Lean のコード。 -/
def Time__sr_v.«min» (call : Callee) : RubyM Value := do
  binopM call .mod (← dispatch call (← dispatch call (← selfVal) "__sr_time_clock" []) "div" [← lit 60]) (← lit 60)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«min_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«min».body = Time__sr_v.«min» call := by
  simp only [TimeDeadline.Time__sr_v.«min», Time__sr_v.«min», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def sec()` を翻訳した Lean のコード。 -/
def Time__sr_v.«sec» (call : Callee) : RubyM Value := do
  binopM call .mod (← dispatch call (← selfVal) "__sr_time_clock" []) (← lit 60)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«sec_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«sec».body = Time__sr_v.«sec» call := by
  simp only [TimeDeadline.Time__sr_v.«sec», Time__sr_v.«sec», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def to_i()` を翻訳した Lean のコード。 -/
def Time__sr_v.«to_i» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_time_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«to_i_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«to_i».body = Time__sr_v.«to_i» call := by
  simp only [TimeDeadline.Time__sr_v.«to_i», Time__sr_v.«to_i», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_move(z)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_move» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call .nil "%conv" [← strLit "%frozen?", ← selfVal]).truthy then (do
      dispatch call .nil "%oom:changing the time zone of a frozen Time" []
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@__sr_z" (← var "z")
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_move_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_move».body = Time__sr_v.«__sr_time_move» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_move», Time__sr_v.«__sr_time_move», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def utc()` を翻訳した Lean のコード。 -/
def Time__sr_v.«utc» (call : Callee) : RubyM Value := do
  if (← binopM call .eq (← ivar "@__sr_z") (← symLit "utc")).truthy then
    selfVal
  else
    dispatch call (← selfVal) "__sr_time_move" [← symLit "utc"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«utc_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«utc».body = Time__sr_v.«utc» call := by
  simp only [TimeDeadline.Time__sr_v.«utc», Time__sr_v.«utc», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_with(z)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_with» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "__sr_time_into" [← call "Time__sr.raw" [← ivar "@__sr_s", ← ivar "@__sr_n", ← ivar "@__sr_r", ← var "z", ← ivar "@__sr_f"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_with_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_with».body = Time__sr_v.«__sr_time_with» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_with», Time__sr_v.«__sr_time_with», denote_unfold] <;> rfl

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
  let _ ← if (← andM (do ivar "@__sr_r") (do dispatch call (← var "a") "[]" [← lit 2])).truthy then (do
      dispatch call .nil "%oom:adding two fractions below the nanosecond" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .gt (← var "sign") (← lit 0)).truthy then (do
      returnM (← call "Time__sr.at_parts" [← call "__sr_plus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "a") "[]" [← lit 0]], ← call "__sr_plus" [← ivar "@__sr_n", ← dispatch call (← var "a") "[]" [← lit 1]], ← orM (do ivar "@__sr_r") (do dispatch call (← var "a") "[]" [← lit 2]), ← ivar "@__sr_z"])
    ) else (do
      pure .nil
    )
  let _ ← assign "b" (← (if (← orM (do dispatch call (← var "a") "[]" [← lit 2]) (do ivar "@__sr_r")).truthy then (do lit 1) else (do lit 0)))
  let _ ← if (← dispatch call (← var "a") "[]" [← lit 2]).truthy then (do
      pure .nil
    ) else (do
      returnM (← call "Time__sr.at_parts" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "a") "[]" [← lit 0]], ← call "__sr_minus" [← ivar "@__sr_n", ← dispatch call (← var "a") "[]" [← lit 1]], ← ivar "@__sr_r", ← ivar "@__sr_z"])
    )
  call "Time__sr.at_parts" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "a") "[]" [← lit 0]], ← call "__sr_minus" [← call "__sr_minus" [← ivar "@__sr_n", ← dispatch call (← var "a") "[]" [← lit 1]], ← var "b"], (.bool true), ← ivar "@__sr_z"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_shift_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_shift».body = Time__sr_v.«__sr_time_shift» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_shift», Time__sr_v.«__sr_time_shift», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_op_plus(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_op_plus» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Time__sr_v" (← var "x")).truthy then (do
      dispatch call .nil "%oom:Time + Time" []
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_time_shift" [← var "x", ← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_op_plus_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_op_plus».body = Time__sr_v.«__sr_op_plus» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_op_plus», Time__sr_v.«__sr_op_plus», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_op_minus(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_op_minus» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Time__sr_v" (← var "x")).truthy then (do
      returnM (← call "Time__sr.gap" [← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← var "x") "__sr_time_s" []], ← call "__sr_minus" [← dispatch call (← selfVal) "__sr_time_exact" [], ← dispatch call (← var "x") "__sr_time_exact" []]])
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_time_shift" [← var "x", ← lit (-1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_op_minus_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_op_minus».body = Time__sr_v.«__sr_op_minus» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_op_minus», Time__sr_v.«__sr_op_minus», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_compare(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_compare» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← selfVal) "__sr_time_s" []) (← dispatch call (← var "x") "__sr_time_s" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← dispatch call (← selfVal) "__sr_time_s" []) "<=>" [← dispatch call (← var "x") "__sr_time_s" []])
    )
  let _ ← if (← binopM call .eq (← ivar "@__sr_n") (← dispatch call (← var "x") "__sr_time_n" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← ivar "@__sr_n") "<=>" [← dispatch call (← var "x") "__sr_time_n" []])
    )
  let _ ← if (← andM (do notM (← ivar "@__sr_r")) (do notM (← dispatch call (← var "x") "__sr_time_r" []))).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "x") "__sr_time_r" []).truthy then (do
      pure .nil
    ) else (do
      returnM (← lit 1)
    )
  let _ ← if (← ivar "@__sr_r").truthy then (do
      pure .nil
    ) else (do
      returnM (← lit (-1))
    )
  let _ ← if (← orM (do dispatch call .nil "%conv" [← strLit "%same", ← selfVal, ← var "x"]) (do andM (do notM (← isAM "NilClass" (← ivar "@__sr_f"))) (do binopM call .eq (← ivar "@__sr_f") (← dispatch call (← var "x") "__sr_time_f" [])))).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:comparing two fractions below the nanosecond" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_compare_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_compare».body = Time__sr_v.«__sr_time_compare» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_compare», Time__sr_v.«__sr_time_compare», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def <=>(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«<=>» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "x")).truthy then
    dispatch call (← selfVal) "__sr_time_compare" [← var "x"]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«<=>_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«<=>».body = Time__sr_v.«<=>» call := by
  simp only [TimeDeadline.Time__sr_v.«<=>», Time__sr_v.«<=>», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def eql?(x)` を翻訳した Lean のコード。 -/
def Time__sr_v.«eql?» (call : Callee) : RubyM Value := do
  andM (do isAM "Time__sr_v" (← var "x")) (do binopM call .eq (← dispatch call (← selfVal) "__sr_time_compare" [← var "x"]) (← lit 0))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«eql?_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«eql?».body = Time__sr_v.«eql?» call := by
  simp only [TimeDeadline.Time__sr_v.«eql?», Time__sr_v.«eql?», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def hash()` を翻訳した Lean のコード。 -/
def Time__sr_v.«hash» (call : Callee) : RubyM Value := do
  dispatch call .nil "%conv" [← strLit "%hash", ← arrLit [← dispatch call (← selfVal) "__sr_time_s" [], ← dispatch call (← selfVal) "__sr_time_exact" []]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«hash_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«hash».body = Time__sr_v.«hash» call := by
  simp only [TimeDeadline.Time__sr_v.«hash», Time__sr_v.«hash», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_date()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_date» (call : Callee) : RubyM Value := do
  interp [← call "__sr_text" [← call "Time__sr.year4" [← dispatch call (← selfVal) "year" []]], ← strLit "-", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "month" []]], ← strLit "-", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "day" []]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_date_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_date».body = Time__sr_v.«__sr_time_date» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_date», Time__sr_v.«__sr_time_date», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_time()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_time» (call : Callee) : RubyM Value := do
  interp [← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "hour" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "min" []]], ← strLit ":", ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← selfVal) "sec" []]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_time_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_time».body = Time__sr_v.«__sr_time_time» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_time», Time__sr_v.«__sr_time_time», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_op_to_s()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_op_to_s» (call : Callee) : RubyM Value := do
  interp [← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_date" []], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_time" []], ← strLit " ", ← call "__sr_text" [← (if (← binopM call .eq (← ivar "@__sr_z") (← symLit "utc")).truthy then (do strLit "UTC") else (do call "Time__sr.zone" [← dispatch call (← selfVal) "__sr_time_off" [], ← lit 0]))]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_op_to_s_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_op_to_s».body = Time__sr_v.«__sr_op_to_s» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_op_to_s», Time__sr_v.«__sr_op_to_s», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def __sr_time_fraction()` を翻訳した Lean のコード。 -/
def Time__sr_v.«__sr_time_fraction» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← selfVal) "__sr_time_exact" []) (← lit 0)).truthy then (do
      returnM (← strLit "")
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← call "__sr_to_s" [← ivar "@__sr_n"]) "rjust" [← lit 9, ← strLit "0"])
  let _ ← whileM (do dispatch call (← var "s") "end_with?" [← strLit "0"]) (do
    assign "s" (← dispatch call (← var "s") "[]" [← lit 0, ← call "__sr_minus" [← dispatch call (← var "s") "size" [], ← lit 1]])
  )
  interp [← strLit ".", ← call "__sr_text" [← var "s"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«__sr_time_fraction_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«__sr_time_fraction».body = Time__sr_v.«__sr_time_fraction» call := by
  simp only [TimeDeadline.Time__sr_v.«__sr_time_fraction», Time__sr_v.«__sr_time_fraction», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def inspect()` を翻訳した Lean のコード。 -/
def Time__sr_v.«inspect» (call : Callee) : RubyM Value := do
  let _ ← assign "o" (← dispatch call (← selfVal) "__sr_time_off" [])
  let _ ← assign "z" (← (if (← binopM call .eq (← ivar "@__sr_z") (← symLit "utc")).truthy then (do strLit "UTC") else (do interp [← call "__sr_text" [← call "Time__sr.zone" [← var "o", ← lit 0]], ← call "__sr_text" [← (if (← binopM call .eq (← binopM call .mod (← var "o") (← lit 60)) (← lit 0)).truthy then (do strLit "") else (do call "Time__sr.pad" [← binopM call .mod (← dispatch call (← var "o") "abs" []) (← lit 60)]))]])))
  interp [← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_date" []], ← strLit " ", ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_time" []], ← call "__sr_text" [← dispatch call (← selfVal) "__sr_time_fraction" []], ← strLit " ", ← call "__sr_text" [← var "z"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«inspect_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«inspect».body = Time__sr_v.«inspect» call := by
  simp only [TimeDeadline.Time__sr_v.«inspect», Time__sr_v.«inspect», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def self.__sr_time_into(t)` を翻訳した Lean のコード。 -/
def Time__sr_v.«self.__sr_time_into» (call : Callee) : RubyM Value := do
  newObj call "Time__sr_v" [← dispatch call (← var "t") "__sr_time_parts" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«self.__sr_time_into_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«self.__sr_time_into».body = Time__sr_v.«self.__sr_time_into» call := by
  simp only [TimeDeadline.Time__sr_v.«self.__sr_time_into», Time__sr_v.«self.__sr_time_into», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def self.at(*xs)` を翻訳した Lean のコード。 -/
def Time__sr_v.«self.at» (call : Callee) : RubyM Value := do
  call "Time__sr_v.__sr_time_into" [← call "Time__sr.at_list" [← var "xs", ← symLit "keep"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«self.at_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«self.at».body = Time__sr_v.«self.at» call := by
  simp only [TimeDeadline.Time__sr_v.«self.at», Time__sr_v.«self.at», denote_unfold] <;> rfl

/-- `class Time__sr_v` の `def self.utc(*xs)` を翻訳した Lean のコード。 -/
def Time__sr_v.«self.utc» (call : Callee) : RubyM Value := do
  call "Time__sr_v.__sr_time_into" [← call "Time__sr.utc" [← var "xs"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr_v.«self.utc_eq» (call : Callee) : denote call TimeDeadline.Time__sr_v.«self.utc».body = Time__sr_v.«self.utc» call := by
  simp only [TimeDeadline.Time__sr_v.«self.utc», Time__sr_v.«self.utc», denote_unfold] <;> rfl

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
theorem «__sr_text_eq» (call : Callee) : denote call TimeDeadline.«__sr_text».body = «__sr_text» call := by
  simp only [TimeDeadline.«__sr_text», «__sr_text», denote_unfold] <;> rfl

/-- `def __sr_to_s(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_to_s» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_to_s" []
  else
    dispatch call (← var "r") "to_s" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_to_s_eq» (call : Callee) : denote call TimeDeadline.«__sr_to_s».body = «__sr_to_s» call := by
  simp only [TimeDeadline.«__sr_to_s», «__sr_to_s», denote_unfold] <;> rfl

/-- `def __sr_join(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_join» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    dispatch call (← sendBlock call (← var "r") "map" [] (blockM ["v"] ["v"] (do
      if (← isAM "Array" (← var "v")).truthy then
        call "__sr_join" [← var "v", ← var "a"]
      else
        call "__sr_text" [← var "v"]
    ))) "join" [← var "a"]
  else
    dispatch call (← var "r") "join" [← var "a"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_join_eq» (call : Callee) : denote call TimeDeadline.«__sr_join».body = «__sr_join» call := by
  simp only [TimeDeadline.«__sr_join», «__sr_join», denote_unfold] <;> rfl

/-- `def __sr_plus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_plus» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_plus" [← var "a"]
  else
    binopM call .add (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_plus_eq» (call : Callee) : denote call TimeDeadline.«__sr_plus».body = «__sr_plus» call := by
  simp only [TimeDeadline.«__sr_plus», «__sr_plus», denote_unfold] <;> rfl

/-- `def __sr_minus(r, a)` を翻訳した Lean のコード（引数はローカル変数 `r`, `a`）。 -/
def «__sr_minus» (call : Callee) : RubyM Value := do
  if (← isAM "Time__sr_v" (← var "r")).truthy then
    dispatch call (← var "r") "__sr_op_minus" [← var "a"]
  else
    binopM call .sub (← var "r") (← var "a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_minus_eq» (call : Callee) : denote call TimeDeadline.«__sr_minus».body = «__sr_minus» call := by
  simp only [TimeDeadline.«__sr_minus», «__sr_minus», denote_unfold] <;> rfl

/-- `def __sr_show(r)` を翻訳した Lean のコード（引数はローカル変数 `r`）。 -/
def «__sr_show» (call : Callee) : RubyM Value := do
  if (← isAM "Array" (← var "r")).truthy then
    sendBlock call (← var "r") "map" [] (blockM ["v"] ["v"] (do
      call "__sr_show" [← var "v"]
    ))
  else
    call "__sr_text" [← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_show_eq» (call : Callee) : denote call TimeDeadline.«__sr_show».body = «__sr_show» call := by
  simp only [TimeDeadline.«__sr_show», «__sr_show», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Time__sr` の `def self.months()` を翻訳した Lean のコード。 -/
def Time__sr.«self.months» (call : Callee) : RubyM Value := do
  arrLit [← strLit "January", ← strLit "February", ← strLit "March", ← strLit "April", ← strLit "May", ← strLit "June", ← strLit "July", ← strLit "August", ← strLit "September", ← strLit "October", ← strLit "November", ← strLit "December"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.months_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.months».body = Time__sr.«self.months» call := by
  simp only [TimeDeadline.Time__sr.«self.months», Time__sr.«self.months», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Time__sr` の `def self.here()` を翻訳した Lean のコード。 -/
def Time__sr.«self.here» (call : Callee) : RubyM Value := do
  constM "$%zone"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.here_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.here».body = Time__sr.«self.here» call := by
  simp only [TimeDeadline.Time__sr.«self.here», Time__sr.«self.here», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.pad(x)` を翻訳した Lean のコード。 -/
def Time__sr.«self.pad» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_to_s" [← var "x"]) "rjust" [← lit 2, ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.pad_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.pad».body = Time__sr.«self.pad» call := by
  simp only [TimeDeadline.Time__sr.«self.pad», Time__sr.«self.pad», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.year4(y)` を翻訳した Lean のコード。 -/
def Time__sr.«self.year4» (call : Callee) : RubyM Value := do
  if (← binopM call .lt (← var "y") (← lit 0)).truthy then
    interp [← strLit "-", ← call "__sr_text" [← dispatch call (← call "__sr_to_s" [← dispatch call (← var "y") "-@" []]) "rjust" [← lit 4, ← strLit "0"]]]
  else
    dispatch call (← call "__sr_to_s" [← var "y"]) "rjust" [← lit 4, ← strLit "0"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.year4_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.year4».body = Time__sr.«self.year4» call := by
  simp only [TimeDeadline.Time__sr.«self.year4», Time__sr.«self.year4», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.civil(day)` を翻訳した Lean のコード。 -/
def Time__sr.«self.civil» (call : Callee) : RubyM Value := do
  let _ ← assign "z" (← call "__sr_plus" [← var "day", ← lit 719468])
  let _ ← assign "era" (← dispatch call (← var "z") "div" [← lit 146097])
  let _ ← assign "d" (← binopM call .mod (← var "z") (← lit 146097))
  let _ ← assign "y" (← dispatch call (← call "__sr_minus" [← call "__sr_plus" [← call "__sr_minus" [← var "d", ← dispatch call (← var "d") "div" [← lit 1460]], ← dispatch call (← var "d") "div" [← lit 36524]], ← dispatch call (← var "d") "div" [← lit 146096]]) "div" [← lit 365])
  let _ ← assign "n" (← call "__sr_minus" [← var "d", ← call "__sr_minus" [← call "__sr_plus" [← binopM call .mul (← lit 365) (← var "y"), ← dispatch call (← var "y") "div" [← lit 4]], ← dispatch call (← var "y") "div" [← lit 100]]])
  let _ ← assign "m" (← dispatch call (← call "__sr_plus" [← binopM call .mul (← lit 5) (← var "n"), ← lit 2]) "div" [← lit 153])
  let _ ← assign "mon" (← (if (← binopM call .lt (← var "m") (← lit 10)).truthy then (do call "__sr_plus" [← var "m", ← lit 3]) else (do call "__sr_minus" [← var "m", ← lit 9])))
  arrLit [← call "__sr_plus" [← call "__sr_plus" [← var "y", ← binopM call .mul (← var "era") (← lit 400)], ← (if (← binopM call .le (← var "mon") (← lit 2)).truthy then (do lit 1) else (do lit 0))], ← var "mon", ← call "__sr_plus" [← call "__sr_minus" [← var "n", ← dispatch call (← call "__sr_plus" [← binopM call .mul (← lit 153) (← var "m"), ← lit 2]) "div" [← lit 5]], ← lit 1]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.civil_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.civil».body = Time__sr.«self.civil» call := by
  simp only [TimeDeadline.Time__sr.«self.civil», Time__sr.«self.civil», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.days(year, mon, day)` を翻訳した Lean のコード。 -/
def Time__sr.«self.days» (call : Callee) : RubyM Value := do
  let _ ← assign "y" (← (if (← binopM call .le (← var "mon") (← lit 2)).truthy then (do call "__sr_minus" [← var "year", ← lit 1]) else (do var "year")))
  let _ ← assign "e" (← binopM call .mod (← var "y") (← lit 400))
  let _ ← assign "n" (← call "__sr_minus" [← call "__sr_plus" [← dispatch call (← call "__sr_plus" [← binopM call .mul (← lit 153) (← (if (← binopM call .gt (← var "mon") (← lit 2)).truthy then (do call "__sr_minus" [← var "mon", ← lit 3]) else (do call "__sr_plus" [← var "mon", ← lit 9]))), ← lit 2]) "div" [← lit 5], ← var "day"], ← lit 1])
  call "__sr_minus" [← call "__sr_plus" [← call "__sr_minus" [← call "__sr_plus" [← call "__sr_plus" [← binopM call .mul (← dispatch call (← var "y") "div" [← lit 400]) (← lit 146097), ← binopM call .mul (← var "e") (← lit 365)], ← dispatch call (← var "e") "div" [← lit 4]], ← dispatch call (← var "e") "div" [← lit 100]], ← var "n"], ← lit 719468]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.days_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.days».body = Time__sr.«self.days» call := by
  simp only [TimeDeadline.Time__sr.«self.days», Time__sr.«self.days», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.zone(off, colons)` を翻訳した Lean のコード。 -/
def Time__sr.«self.zone» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "off") "abs" [])
  interp [← call "__sr_text" [← (if (← binopM call .lt (← var "off") (← lit 0)).truthy then (do strLit "-") else (do strLit "+"))], ← call "__sr_text" [← call "Time__sr.pad" [← dispatch call (← var "a") "div" [← lit 3600]]], ← call "__sr_text" [← (if (← binopM call .eq (← var "colons") (← lit 0)).truthy then (do strLit "") else (do strLit ":"))], ← call "__sr_text" [← call "Time__sr.pad" [← binopM call .mod (← dispatch call (← var "a") "div" [← lit 60]) (← lit 60)]]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.zone_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.zone».body = Time__sr.«self.zone» call := by
  simp only [TimeDeadline.Time__sr.«self.zone», Time__sr.«self.zone», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.float(s, n)` を翻訳した Lean のコード。 -/
def Time__sr.«self.float» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .lt (← dispatch call (← var "s") "abs" []) (← lit 4611686018)).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:the Float of a Time this far from 1970" []
    )
  binopM call .div (← call "__sr_plus" [← binopM call .mul (← var "s") (← lit 1000000000), ← var "n"]) (← floatLitM 10000000000 (-1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.float_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.float».body = Time__sr.«self.float» call := by
  simp only [TimeDeadline.Time__sr.«self.float», Time__sr.«self.float», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.gap(s, n)` を翻訳した Lean のコード。 -/
def Time__sr.«self.gap» (call : Callee) : RubyM Value := do
  call "Time__sr.float" [← var "s", ← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.gap_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.gap».body = Time__sr.«self.gap» call := by
  simp only [TimeDeadline.Time__sr.«self.gap», Time__sr.«self.gap», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.at_parts(s, n, r, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.at_parts» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .le (← dispatch call (← var "s") "abs" []) (← lit 4611686018427387904)).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a Time this far from 1970" []
    )
  call "Time__sr.raw" [← call "__sr_plus" [← var "s", ← dispatch call (← var "n") "div" [← lit 1000000000]], ← binopM call .mod (← var "n") (← lit 1000000000), ← var "r", ← var "z", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.at_parts_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.at_parts».body = Time__sr.«self.at_parts» call := by
  simp only [TimeDeadline.Time__sr.«self.at_parts», Time__sr.«self.at_parts», denote_unfold] <;> rfl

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
theorem Time__sr.«self.split_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.split».body = Time__sr.«self.split» call := by
  simp only [TimeDeadline.Time__sr.«self.split», Time__sr.«self.split», denote_unfold] <;> rfl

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
  let _ ← assign "low" (← call "__sr_plus" [← call "__sr_plus" [← binopM call .mul (← binopM call .mod (← var "h") (← lit 67108864)) (← lit 134217728), ← binopM call .mul (← binopM call .mod (← var "k") (← lit 134217728)) (← lit 1000000000)], ← dispatch call (← binopM call .mul (← call "__sr_minus" [← var "m", ← var "k"]) (← lit 1000000000)) "floor" []])
  let _ ← assign "n" (← call "__sr_plus" [← dispatch call (← var "h") "div" [← lit 67108864], ← dispatch call (← var "low") "div" [← lit 9007199254740992]])
  let _ ← assign "r" (← orM (do binopM call .gt (← binopM call .mod (← var "low") (← lit 9007199254740992)) (← lit 0)) (do binopM call .gt (← var "m") (← var "k")))
  let _ ← if (← binopM call .ge (← var "x") (← lit 0)).truthy then (do
      returnM (← arrLit [← var "s", ← var "n", ← var "r"])
    ) else (do
      pure .nil
    )
  let _ ← if (← var "r").truthy then (do
      assign "n" (← call "__sr_plus" [← var "n", ← lit 1])
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← var "n") (← lit 0)).truthy then
    arrLit [← dispatch call (← var "s") "-@" [], ← lit 0, ← var "r"]
  else
    arrLit [← call "__sr_minus" [← dispatch call (← var "s") "-@" [], ← lit 1], ← binopM call .sub (← lit 1000000000) (← var "n"), ← var "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.split_float_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.split_float».body = Time__sr.«self.split_float» call := by
  simp only [TimeDeadline.Time__sr.«self.split_float», Time__sr.«self.split_float», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.at(x, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.at» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Time__sr_v" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "__sr_time_with" [← (if (← binopM call .eq (← var "z") (← symLit "keep")).truthy then (do dispatch call (← var "x") "__sr_time_z" []) else (do var "z"))])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "NilClass" (← var "x")) (do isAM "String" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't convert ", ← call "__sr_text" [← dispatch call .nil "%conv" [← strLit "%class", ← var "x"]], ← strLit " into an exact number"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "Integer" (← var "x")) (do isAM "Float" (← var "x"))) (do isAM "Rational" (← var "x"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Time.at with this value" []
    )
  let _ ← assign "a" (← call "Time__sr.split" [← var "x"])
  call "Time__sr.raw" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "a") "[]" [← lit 1], ← dispatch call (← var "a") "[]" [← lit 2], ← (if (← binopM call .eq (← var "z") (← symLit "keep")).truthy then (do pure .nil) else (do var "z")), ← (if (← andM (do isAM "Float" (← var "x")) (do dispatch call (← var "a") "[]" [← lit 2])).truthy then (do var "x") else (do pure .nil))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.at_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.at».body = Time__sr.«self.at» call := by
  simp only [TimeDeadline.Time__sr.«self.at», Time__sr.«self.at», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.at_sub(x, sub, unit, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.at_sub» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← var "x")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Time.at with this value and a fraction" []
    )
  let _ ← if (← orM (do binopM call .eq (← var "unit") (← symLit "microsecond")) (do binopM call .eq (← var "unit") (← symLit "usec"))).truthy then (do
      assign "k" (← lit 1000)
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "unit") (← symLit "millisecond")).truthy then (do
      assign "k" (← lit 1000000)
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .eq (← var "unit") (← symLit "nsec")) (do binopM call .eq (← var "unit") (← symLit "nanosecond"))).truthy then (do
      assign "k" (← lit 1)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "k")).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "unexpected unit: ", ← call "__sr_text" [← var "unit"]])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do isAM "Integer" (← var "sub")) (do isAM "Float" (← var "sub"))) (do isAM "Rational" (← var "sub"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Time.at with this fraction" []
    )
  let _ ← assign "a" (← call "Time__sr.split" [← var "sub"])
  let _ ← assign "b" (← call "Time__sr.split" [← var "x"])
  let _ ← assign "n" (← call "Time__sr.nanos" [← var "a", ← var "k"])
  call "Time__sr.raw" [← call "__sr_plus" [← call "__sr_plus" [← dispatch call (← var "b") "[]" [← lit 0], ← dispatch call (← var "n") "[]" [← lit 0]], ← dispatch call (← dispatch call (← var "n") "[]" [← lit 1]) "div" [← lit 1000000000]], ← binopM call .mod (← dispatch call (← var "n") "[]" [← lit 1]) (← lit 1000000000), ← dispatch call (← var "n") "[]" [← lit 2], ← (if (← binopM call .eq (← var "z") (← symLit "keep")).truthy then (do pure .nil) else (do var "z")), .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.at_sub_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.at_sub».body = Time__sr.«self.at_sub» call := by
  simp only [TimeDeadline.Time__sr.«self.at_sub», Time__sr.«self.at_sub», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.nanos(a, k)` を翻訳した Lean のコード。 -/
def Time__sr.«self.nanos» (call : Callee) : RubyM Value := do
  let _ ← assign "per" (← dispatch call (← lit 1000000000) "div" [← var "k"])
  let _ ← assign "t" (← binopM call .mul (← dispatch call (← var "a") "[]" [← lit 1]) (← var "k"))
  arrLit [← dispatch call (← dispatch call (← var "a") "[]" [← lit 0]) "div" [← var "per"], ← call "__sr_plus" [← binopM call .mul (← binopM call .mod (← dispatch call (← var "a") "[]" [← lit 0]) (← var "per")) (← var "k"), ← dispatch call (← var "t") "div" [← lit 1000000000]], ← orM (do dispatch call (← var "a") "[]" [← lit 2]) (do binopM call .gt (← binopM call .mod (← var "t") (← lit 1000000000)) (← lit 0))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.nanos_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.nanos».body = Time__sr.«self.nanos» call := by
  simp only [TimeDeadline.Time__sr.«self.nanos», Time__sr.«self.nanos», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.at_list(xs, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.at_list» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do dispatch call (← var "xs") "empty?" []) (do binopM call .gt (← dispatch call (← var "xs") "size" []) (← lit 3))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← call "__sr_text" [← dispatch call (← var "xs") "size" []], ← strLit ", expected 1..3)"])
    ) else (do
      pure .nil
    )
  if (← binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 1)).truthy then
    call "Time__sr.at" [← dispatch call (← var "xs") "[]" [← lit 0], ← var "z"]
  else
    call "Time__sr.at_sub" [← dispatch call (← var "xs") "[]" [← lit 0], ← dispatch call (← var "xs") "[]" [← lit 1], ← (if (← binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 3)).truthy then (do dispatch call (← var "xs") "[]" [← lit 2]) else (do symLit "microsecond")), ← var "z"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.at_list_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.at_list».body = Time__sr.«self.at_list» call := by
  simp only [TimeDeadline.Time__sr.«self.at_list», Time__sr.«self.at_list», denote_unfold] <;> rfl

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
theorem Time__sr.«self.whole_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.whole».body = Time__sr.«self.whole» call := by
  simp only [TimeDeadline.Time__sr.«self.whole», Time__sr.«self.whole», denote_unfold] <;> rfl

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
    call "__sr_plus" [← var "i", ← lit 1]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.month_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.month».body = Time__sr.«self.month» call := by
  simp only [TimeDeadline.Time__sr.«self.month», Time__sr.«self.month», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.part(xs, i, default)` を翻訳した Lean のコード。 -/
def Time__sr.«self.part» (call : Callee) : RubyM Value := do
  if (← isAM "NilClass" (← dispatch call (← var "xs") "[]" [← var "i"])).truthy then
    var "default"
  else
    call "Time__sr.whole" [← dispatch call (← var "xs") "[]" [← var "i"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.part_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.part».body = Time__sr.«self.part» call := by
  simp only [TimeDeadline.Time__sr.«self.part», Time__sr.«self.part», denote_unfold] <;> rfl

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
theorem Time__sr.«self.seconds_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.seconds».body = Time__sr.«self.seconds» call := by
  simp only [TimeDeadline.Time__sr.«self.seconds», Time__sr.«self.seconds», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.fit(x, max)` を翻訳した Lean のコード。 -/
def Time__sr.«self.fit» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do binopM call .lt (← var "x") (← lit 0)) (do binopM call .gt (← var "x") (← var "max"))).truthy then (do
      dispatch call .nil "%oom:a part of a Time far out of range" []
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.fit_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.fit».body = Time__sr.«self.fit» call := by
  simp only [TimeDeadline.Time__sr.«self.fit», Time__sr.«self.fit», denote_unfold] <;> rfl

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
theorem Time__sr.«self.fields_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.fields».body = Time__sr.«self.fields» call := by
  simp only [TimeDeadline.Time__sr.«self.fields», Time__sr.«self.fields», denote_unfold] <;> rfl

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
  arrLit [← call "__sr_plus" [← call "__sr_plus" [← call "__sr_plus" [← binopM call .mul (← call "Time__sr.days" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "a") "[]" [← lit 1], ← dispatch call (← var "a") "[]" [← lit 2]]) (← lit 86400), ← binopM call .mul (← dispatch call (← var "a") "[]" [← lit 3]) (← lit 3600)], ← binopM call .mul (← dispatch call (← var "a") "[]" [← lit 4]) (← lit 60)], ← dispatch call (← var "a") "[]" [← lit 5]], ← dispatch call (← var "a") "[]" [← lit 6], ← dispatch call (← var "a") "[]" [← lit 7]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.build_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.build».body = Time__sr.«self.build» call := by
  simp only [TimeDeadline.Time__sr.«self.build», Time__sr.«self.build», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.ordered(xs)` を翻訳した Lean のコード。 -/
def Time__sr.«self.ordered» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 10)).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "xs")
    )
  arrLit [← dispatch call (← var "xs") "[]" [← lit 5], ← dispatch call (← var "xs") "[]" [← lit 4], ← dispatch call (← var "xs") "[]" [← lit 3], ← dispatch call (← var "xs") "[]" [← lit 2], ← dispatch call (← var "xs") "[]" [← lit 1], ← dispatch call (← var "xs") "[]" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.ordered_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.ordered».body = Time__sr.«self.ordered» call := by
  simp only [TimeDeadline.Time__sr.«self.ordered», Time__sr.«self.ordered», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.utc(xs)` を翻訳した Lean のコード。 -/
def Time__sr.«self.utc» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do dispatch call (← var "xs") "empty?" []) (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 8))) (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 9))) (do binopM call .gt (← dispatch call (← var "xs") "size" []) (← lit 10))).truthy then (do
      dispatch call .nil "%oom:Time.utc with this number of arguments" []
    ) else (do
      pure .nil
    )
  call "Time__sr.fraction" [← call "Time__sr.build" [← call "Time__sr.fields" [← call "Time__sr.ordered" [← var "xs"]]], ← (if (← binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 7)).truthy then (do dispatch call (← var "xs") "[]" [← lit 6]) else (do pure .nil)), ← symLit "utc"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.utc_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.utc».body = Time__sr.«self.utc» call := by
  simp only [TimeDeadline.Time__sr.«self.utc», Time__sr.«self.utc», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.fraction(a, usec, z)` を翻訳した Lean のコード。 -/
def Time__sr.«self.fraction» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "usec")).truthy then (do
      returnM (← call "Time__sr.raw" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "a") "[]" [← lit 1], ← dispatch call (← var "a") "[]" [← lit 2], ← var "z", .nil])
    ) else (do
      pure .nil
    )
  let _ ← assign "u" (← (if (← isAM "String" (← var "usec")).truthy then (do call "Time__sr.whole" [← var "usec"]) else (do var "usec")))
  let _ ← if (← orM (do orM (do isAM "Integer" (← var "u")) (do isAM "Float" (← var "u"))) (do isAM "Rational" (← var "u"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:this value as microseconds" []
    )
  let _ ← if (← orM (do binopM call .lt (← var "u") (← lit 0)) (do binopM call .ge (← var "u") (← lit 1000000))).truthy then (do
      raiseCM "ArgumentError" (← strLit "subsecx out of range")
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← call "Time__sr.nanos" [← call "Time__sr.split" [← var "u"], ← lit 1000])
  call "Time__sr.raw" [← dispatch call (← var "a") "[]" [← lit 0], ← dispatch call (← var "n") "[]" [← lit 1], ← dispatch call (← var "n") "[]" [← lit 2], ← var "z", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.fraction_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.fraction».body = Time__sr.«self.fraction» call := by
  simp only [TimeDeadline.Time__sr.«self.fraction», Time__sr.«self.fraction», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.raw(s, n, r, z, f)` を翻訳した Lean のコード。 -/
def Time__sr.«self.raw» (call : Callee) : RubyM Value := do
  newObj call "Time__sr_v" [← newObj call "Time__sr_parts" [← var "s", ← var "n", ← var "r", ← var "z", ← var "f", .nil]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.raw_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.raw».body = Time__sr.«self.raw» call := by
  simp only [TimeDeadline.Time__sr.«self.raw», Time__sr.«self.raw», denote_unfold] <;> rfl

/-- `module Time__sr` の `def self.text(x, d = 0)` を翻訳した Lean のコード。 -/
def Time__sr.«self.text» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .gt (← var "d") (← lit 20)).truthy then (do
      dispatch call .nil "%oom:a deeply nested value as a String" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Array" (← var "x")).truthy then (do
      returnM (← call "__sr_plus" [← binopM call .add (← strLit "[") (← call "__sr_join" [← sendBlock call (← var "x") "map" [] (blockM ["y"] ["y"] (do
        call "Time__sr.text" [← var "y", ← call "__sr_plus" [← var "d", ← lit 1]]
      )), ← strLit ", "]), ← strLit "]"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do notM (← isAM "Hash" (← var "x"))) (do dispatch call (← var "x") "empty?" [])).truthy then (do
      returnM (← dispatch call (← var "x") "inspect" [])
    ) else (do
      pure .nil
    )
  call "__sr_plus" [← binopM call .add (← strLit "{") (← call "__sr_join" [← sendBlock call (← var "x") "map" [] (blockM ["k", "v"] ["k", "v"] (do
    call "__sr_plus" [← (if (← isAM "Symbol" (← var "k")).truthy then (do dispatch call (← dispatch call (← dispatch call (← dispatch call .nil "%conv" [← strLit "%hash_lit", ← var "k", ← lit 0]) "inspect" []) "delete_prefix" [← strLit "{"]) "delete_suffix" [← strLit "0}"]) else (do call "__sr_plus" [← call "Time__sr.text" [← var "k", ← call "__sr_plus" [← var "d", ← lit 1]], ← strLit " => "])), ← call "Time__sr.text" [← var "v", ← call "__sr_plus" [← var "d", ← lit 1]]]
  )), ← strLit ", "]), ← strLit "}"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Time__sr.«self.text_eq» (call : Callee) : denote call TimeDeadline.Time__sr.«self.text».body = Time__sr.«self.text» call := by
  simp only [TimeDeadline.Time__sr.«self.text», Time__sr.«self.text», denote_unfold] <;> rfl

/-- `class Deadline` の `def days_left(today)` を翻訳した Lean のコード。 -/
def Deadline.«days_left» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_minus" [← dispatch call (← selfVal) "to_i" [], ← dispatch call (← var "today") "to_i" []]) "div" [← lit 86400]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Deadline.«days_left_eq» (call : Callee) : denote call TimeDeadline.Deadline.«days_left».body = Deadline.«days_left» call := by
  simp only [TimeDeadline.Deadline.«days_left», Deadline.«days_left», denote_unfold] <;> rfl

/-- `class Deadline` の `def self.end_of(year, month)` を翻訳した Lean のコード。 -/
def Deadline.«self.end_of» (call : Callee) : RubyM Value := do
  let _ ← assign "after" (← (if (← binopM call .eq (← var "month") (← lit 12)).truthy then (do call "Deadline.utc" [← call "__sr_plus" [← var "year", ← lit 1], ← lit 1, ← lit 1]) else (do call "Deadline.utc" [← var "year", ← call "__sr_plus" [← var "month", ← lit 1], ← lit 1])))
  dispatch call (← call "Deadline.at" [← call "__sr_minus" [← var "after", ← lit 1]]) "utc" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Deadline.«self.end_of_eq» (call : Callee) : denote call TimeDeadline.Deadline.«self.end_of».body = Deadline.«self.end_of» call := by
  simp only [TimeDeadline.Deadline.«self.end_of», Deadline.«self.end_of», denote_unfold] <;> rfl

/-- `class Deadline` の `def self.__sr_time_into(t)` を翻訳した Lean のコード。 -/
def Deadline.«self.__sr_time_into» (call : Callee) : RubyM Value := do
  newObj call "Deadline" [← dispatch call (← var "t") "__sr_time_parts" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Deadline.«self.__sr_time_into_eq» (call : Callee) : denote call TimeDeadline.Deadline.«self.__sr_time_into».body = Deadline.«self.__sr_time_into» call := by
  simp only [TimeDeadline.Deadline.«self.__sr_time_into», Deadline.«self.__sr_time_into», denote_unfold] <;> rfl

/-- `class Deadline` の `def self.at(*xs)` を翻訳した Lean のコード。 -/
def Deadline.«self.at» (call : Callee) : RubyM Value := do
  call "Deadline.__sr_time_into" [← call "Time__sr.at_list" [← var "xs", ← symLit "keep"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Deadline.«self.at_eq» (call : Callee) : denote call TimeDeadline.Deadline.«self.at».body = Deadline.«self.at» call := by
  simp only [TimeDeadline.Deadline.«self.at», Deadline.«self.at», denote_unfold] <;> rfl

/-- `class Deadline` の `def self.utc(*xs)` を翻訳した Lean のコード。 -/
def Deadline.«self.utc» (call : Callee) : RubyM Value := do
  call "Deadline.__sr_time_into" [← call "Time__sr.utc" [← var "xs"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Deadline.«self.utc_eq» (call : Callee) : denote call TimeDeadline.Deadline.«self.utc».body = Deadline.«self.utc» call := by
  simp only [TimeDeadline.Deadline.«self.utc», Deadline.«self.utc», denote_unfold] <;> rfl

/-- `def make(klass, seconds)` を翻訳した Lean のコード（引数はローカル変数 `klass`, `seconds`）。 -/
def «make» (call : Callee) : RubyM Value := do
  dispatch call (← var "klass") "at" [← var "seconds"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «make_eq» (call : Callee) : denote call TimeDeadline.«make».body = «make» call := by
  simp only [TimeDeadline.«make», «make», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TimeDeadline.Code
