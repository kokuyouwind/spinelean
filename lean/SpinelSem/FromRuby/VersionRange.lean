-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/version_range.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.VersionRange

open SpinelSem

/-- `def __sr_clamp(x, a, b = :__sr_none)` -/
def «__sr_clamp» : MethodDef where
  name := "__sr_clamp"
  params := ["x", "a", "b"]
  body := (.seq (.ite (.opCall .eq (.sym "__sr_none") (.var "b")) (.ret (.call "__sr_clamp_in" [(.var "x"), (.var "a")])) .nil) (.seq (.ite (.andOp (.andOp (.isA (.var "x") "String") (.orOp (.isA (.var "a") "NilClass") (.isA (.var "a") "String"))) (.orOp (.isA (.var "b") "NilClass") (.isA (.var "b") "String"))) .nil (.ret (.send (.var "x") "clamp" [(.var "a"), (.var "b")]))) (.call "__sr_clamp_text" [(.var "x"), (.var "a"), (.var "b")])))
  defaults := [(.sym "__sr_none")]

/-- `def __sr_clamp_text(x, a, b)` -/
def «__sr_clamp_text» : MethodDef where
  name := "__sr_clamp_text"
  params := ["x", "a", "b"]
  body := (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "a") "NilClass")) (.notOp (.isA (.var "b") "NilClass"))) (.opCall .gt (.var "a") (.var "b"))) (.raiseC "ArgumentError" (.str "min argument must be less than or equal to max argument")) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "a") "NilClass")) (.opCall .lt (.var "x") (.var "a"))) (.ret (.var "a")) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "b") "NilClass")) (.opCall .gt (.var "x") (.var "b"))) (.ret (.var "b")) .nil) (.var "x"))))

/-- `def __sr_clamp_in(x, r)` -/
def «__sr_clamp_in» : MethodDef where
  name := "__sr_clamp_in"
  params := ["x", "r"]
  body := (.seq (.ite (.andOp (.andOp (.andOp (.isA (.var "x") "String") (.isA (.var "r") "Range")) (.orOp (.isA (.send (.var "r") "begin" []) "NilClass") (.isA (.send (.var "r") "begin" []) "String"))) (.orOp (.isA (.send (.var "r") "end" []) "NilClass") (.isA (.send (.var "r") "end" []) "String"))) .nil (.ret (.send (.var "x") "clamp" [(.var "r")]))) (.seq (.ite (.andOp (.send (.var "r") "exclude_end?" []) (.notOp (.isA (.send (.var "r") "end" []) "NilClass"))) (.raiseC "ArgumentError" (.str "cannot clamp with an exclusive range")) .nil) (.call "__sr_clamp_text" [(.var "x"), (.send (.var "r") "begin" []), (.send (.var "r") "end" [])])))

/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` -/
def Enumerator__sr_1.«initialize» : MethodDef where
  name := "initialize"
  params := ["__sr_r"]
  body := (.ivarSet "@__sr_r" (.var "__sr_r"))

/-- `class Enumerator__sr_1` の `def each()` -/
def Enumerator__sr_1.«each» : MethodDef where
  name := "each"
  params := []
  body := (.sendBlock (.ivar "@__sr_r") "each" [] ["a"] ["a"] (.yield [(.var "a")]))

/-- `class Enumerator__sr_1` -/
def «Enumerator__sr_1» : ClassDef where
  name := "Enumerator__sr_1"
  members := [.defn Enumerator__sr_1.«initialize», .defn Enumerator__sr_1.«each»]

/-- `class Range__sr_v` の `def initialize(a, b, x)` -/
def Range__sr_v.«initialize» : MethodDef where
  name := "initialize"
  params := ["a", "b", "x"]
  body := (.seq (.ivarSet "@a" (.var "a")) (.seq (.ivarSet "@b" (.var "b")) (.ivarSet "@x" (.var "x"))))

/-- `class Range__sr_v` の `def __sr_library()` -/
def Range__sr_v.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class Range__sr_v` の `def __sr_made()` -/
def Range__sr_v.«__sr_made» : MethodDef where
  name := "__sr_made"
  params := []
  body := (.seq (.ite (.andOp (.andOp (.notOp (.isA (.ivar "@a") "NilClass")) (.notOp (.isA (.ivar "@b") "NilClass"))) (.isA (.send .self "__sr_compare" [(.ivar "@a"), (.ivar "@b")]) "NilClass")) (.raiseC "ArgumentError" (.str "bad value for range")) .nil) .self)

/-- `class Range__sr_v` の `def begin()` -/
def Range__sr_v.«begin» : MethodDef where
  name := "begin"
  params := []
  body := (.ivar "@a")

/-- `class Range__sr_v` の `def end()` -/
def Range__sr_v.«end» : MethodDef where
  name := "end"
  params := []
  body := (.ivar "@b")

/-- `class Range__sr_v` の `def exclude_end?()` -/
def Range__sr_v.«exclude_end?» : MethodDef where
  name := "exclude_end?"
  params := []
  body := (.ivar "@x")

/-- `class Range__sr_v` の `def __sr_compare(a, b)` -/
def Range__sr_v.«__sr_compare» : MethodDef where
  name := "__sr_compare"
  params := ["a", "b"]
  body := (.seq (.ite (.andOp (.isA (.var "a") "String") (.notOp (.isA (.var "b") "String"))) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "b") "NilClass") (.isA (.var "b") "Numeric")) (.isA (.var "b") "Symbol")) (.isA (.var "b") "Array")) (.isA (.var "b") "Hash")) (.ret .nil) .nil) (.seq (.assign "c" (.send (.var "b") "<=>" [(.var "a")])) (.ret (.ite (.isA (.var "c") "NilClass") .nil (.neg (.var "c")))))) .nil) (.seq (.ite (.andOp (.isA (.var "a") "Numeric") (.orOp (.orOp (.orOp (.orOp (.isA (.var "b") "NilClass") (.isA (.var "b") "String")) (.isA (.var "b") "Symbol")) (.isA (.var "b") "Array")) (.isA (.var "b") "Hash"))) (.ret .nil) .nil) (.send (.var "a") "<=>" [(.var "b")])))

/-- `class Range__sr_v` の `def __sr_less(a, b)` -/
def Range__sr_v.«__sr_less» : MethodDef where
  name := "__sr_less"
  params := ["a", "b"]
  body := (.seq (.assign "c" (.send .self "__sr_compare" [(.var "a"), (.var "b")])) (.ite (.isA (.var "c") "NilClass") (.int 9) (.var "c")))

/-- `class Range__sr_v` の `def __sr_strings()` -/
def Range__sr_v.«__sr_strings» : MethodDef where
  name := "__sr_strings"
  params := []
  body := (.seq (.ite (.isA (.ivar "@b") "NilClass") (.seq (.assign "s" (.send (.interp [(.seq (.assign "%bt1v" (.ivar "@a")) (.ite (.orOp (.isA (.var "%bt1v") "Array") (.isA (.var "%bt1v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt1v")]) (.var "%bt1v")))]) "%str_new" [])) (.whileLoop (.bool true) (.seq (.assign "t" (.send (.var "s") "succ" [])) (.seq (.yield [(.var "s")]) (.assign "s" (.var "t")))))) .nil) (.sendBlock (.ivar "@a") "upto" [(.ivar "@b"), (.ivar "@x")] ["s"] ["s"] (.yield [(.var "s")])))

/-- `class Range__sr_v` の `def __sr_walks?()` -/
def Range__sr_v.«__sr_walks?» : MethodDef where
  name := "__sr_walks?"
  params := []
  body := (.seq (.ite (.orOp (.orOp (.isA (.ivar "@a") "String") (.isA (.ivar "@a") "Symbol")) (.isA (.ivar "@a") "Integer")) (.ret (.bool true)) .nil) (.seq (.ite (.orOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.ivar "@a") "NilClass") (.isA (.ivar "@a") "Numeric")) (.isA (.ivar "@a") "Array")) (.isA (.ivar "@a") "Hash")) (.isA (.ivar "@a") "TrueClass")) (.isA (.ivar "@a") "FalseClass")) (.call "__sr_time?" [(.ivar "@a")])) (.ret (.bool false)) .nil) (.isA (.ivar "@a") "Version")))

/-- `class Range__sr_v` の `def __sr_check()` -/
def Range__sr_v.«__sr_check» : MethodDef where
  name := "__sr_check"
  params := []
  body := (.seq (.ite (.notOp (.send .self "__sr_walks?" [])) (.raiseC "TypeError" (.interp [(.str "can't iterate from "), (.seq (.assign "%bt2v" (.send .nil "%conv" [(.str "%class"), (.ivar "@a")])) (.ite (.orOp (.isA (.var "%bt2v") "Array") (.isA (.var "%bt2v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt2v")]) (.var "%bt2v")))])) .nil) (.ite (.orOp (.andOp (.andOp (.isA (.ivar "@a") "Symbol") (.notOp (.isA (.ivar "@b") "NilClass"))) (.notOp (.isA (.ivar "@b") "Symbol"))) (.andOp (.andOp (.isA (.ivar "@a") "String") (.notOp (.isA (.ivar "@b") "NilClass"))) (.notOp (.isA (.ivar "@b") "String")))) (.send .nil "%oom:each of a Range from a Symbol to a value of another class" []) .nil))

/-- `class Range__sr_v` の `def each()` -/
def Range__sr_v.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite (.andOp (.notOp .blockGiven) (.orOp (.isA (.ivar "@a") "Integer") (.notOp (.send .self "__sr_walks?" [])))) (.ret (.send .nil "%conv" [(.str "%shown"), (.new "Enumerator" [(.new "Enumerator__sr_1" [.self]), (.sym "each"), .nil]), (.arr [.self, (.sym "each")])])) .nil) (.seq (.ite (.andOp (.andOp (.andOp (.notOp .blockGiven) (.notOp (.isA (.ivar "@b") "NilClass"))) (.orOp (.isA (.ivar "@a") "String") (.isA (.ivar "@a") "Symbol"))) (.orOp (.isA (.ivar "@b") "String") (.isA (.ivar "@b") "Symbol"))) (.ret (.send (.send .self "to_a" []) "each" [])) .nil) (.seq (.ite .blockGiven .nil (.send .nil "%oom:a Range method without a block" [])) (.seq (.send .self "__sr_check" []) (.seq (.ite (.isA (.ivar "@a") "String") (.sendBlock .self "__sr_strings" [] ["s"] ["s"] (.yield [(.var "s")])) (.ite (.isA (.ivar "@a") "Symbol") (.seq (.assign "s" (.send (.interp [(.seq (.assign "%bt4v" (.ivar "@a")) (.ite (.orOp (.isA (.var "%bt4v") "Array") (.isA (.var "%bt4v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt4v")]) (.var "%bt4v")))]) "%str_new" [])) (.seq (.ite (.isA (.ivar "@b") "NilClass") (.whileLoop (.bool true) (.seq (.yield [(.send (.var "s") "to_sym" [])]) (.assign "s" (.send (.var "s") "succ" [])))) .nil) (.sendBlock (.var "s") "upto" [(.interp [(.seq (.assign "%bt3v" (.ivar "@b")) (.ite (.orOp (.isA (.var "%bt3v") "Array") (.isA (.var "%bt3v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt3v")]) (.var "%bt3v")))]), (.ivar "@x")] ["t"] ["t"] (.yield [(.send (.var "t") "to_sym" [])])))) (.ite (.isA (.ivar "@b") "NilClass") (.seq (.assign "v" (.ivar "@a")) (.whileLoop (.bool true) (.seq (.yield [(.var "v")]) (.assign "v" (.send (.var "v") "succ" []))))) (.seq (.assign "v" (.ivar "@a")) (.seq (.assign "c" (.send .self "__sr_less" [(.var "v"), (.ivar "@b")])) (.whileLoop (.ite (.ivar "@x") (.opCall .lt (.var "c") (.int 0)) (.opCall .le (.var "c") (.int 0))) (.seq (.yield [(.var "v")]) (.seq (.ite (.opCall .eq (.var "c") (.int 0)) (.brk .nil) .nil) (.seq (.assign "v" (.send (.var "v") "succ" [])) (.assign "c" (.send .self "__sr_less" [(.var "v"), (.ivar "@b")]))))))))))) .self)))))

/-- `class Range__sr_v` の `def to_a()` -/
def Range__sr_v.«to_a» : MethodDef where
  name := "to_a"
  params := []
  body := (.seq (.ite (.isA (.ivar "@b") "NilClass") (.raiseC "RangeError" (.str "cannot convert endless range to an array")) .nil) (.seq (.assign "a" (.arr [])) (.seq (.sendBlock .self "each" [] ["v"] ["v"] (.send (.var "a") "<<" [(.var "v")])) (.var "a"))))

/-- `class Range__sr_v` の `def size()` -/
def Range__sr_v.«size» : MethodDef where
  name := "size"
  params := []
  body := (.seq (.ite (.isA (.ivar "@a") "Integer") (.send .nil "%oom:size of a Range from an Integer to a Rational" []) .nil) (.seq (.ite (.notOp (.send .self "__sr_walks?" [])) (.raiseC "TypeError" (.interp [(.str "can't iterate from "), (.seq (.assign "%bt5v" (.send .nil "%conv" [(.str "%class"), (.ivar "@a")])) (.ite (.orOp (.isA (.var "%bt5v") "Array") (.isA (.var "%bt5v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt5v")]) (.var "%bt5v")))])) .nil) .nil))

/-- `class Range__sr_v` の `def first(*n)` -/
def Range__sr_v.«first» : MethodDef where
  name := "first"
  params := []
  body := (.seq (.ite (.andOp (.opCall .gt (.send (.var "n") "size" []) (.int 1)) (.notOp (.isA (.ivar "@a") "NilClass"))) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.seq (.assign "%bt6v" (.send (.var "n") "size" [])) (.ite (.orOp (.isA (.var "%bt6v") "Array") (.isA (.var "%bt6v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt6v")]) (.var "%bt6v"))), (.str ", expected 1)")])) .nil) (.seq (.ite (.isA (.ivar "@a") "NilClass") (.raiseC "RangeError" (.str "cannot get the first element of beginless range")) .nil) (.seq (.ite (.send (.var "n") "empty?" []) (.ret (.ivar "@a")) .nil) (.seq (.assign "m" (.send .self "__sr_count" [(.send (.var "n") "[]" [(.int 0)]), (.str "negative array size (or size too big)")])) (.seq (.assign "a" (.arr [])) (.seq (.sendBlock .self "each" [] ["v"] ["v"] (.seq (.ite (.opCall .eq (.send (.var "a") "size" []) (.var "m")) (.brk .nil) .nil) (.send (.var "a") "<<" [(.var "v")]))) (.var "a")))))))
  rest := some "n"

/-- `class Range__sr_v` の `def __sr_count(n, m)` -/
def Range__sr_v.«__sr_count» : MethodDef where
  name := "__sr_count"
  params := ["n", "m"]
  body := (.seq (.ite (.isA (.var "n") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "n") "Integer") .nil (.send .nil "%oom:first(n) of a Range with a value other than an Integer" [])) (.seq (.ite (.opCall .lt (.var "n") (.int 0)) (.raiseC "ArgumentError" (.send .nil "%conv" [(.str "%msg"), (.var "m")])) .nil) (.var "n"))))

/-- `class Range__sr_v` の `def last(*n)` -/
def Range__sr_v.«last» : MethodDef where
  name := "last"
  params := []
  body := (.seq (.ite (.andOp (.opCall .gt (.send (.var "n") "size" []) (.int 1)) (.notOp (.isA (.ivar "@b") "NilClass"))) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.seq (.assign "%bt7v" (.send (.var "n") "size" [])) (.ite (.orOp (.isA (.var "%bt7v") "Array") (.isA (.var "%bt7v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt7v")]) (.var "%bt7v"))), (.str ", expected 0..1)")])) .nil) (.seq (.ite (.isA (.ivar "@b") "NilClass") (.raiseC "RangeError" (.str "cannot get the last element of endless range")) .nil) (.ite (.send (.var "n") "empty?" []) (.ivar "@b") (.send (.send .self "to_a" []) "last" [(.send (.var "n") "[]" [(.int 0)])]))))
  rest := some "n"

/-- `class Range__sr_v` の `def max(*n, &f)` -/
def Range__sr_v.«max» : MethodDef where
  name := "max"
  params := []
  body := (.seq (.ite (.andOp (.opCall .gt (.send (.var "n") "size" []) (.int 1)) (.notOp (.isA (.ivar "@b") "NilClass"))) (.raiseC "ArgumentError" (.interp [(.str "wrong number of arguments (given "), (.seq (.assign "%bt10v" (.send (.var "n") "size" [])) (.ite (.orOp (.isA (.var "%bt10v") "Array") (.isA (.var "%bt10v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt10v")]) (.var "%bt10v"))), (.str ", expected 0..1)")])) .nil) (.seq (.ite (.isA (.ivar "@b") "NilClass") (.raiseC "RangeError" (.str "cannot get the maximum of endless range")) .nil) (.seq (.ite (.orOp (.orOp (.notOp (.isA (.cvar "f") "NilClass")) (.notOp (.send (.var "n") "empty?" []))) (.andOp (.ivar "@x") (.notOp (.isA (.ivar "@b") "Numeric")))) (.seq (.ite (.isA (.ivar "@a") "NilClass") (.raiseC "RangeError" (.str "cannot get the maximum of beginless range with custom comparison method")) .nil) (.seq (.ite (.isA (.cvar "f") "NilClass") (.ret (.ite (.send (.var "n") "empty?" []) (.send (.send .self "to_a" []) "max" []) (.ite (.ivar "@x") (.send (.send .self "to_a" []) "max" [(.send (.var "n") "[]" [(.int 0)])]) (.send (.send (.send .self "to_a" []) "last" [(.send (.var "n") "[]" [(.int 0)])]) "reverse" [])))) .nil) (.ret (.ite (.send (.var "n") "empty?" []) (.seq (.assign "%bp8r" (.send .self "to_a" [])) (.ite (.ite (.isA (.var "%bp8r") "Range__sr_v") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp8r") "Array") (.isA (.var "%bp8r") "Hash")) (.isA (.var "%bp8r") "Range")) (.isA (.var "%bp8r") "Integer")) (.isA (.var "%bp8r") "String")) (.isA (.var "%bp8r") "Enumerator"))) (.sendBlock (.var "%bp8r") "max" [] ["a", "b"] ["a", "b"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")])) (.sendProc (.var "%bp8r") "max" [] (.procLit false ["a", "b"] ["f"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")]))))) (.seq (.assign "%bp9r" (.send .self "to_a" [])) (.seq (.assign "%bp9a0" (.send (.var "n") "[]" [(.int 0)])) (.ite (.ite (.isA (.var "%bp9r") "Range__sr_v") (.bool false) (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp9r") "Array") (.isA (.var "%bp9r") "Hash")) (.isA (.var "%bp9r") "Range")) (.isA (.var "%bp9r") "Integer")) (.isA (.var "%bp9r") "String")) (.isA (.var "%bp9r") "Enumerator"))) (.sendBlock (.var "%bp9r") "max" [(.var "%bp9a0")] ["a", "b"] ["a", "b"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")])) (.sendProc (.var "%bp9r") "max" [(.var "%bp9a0")] (.procLit false ["a", "b"] ["f"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")])))))))))) .nil) (.seq (.ite (.ivar "@x") (.send .nil "%oom:max of a Range that excludes a number" []) .nil) (.seq (.ite (.isA (.ivar "@a") "NilClass") (.ret (.ivar "@b")) .nil) (.ite (.opCall .gt (.send .self "__sr_less" [(.ivar "@a"), (.ivar "@b")]) (.int 0)) .nil (.ivar "@b")))))))
  blockParam := some "f"
  rest := some "n"

/-- `class Range__sr_v` の `def cover?(v)` -/
def Range__sr_v.«cover?» : MethodDef where
  name := "cover?"
  params := ["v"]
  body := (.seq (.ite (.orOp (.isA (.var "v") "Range") (.isA (.var "v") "Range__sr_v")) (.ret (.send .self "__sr_cover_range" [(.var "v")])) .nil) (.send .self "__sr_inside" [(.var "v")]))

/-- `class Range__sr_v` の `def __sr_inside(v)` -/
def Range__sr_v.«__sr_inside» : MethodDef where
  name := "__sr_inside"
  params := ["v"]
  body := (.seq (.ite (.orOp (.isA (.ivar "@a") "NilClass") (.opCall .le (.send .self "__sr_less" [(.ivar "@a"), (.var "v")]) (.int 0))) .nil (.ret (.bool false))) (.orOp (.isA (.ivar "@b") "NilClass") (.ite (.ivar "@x") (.opCall .lt (.send .self "__sr_less" [(.var "v"), (.ivar "@b")]) (.int 0)) (.opCall .le (.send .self "__sr_less" [(.var "v"), (.ivar "@b")]) (.int 0)))))

/-- `class Range__sr_v` の `def __sr_cover_range(r)` -/
def Range__sr_v.«__sr_cover_range» : MethodDef where
  name := "__sr_cover_range"
  params := ["r"]
  body := (.seq (.assign "a" (.send (.var "r") "begin" [])) (.seq (.assign "b" (.send (.var "r") "end" [])) (.seq (.ite (.andOp (.notOp (.isA (.ivar "@b") "NilClass")) (.isA (.var "b") "NilClass")) (.ret (.bool false)) .nil) (.seq (.ite (.andOp (.notOp (.isA (.ivar "@a") "NilClass")) (.isA (.var "a") "NilClass")) (.ret (.bool false)) .nil) (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "a") "NilClass")) (.notOp (.isA (.var "b") "NilClass"))) (.ite (.send (.var "r") "exclude_end?" []) (.opCall .ge (.send .self "__sr_less" [(.var "a"), (.var "b")]) (.int 0)) (.opCall .gt (.send .self "__sr_less" [(.var "a"), (.var "b")]) (.int 0)))) (.ret (.bool false)) .nil) (.seq (.ite (.andOp (.notOp (.isA (.var "a") "NilClass")) (.notOp (.send .self "cover?" [(.var "a")]))) (.ret (.bool false)) .nil) (.seq (.ite (.isA (.ivar "@b") "NilClass") (.ret (.orOp (.orOp (.notOp (.isA (.var "b") "NilClass")) (.notOp (.ivar "@x"))) (.send (.var "r") "exclude_end?" []))) .nil) (.seq (.ite (.isA (.var "b") "NilClass") (.ret (.bool true)) .nil) (.seq (.assign "c" (.send .self "__sr_compare" [(.ivar "@b"), (.var "b")])) (.seq (.ite (.isA (.var "c") "NilClass") (.ret (.bool false)) .nil) (.seq (.ite (.opCall .eq (.ivar "@x") (.send (.var "r") "exclude_end?" [])) (.ret (.opCall .ge (.var "c") (.int 0))) .nil) (.seq (.ite (.ivar "@x") (.ret (.opCall .gt (.var "c") (.int 0))) .nil) (.seq (.ite (.opCall .ge (.var "c") (.int 0)) (.ret (.bool true)) .nil) (.send .nil "%oom:cover? of a Range that excludes its end" []))))))))))))))

/-- `class Range__sr_v` の `def __sr_shown()` -/
def Range__sr_v.«__sr_shown» : MethodDef where
  name := "__sr_shown"
  params := []
  body := (.send (.interp [(.seq (.assign "%bt11v" (.ivar "@a")) (.ite (.orOp (.isA (.var "%bt11v") "Array") (.isA (.var "%bt11v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt11v")]) (.var "%bt11v"))), (.seq (.assign "%bt12v" (.ite (.ivar "@x") (.str "...") (.str ".."))) (.ite (.orOp (.isA (.var "%bt12v") "Array") (.isA (.var "%bt12v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt12v")]) (.var "%bt12v"))), (.seq (.assign "%bt13v" (.ivar "@b")) (.ite (.orOp (.isA (.var "%bt13v") "Array") (.isA (.var "%bt13v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt13v")]) (.var "%bt13v")))]) "%str_new" [])

/-- `class Range__sr_v` の `def inspect()` -/
def Range__sr_v.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send (.interp [(.seq (.assign "%bt15v" (.ite (.andOp (.isA (.ivar "@a") "NilClass") (.notOp (.isA (.ivar "@b") "NilClass"))) (.str "") (.seq (.assign "%bt14v" (.ivar "@a")) (.ite (.orOp (.isA (.var "%bt14v") "Array") (.isA (.var "%bt14v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt14v")]) (.ite (.isA (.var "%bt14v") "Enumerator") (.send (.send .nil "%conv" [(.str "%inspect"), (.arr [(.var "%bt14v")])]) "[]" [(.range (.int 1) (.int (-2)) false)]) (.send (.var "%bt14v") "inspect" [])))))) (.ite (.orOp (.isA (.var "%bt15v") "Array") (.isA (.var "%bt15v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt15v")]) (.var "%bt15v"))), (.seq (.assign "%bt16v" (.ite (.ivar "@x") (.str "...") (.str ".."))) (.ite (.orOp (.isA (.var "%bt16v") "Array") (.isA (.var "%bt16v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt16v")]) (.var "%bt16v"))), (.seq (.assign "%bt18v" (.ite (.andOp (.isA (.ivar "@b") "NilClass") (.notOp (.isA (.ivar "@a") "NilClass"))) (.str "") (.seq (.assign "%bt17v" (.ivar "@b")) (.ite (.orOp (.isA (.var "%bt17v") "Array") (.isA (.var "%bt17v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt17v")]) (.ite (.isA (.var "%bt17v") "Enumerator") (.send (.send .nil "%conv" [(.str "%inspect"), (.arr [(.var "%bt17v")])]) "[]" [(.range (.int 1) (.int (-2)) false)]) (.send (.var "%bt17v") "inspect" [])))))) (.ite (.orOp (.isA (.var "%bt18v") "Array") (.isA (.var "%bt18v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt18v")]) (.var "%bt18v")))]) "%str_new" [])

/-- `class Range__sr_v` の `def __sr_same?(v)` -/
def Range__sr_v.«__sr_same?» : MethodDef where
  name := "__sr_same?"
  params := ["v"]
  body := (.andOp (.andOp (.andOp (.isA (.var "v") "Range__sr_v") (.opCall .eq (.ivar "@x") (.send (.var "v") "exclude_end?" []))) (.opCall .eq (.ivar "@a") (.send (.var "v") "begin" []))) (.opCall .eq (.ivar "@b") (.send (.var "v") "end" [])))

/-- `class Range__sr_v` の `def <=>(v)` -/
def Range__sr_v.«<=>» : MethodDef where
  name := "<=>"
  params := ["v"]
  body := (.ite (.send .self "__sr_same?" [(.var "v")]) (.int 0) .nil)

/-- `class Range__sr_v` -/
def «Range__sr_v» : ClassDef where
  name := "Range__sr_v"
  members := [.defn Range__sr_v.«initialize», .defn Range__sr_v.«__sr_library», .defn Range__sr_v.«__sr_made», .defn Range__sr_v.«begin», .defn Range__sr_v.«end», .defn Range__sr_v.«exclude_end?», .defn Range__sr_v.«__sr_compare», .defn Range__sr_v.«__sr_less», .defn Range__sr_v.«__sr_strings», .defn Range__sr_v.«__sr_walks?», .defn Range__sr_v.«__sr_check», .defn Range__sr_v.«each», .defn Range__sr_v.«to_a», .defn Range__sr_v.«size», .defn Range__sr_v.«first», .defn Range__sr_v.«__sr_count», .defn Range__sr_v.«last», .defn Range__sr_v.«max», .defn Range__sr_v.«cover?», .defn Range__sr_v.«__sr_inside», .defn Range__sr_v.«__sr_cover_range», .defn Range__sr_v.«__sr_shown», .defn Range__sr_v.«inspect», .defn Range__sr_v.«__sr_same?», .defn Range__sr_v.«<=>»]
  includes := ["Enumerable"]

/-- `def __sr_time?(e)` -/
def «__sr_time?» : MethodDef where
  name := "__sr_time?"
  params := ["e"]
  body := (.opCall .eq (.interp [(.seq (.assign "%bt19v" (.send .nil "%conv" [(.str "%class"), (.var "e")])) (.ite (.orOp (.isA (.var "%bt19v") "Array") (.isA (.var "%bt19v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt19v")]) (.var "%bt19v")))]) (.str "Time"))

/-- `def __sr_range(a, b, x)` -/
def «__sr_range» : MethodDef where
  name := "__sr_range"
  params := ["a", "b", "x"]
  body := (.seq (.assign "m" (.orOp (.isA (.var "a") "Integer") (.isA (.var "a") "Float"))) (.seq (.assign "n" (.orOp (.isA (.var "b") "Integer") (.isA (.var "b") "Float"))) (.seq (.ite (.orOp (.orOp (.andOp (.var "m") (.var "n")) (.andOp (.var "m") (.isA (.var "b") "NilClass"))) (.andOp (.isA (.var "a") "NilClass") (.var "n"))) (.ret (.ite (.var "x") (.range (.var "a") (.var "b") true) (.range (.var "a") (.var "b") false))) .nil) (.send (.new "Range__sr_v" [(.var "a"), (.var "b"), (.var "x")]) "__sr_made" []))))

/-- `def __sr_range_clamp(x, r)` -/
def «__sr_range_clamp» : MethodDef where
  name := "__sr_range_clamp"
  params := ["x", "r"]
  body := (.seq (.ite (.orOp (.orOp (.orOp (.notOp (.isA (.var "r") "Range__sr_v")) (.isA (.var "x") "NilClass")) (.isA (.var "x") "TrueClass")) (.isA (.var "x") "FalseClass")) (.ret (.call "__sr_clamp" [(.var "x"), (.var "r")])) .nil) (.seq (.assign "a" (.send (.var "r") "begin" [])) (.seq (.assign "b" (.send (.var "r") "end" [])) (.seq (.ite (.andOp (.send (.var "r") "exclude_end?" []) (.notOp (.isA (.var "b") "NilClass"))) (.raiseC "ArgumentError" (.str "cannot clamp with an exclusive range")) .nil) (.seq (.ite (.andOp (.andOp (.notOp (.isA (.var "a") "NilClass")) (.notOp (.isA (.var "b") "NilClass"))) (.opCall .gt (.call "__sr_range_clamp_by" [(.var "a"), (.var "b")]) (.int 0))) (.raiseC "ArgumentError" (.str "min argument must be less than or equal to max argument")) .nil) (.seq (.ite (.isA (.var "a") "NilClass") .nil (.seq (.assign "c" (.call "__sr_range_clamp_by" [(.var "x"), (.var "a")])) (.seq (.ite (.opCall .eq (.var "c") (.int 0)) (.ret (.var "x")) .nil) (.ite (.opCall .lt (.var "c") (.int 0)) (.ret (.var "a")) .nil)))) (.ite (.andOp (.notOp (.isA (.var "b") "NilClass")) (.opCall .gt (.call "__sr_range_clamp_by" [(.var "x"), (.var "b")]) (.int 0))) (.var "b") (.var "x"))))))))

/-- `def __sr_range_clamp_by(a, b)` -/
def «__sr_range_clamp_by» : MethodDef where
  name := "__sr_range_clamp_by"
  params := ["a", "b"]
  body := (.seq (.assign "c" (.send (.var "a") "<=>" [(.var "b")])) (.ite (.isA (.var "c") "NilClass") (.send .nil "%oom:clamp of values that cannot be compared" []) (.var "c")))

/-- `def __sr_range_text(v)` -/
def «__sr_range_text» : MethodDef where
  name := "__sr_range_text"
  params := ["v"]
  body := (.ite (.isA (.var "v") "Range__sr_v") (.send (.var "v") "__sr_shown" []) (.var "v"))

/-- `class Version` の `def initialize(number)` -/
def Version.«initialize» : MethodDef where
  name := "initialize"
  params := ["number"]
  body := (.ivarSet "@number" (.var "number"))

/-- `class Version` の `def <=>(other)` -/
def Version.«<=>» : MethodDef where
  name := "<=>"
  params := ["other"]
  body := (.send (.send .self "number" []) "<=>" [(.send (.var "other") "number" [])])

/-- `class Version` の `def succ()` -/
def Version.«succ» : MethodDef where
  name := "succ"
  params := []
  body := (.new "Version" [(.opCall .add (.send .self "number" []) (.int 1))])

/-- `class Version` の `def inspect()` -/
def Version.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send (.interp [(.str "v"), (.seq (.assign "%bt20v" (.call "__sr_range_text" [(.send .self "number" [])])) (.ite (.orOp (.isA (.var "%bt20v") "Array") (.isA (.var "%bt20v") "Hash")) (.send .nil "%conv" [(.str "%inspect"), (.var "%bt20v")]) (.var "%bt20v")))]) "%str_new" [])

/-- `class Version` -/
def «Version» : ClassDef where
  name := "Version"
  members := [.reader "number", .defn Version.«initialize», .defn Version.«<=>», .defn Version.«succ», .defn Version.«inspect»]
  includes := ["Comparable"]

/-- `def supported?(version, low, high)` -/
def «supported?» : MethodDef where
  name := "supported?"
  params := ["version", "low", "high"]
  body := (.send (.call "__sr_range" [(.var "low"), (.var "high"), (.bool false)]) "cover?" [(.var "version")])

/-- `tests/programs/version_range.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__sr_clamp»,
  .defn «__sr_clamp_text»,
  .defn «__sr_clamp_in»,
  .classDef «Enumerator__sr_1»,
  .classDef «Range__sr_v»,
  .defn «__sr_time?»,
  .defn «__sr_range»,
  .defn «__sr_range_clamp»,
  .defn «__sr_range_clamp_by»,
  .defn «__sr_range_text»,
  .classDef «Version»,
  .defn «supported?»,
  .expr (.assign "low" (.new "Version" [(.int 2)])),
  .expr (.assign "high" (.new "Version" [(.int 5)])),
  .expr (.pOut [(.call "supported?" [(.new "Version" [(.int 3)]), (.var "low"), (.var "high")]), (.call "supported?" [(.var "high"), (.var "low"), (.var "high")]), (.call "supported?" [(.new "Version" [(.int 6)]), (.var "low"), (.var "high")])]),
  .expr (.pOut [(.send (.call "__sr_range" [(.var "low"), (.var "high"), (.bool false)]) "to_a" []), (.seq (.assign "%bp21r" (.call "__sr_range" [(.var "low"), (.var "high"), (.bool true)])) (.seq (.assign "%bp21k" (.sym "number")) (.ite (.notOp (.isA (.var "%bp21k") "Proc")) (.ite (.andOp (.isA (.var "%bp21k") "Symbol") (.andOp (.isA (.var "%bp21r") "Enumerable") (.notOp (.orOp (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp21r") "Array") (.isA (.var "%bp21r") "Range")) (.isA (.var "%bp21r") "Integer")) (.isA (.var "%bp21r") "String")) (.isA (.var "%bp21r") "Hash")) (.isA (.var "%bp21r") "Enumerator"))))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0", "__bp_x", "__bp_y"] (.ite (.binop .eq (.var "%bp21k") (.sym "number")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send (.var "__bp_x") "number" [])) (.ite (.binop .eq (.var "%bp21k") (.sym "new")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send .nil "%conv" [(.str "%class_new"), (.var "__bp_x")])) (.ite (.binop .eq (.var "%bp21k") (.sym "each")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send (.var "__bp_x") "each" [])) (.send (.var "%bp21x0") "__send__" [(.sym "public_send"), (.var "%bp21k")]))))) (.ite (.andOp (.isA (.var "%bp21k") "Symbol") (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp21r") "Array") (.isA (.var "%bp21r") "Range")) (.isA (.var "%bp21r") "Integer")) (.isA (.var "%bp21r") "String")) (.isA (.var "%bp21r") "Hash"))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0", "__bp_x", "__bp_y"] (.ite (.binop .eq (.var "%bp21k") (.sym "number")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send (.var "__bp_x") "number" [])) (.ite (.binop .eq (.var "%bp21k") (.sym "new")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send .nil "%conv" [(.str "%class_new"), (.var "__bp_x")])) (.ite (.binop .eq (.var "%bp21k") (.sym "each")) (.seq (.assign "__bp_x" (.var "%bp21x0")) (.send (.var "__bp_x") "each" [])) (.send (.var "%bp21x0") "__send__" [(.sym "public_send"), (.var "%bp21k")]))))) (.ite (.andOp (.isA (.var "%bp21k") "Hash") (.orOp (.orOp (.orOp (.isA (.var "%bp21r") "Array") (.isA (.var "%bp21r") "Range")) (.isA (.var "%bp21r") "Integer")) (.isA (.var "%bp21r") "String"))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0", "__bp_x", "__bp_y"] (.send (.var "%bp21k") "[]" [(.var "%bp21x0")])) (.ite (.andOp (.isA (.var "%bp21k") "NilClass") (.orOp (.orOp (.orOp (.orOp (.isA (.var "%bp21r") "Array") (.isA (.var "%bp21r") "Range")) (.isA (.var "%bp21r") "Integer")) (.isA (.var "%bp21r") "String")) (.isA (.var "%bp21r") "Hash"))) (.send (.var "%bp21r") "map" []) (.sendProc (.var "%bp21r") "map" [] (.var "%bp21k")))))) (.ite (.orOp (.orOp (.orOp (.isA (.var "%bp21r") "Array") (.isA (.var "%bp21r") "Range")) (.isA (.var "%bp21r") "Integer")) (.isA (.var "%bp21r") "String")) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0"] (.send (.var "%bp21k") "call" [(.var "%bp21x0")])) (.ite (.isA (.var "%bp21r") "Hash") (.ite (.andOp (.send (.var "%bp21k") "lambda?" []) (.binop .eq (.send (.var "%bp21k") "arity" []) (.int 2))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0", "%bp21x1"] ["%bp21x0", "%bp21x1"] (.send (.var "%bp21k") "call" [(.var "%bp21x0"), (.var "%bp21x1")])) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0"] (.send (.var "%bp21k") "call" [(.var "%bp21x0")]))) (.ite (.orOp (.isA (.var "%bp21r") "Enumerator") (.isA (.var "%bp21r") "Enumerable")) (.ite (.andOp (.notOp (.send (.var "%bp21k") "lambda?" [])) (.binop .eq (.send (.var "%bp21k") "arity" []) (.int 2))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0", "%bp21x1"] ["%bp21x0", "%bp21x1"] (.send (.var "%bp21k") "call" [(.var "%bp21x0"), (.var "%bp21x1")])) (.ite (.andOp (.notOp (.send (.var "%bp21k") "lambda?" [])) (.orOp (.binop .eq (.send (.var "%bp21k") "arity" []) (.int 1)) (.binop .eq (.send (.var "%bp21k") "arity" []) (.int 0)))) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0"] (.send (.var "%bp21k") "call" [(.var "%bp21x0")])) (.ite (.notOp (.isA (.var "%bp21r") "Enumerator")) (.sendBlock (.var "%bp21r") "map" [] ["%bp21x0"] ["%bp21x0"] (.send (.var "%bp21k") "call" [(.var "%bp21x0")])) (.sendProc (.var "%bp21r") "map" [] (.var "%bp21k"))))) (.sendProc (.var "%bp21r") "map" [] (.var "%bp21k"))))))))]),
  .expr (.pOut [(.call "__sr_range" [(.var "low"), .nil, (.bool false)]), (.send (.call "__sr_range" [(.var "low"), (.var "high"), (.bool false)]) "max" []), (.call "__sr_range_clamp" [(.new "Version" [(.int 9)]), (.call "__sr_range" [(.var "low"), (.var "high"), (.bool false)])])]),
  .expr (.assign "label" (.send (.str "a") "%str_new" [])),
  .expr (.send (.var "label") "<<" [(.str "x")]),
  .expr (.pOut [(.send (.call "__sr_range" [(.var "label"), (.send .nil "%conv" [(.str "%str_lit"), (.str "bb")]), (.bool false)]) "first" [(.int 3)])]),
  .expr (.pOut [(.send (.call "__sr_range" [(.sym "low"), (.sym "new"), (.bool false)]) "cover?" [(.sym "mid")]), (.send (.call "__sr_range" [(.sym "low"), (.sym "new"), (.bool false)]) "cover?" [(.sym "old")])])]

end SpinelSem.FromRuby.VersionRange

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.VersionRange.Code

open SpinelSem

/-- `def __sr_clamp(x, a, b = :__sr_none)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`, `b`）。 -/
def «__sr_clamp» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .eq (← symLit "__sr_none") (← var "b")).truthy then (do
      returnM (← call "__sr_clamp_in" [← var "x", ← var "a"])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do isAM "String" (← var "x")) (do orM (do isAM "NilClass" (← var "a")) (do isAM "String" (← var "a")))) (do orM (do isAM "NilClass" (← var "b")) (do isAM "String" (← var "b")))).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← var "x") "clamp" [← var "a", ← var "b"])
    )
  call "__sr_clamp_text" [← var "x", ← var "a", ← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clamp_eq» (call : Callee) : denote call VersionRange.«__sr_clamp».body = «__sr_clamp» call := by
  simp only [VersionRange.«__sr_clamp», «__sr_clamp», denote_unfold] <;> rfl

/-- `def __sr_clamp_text(x, a, b)` を翻訳した Lean のコード（引数はローカル変数 `x`, `a`, `b`）。 -/
def «__sr_clamp_text» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "a"))) (do notM (← isAM "NilClass" (← var "b")))) (do binopM call .gt (← var "a") (← var "b"))).truthy then (do
      raiseCM "ArgumentError" (← strLit "min argument must be less than or equal to max argument")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "a"))) (do binopM call .lt (← var "x") (← var "a"))).truthy then (do
      returnM (← var "a")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "b"))) (do binopM call .gt (← var "x") (← var "b"))).truthy then (do
      returnM (← var "b")
    ) else (do
      pure .nil
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clamp_text_eq» (call : Callee) : denote call VersionRange.«__sr_clamp_text».body = «__sr_clamp_text» call := by
  simp only [VersionRange.«__sr_clamp_text», «__sr_clamp_text», denote_unfold] <;> rfl

/-- `def __sr_clamp_in(x, r)` を翻訳した Lean のコード（引数はローカル変数 `x`, `r`）。 -/
def «__sr_clamp_in» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do andM (do isAM "String" (← var "x")) (do isAM "Range" (← var "r"))) (do orM (do isAM "NilClass" (← dispatch call (← var "r") "begin" [])) (do isAM "String" (← dispatch call (← var "r") "begin" [])))) (do orM (do isAM "NilClass" (← dispatch call (← var "r") "end" [])) (do isAM "String" (← dispatch call (← var "r") "end" [])))).truthy then (do
      pure .nil
    ) else (do
      returnM (← dispatch call (← var "x") "clamp" [← var "r"])
    )
  let _ ← if (← andM (do dispatch call (← var "r") "exclude_end?" []) (do notM (← isAM "NilClass" (← dispatch call (← var "r") "end" [])))).truthy then (do
      raiseCM "ArgumentError" (← strLit "cannot clamp with an exclusive range")
    ) else (do
      pure .nil
    )
  call "__sr_clamp_text" [← var "x", ← dispatch call (← var "r") "begin" [], ← dispatch call (← var "r") "end" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_clamp_in_eq» (call : Callee) : denote call VersionRange.«__sr_clamp_in».body = «__sr_clamp_in» call := by
  simp only [VersionRange.«__sr_clamp_in», «__sr_clamp_in», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Enumerator__sr_1` の `def initialize(__sr_r)` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@__sr_r" (← var "__sr_r")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«initialize_eq» (call : Callee) : denote call VersionRange.Enumerator__sr_1.«initialize».body = Enumerator__sr_1.«initialize» call := by
  simp only [VersionRange.Enumerator__sr_1.«initialize», Enumerator__sr_1.«initialize», denote_unfold] <;> rfl

/-- `class Enumerator__sr_1` の `def each()` を翻訳した Lean のコード。 -/
def Enumerator__sr_1.«each» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@__sr_r") "each" [] (blockM ["a"] ["a"] (do
    yieldM [← var "a"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Enumerator__sr_1.«each_eq» (call : Callee) : denote call VersionRange.Enumerator__sr_1.«each».body = Enumerator__sr_1.«each» call := by
  simp only [VersionRange.Enumerator__sr_1.«each», Enumerator__sr_1.«each», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_v` の `def initialize(a, b, x)` を翻訳した Lean のコード。 -/
def Range__sr_v.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@a" (← var "a")
  let _ ← ivarSet "@b" (← var "b")
  ivarSet "@x" (← var "x")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«initialize_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«initialize».body = Range__sr_v.«initialize» call := by
  simp only [VersionRange.Range__sr_v.«initialize», Range__sr_v.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_v` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_library_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_library».body = Range__sr_v.«__sr_library» call := by
  simp only [VersionRange.Range__sr_v.«__sr_library», Range__sr_v.«__sr_library», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_made()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_made» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← ivar "@a"))) (do notM (← isAM "NilClass" (← ivar "@b")))) (do isAM "NilClass" (← dispatch call (← selfVal) "__sr_compare" [← ivar "@a", ← ivar "@b"]))).truthy then (do
      raiseCM "ArgumentError" (← strLit "bad value for range")
    ) else (do
      pure .nil
    )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_made_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_made».body = Range__sr_v.«__sr_made» call := by
  simp only [VersionRange.Range__sr_v.«__sr_made», Range__sr_v.«__sr_made», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_v` の `def begin()` を翻訳した Lean のコード。 -/
def Range__sr_v.«begin» (call : Callee) : RubyM Value := do
  ivar "@a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«begin_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«begin».body = Range__sr_v.«begin» call := by
  simp only [VersionRange.Range__sr_v.«begin», Range__sr_v.«begin», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_v` の `def end()` を翻訳した Lean のコード。 -/
def Range__sr_v.«end» (call : Callee) : RubyM Value := do
  ivar "@b"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«end_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«end».body = Range__sr_v.«end» call := by
  simp only [VersionRange.Range__sr_v.«end», Range__sr_v.«end», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Range__sr_v` の `def exclude_end?()` を翻訳した Lean のコード。 -/
def Range__sr_v.«exclude_end?» (call : Callee) : RubyM Value := do
  ivar "@x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«exclude_end?_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«exclude_end?».body = Range__sr_v.«exclude_end?» call := by
  simp only [VersionRange.Range__sr_v.«exclude_end?», Range__sr_v.«exclude_end?», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_compare(a, b)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_compare» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do isAM "String" (← var "a")) (do notM (← isAM "String" (← var "b")))).truthy then (do
      let _ ← if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "b")) (do isAM "Numeric" (← var "b"))) (do isAM "Symbol" (← var "b"))) (do isAM "Array" (← var "b"))) (do isAM "Hash" (← var "b"))).truthy then (do
          returnM .nil
        ) else (do
          pure .nil
        )
      let _ ← assign "c" (← dispatch call (← var "b") "<=>" [← var "a"])
      returnM (← (if (← isAM "NilClass" (← var "c")).truthy then (do pure .nil) else (do neg (← var "c"))))
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Numeric" (← var "a")) (do orM (do orM (do orM (do orM (do isAM "NilClass" (← var "b")) (do isAM "String" (← var "b"))) (do isAM "Symbol" (← var "b"))) (do isAM "Array" (← var "b"))) (do isAM "Hash" (← var "b")))).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  dispatch call (← var "a") "<=>" [← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_compare_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_compare».body = Range__sr_v.«__sr_compare» call := by
  simp only [VersionRange.Range__sr_v.«__sr_compare», Range__sr_v.«__sr_compare», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_less(a, b)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_less» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← dispatch call (← selfVal) "__sr_compare" [← var "a", ← var "b"])
  if (← isAM "NilClass" (← var "c")).truthy then
    lit 9
  else
    var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_less_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_less».body = Range__sr_v.«__sr_less» call := by
  simp only [VersionRange.Range__sr_v.«__sr_less», Range__sr_v.«__sr_less», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_strings()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_strings» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
      let _ ← assign "s" (← dispatch call (← interp [← (do let _ ← assign "%bt1v" (← ivar "@a"); (if (← orM (do isAM "Array" (← var "%bt1v")) (do isAM "Hash" (← var "%bt1v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt1v"]) else (do var "%bt1v")))]) "%str_new" [])
      whileM (do pure (.bool true)) (do
        let _ ← assign "t" (← dispatch call (← var "s") "succ" [])
        let _ ← yieldM [← var "s"]
        assign "s" (← var "t")
      )
    ) else (do
      pure .nil
    )
  sendBlock call (← ivar "@a") "upto" [← ivar "@b", ← ivar "@x"] (blockM ["s"] ["s"] (do
    yieldM [← var "s"]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_strings_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_strings».body = Range__sr_v.«__sr_strings» call := by
  simp only [VersionRange.Range__sr_v.«__sr_strings», Range__sr_v.«__sr_strings», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_walks?()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_walks?» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do isAM "String" (← ivar "@a")) (do isAM "Symbol" (← ivar "@a"))) (do isAM "Integer" (← ivar "@a"))).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do orM (do orM (do orM (do orM (do isAM "NilClass" (← ivar "@a")) (do isAM "Numeric" (← ivar "@a"))) (do isAM "Array" (← ivar "@a"))) (do isAM "Hash" (← ivar "@a"))) (do isAM "TrueClass" (← ivar "@a"))) (do isAM "FalseClass" (← ivar "@a"))) (do call "__sr_time?" [← ivar "@a"])).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  isAM "Version" (← ivar "@a")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_walks?_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_walks?».body = Range__sr_v.«__sr_walks?» call := by
  simp only [VersionRange.Range__sr_v.«__sr_walks?», Range__sr_v.«__sr_walks?», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_check()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_check» (call : Callee) : RubyM Value := do
  let _ ← if (← notM (← dispatch call (← selfVal) "__sr_walks?" [])).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't iterate from ", ← (do let _ ← assign "%bt2v" (← dispatch call .nil "%conv" [← strLit "%class", ← ivar "@a"]); (if (← orM (do isAM "Array" (← var "%bt2v")) (do isAM "Hash" (← var "%bt2v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt2v"]) else (do var "%bt2v")))])
    ) else (do
      pure .nil
    )
  if (← orM (do andM (do andM (do isAM "Symbol" (← ivar "@a")) (do notM (← isAM "NilClass" (← ivar "@b")))) (do notM (← isAM "Symbol" (← ivar "@b")))) (do andM (do andM (do isAM "String" (← ivar "@a")) (do notM (← isAM "NilClass" (← ivar "@b")))) (do notM (← isAM "String" (← ivar "@b"))))).truthy then
    dispatch call .nil "%oom:each of a Range from a Symbol to a value of another class" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_check_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_check».body = Range__sr_v.«__sr_check» call := by
  simp only [VersionRange.Range__sr_v.«__sr_check», Range__sr_v.«__sr_check», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def each()` を翻訳した Lean のコード。 -/
def Range__sr_v.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do notM (← blockGivenM)) (do orM (do isAM "Integer" (← ivar "@a")) (do notM (← dispatch call (← selfVal) "__sr_walks?" [])))).truthy then (do
      returnM (← dispatch call .nil "%conv" [← strLit "%shown", ← newObj call "Enumerator" [← newObj call "Enumerator__sr_1" [← selfVal], ← symLit "each", .nil], ← arrLit [← selfVal, ← symLit "each"]])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do andM (do notM (← blockGivenM)) (do notM (← isAM "NilClass" (← ivar "@b")))) (do orM (do isAM "String" (← ivar "@a")) (do isAM "Symbol" (← ivar "@a")))) (do orM (do isAM "String" (← ivar "@b")) (do isAM "Symbol" (← ivar "@b")))).truthy then (do
      returnM (← dispatch call (← dispatch call (← selfVal) "to_a" []) "each" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a Range method without a block" []
    )
  let _ ← dispatch call (← selfVal) "__sr_check" []
  let _ ← if (← isAM "String" (← ivar "@a")).truthy then (do
      sendBlock call (← selfVal) "__sr_strings" [] (blockM ["s"] ["s"] (do
        yieldM [← var "s"]
      ))
    ) else (do
      if (← isAM "Symbol" (← ivar "@a")).truthy then
        let _ ← assign "s" (← dispatch call (← interp [← (do let _ ← assign "%bt4v" (← ivar "@a"); (if (← orM (do isAM "Array" (← var "%bt4v")) (do isAM "Hash" (← var "%bt4v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt4v"]) else (do var "%bt4v")))]) "%str_new" [])
        let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
            whileM (do pure (.bool true)) (do
              let _ ← yieldM [← dispatch call (← var "s") "to_sym" []]
              assign "s" (← dispatch call (← var "s") "succ" [])
            )
          ) else (do
            pure .nil
          )
        sendBlock call (← var "s") "upto" [← interp [← (do let _ ← assign "%bt3v" (← ivar "@b"); (if (← orM (do isAM "Array" (← var "%bt3v")) (do isAM "Hash" (← var "%bt3v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt3v"]) else (do var "%bt3v")))], ← ivar "@x"] (blockM ["t"] ["t"] (do
          yieldM [← dispatch call (← var "t") "to_sym" []]
        ))
      else
        if (← isAM "NilClass" (← ivar "@b")).truthy then
          let _ ← assign "v" (← ivar "@a")
          whileM (do pure (.bool true)) (do
            let _ ← yieldM [← var "v"]
            assign "v" (← dispatch call (← var "v") "succ" [])
          )
        else
          let _ ← assign "v" (← ivar "@a")
          let _ ← assign "c" (← dispatch call (← selfVal) "__sr_less" [← var "v", ← ivar "@b"])
          whileM (do (if (← ivar "@x").truthy then (do binopM call .lt (← var "c") (← lit 0)) else (do binopM call .le (← var "c") (← lit 0)))) (do
            let _ ← yieldM [← var "v"]
            let _ ← if (← binopM call .eq (← var "c") (← lit 0)).truthy then (do
                breakM .nil
              ) else (do
                pure .nil
              )
            let _ ← assign "v" (← dispatch call (← var "v") "succ" [])
            assign "c" (← dispatch call (← selfVal) "__sr_less" [← var "v", ← ivar "@b"])
          )
    )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«each_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«each».body = Range__sr_v.«each» call := by
  simp only [VersionRange.Range__sr_v.«each», Range__sr_v.«each», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def to_a()` を翻訳した Lean のコード。 -/
def Range__sr_v.«to_a» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
      raiseCM "RangeError" (← strLit "cannot convert endless range to an array")
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← arrLit [])
  let _ ← sendBlock call (← selfVal) "each" [] (blockM ["v"] ["v"] (do
    dispatch call (← var "a") "<<" [← var "v"]
  ))
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«to_a_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«to_a».body = Range__sr_v.«to_a» call := by
  simp only [VersionRange.Range__sr_v.«to_a», Range__sr_v.«to_a», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def size()` を翻訳した Lean のコード。 -/
def Range__sr_v.«size» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← ivar "@a")).truthy then (do
      dispatch call .nil "%oom:size of a Range from an Integer to a Rational" []
    ) else (do
      pure .nil
    )
  let _ ← if (← notM (← dispatch call (← selfVal) "__sr_walks?" [])).truthy then (do
      raiseCM "TypeError" (← interp [← strLit "can't iterate from ", ← (do let _ ← assign "%bt5v" (← dispatch call .nil "%conv" [← strLit "%class", ← ivar "@a"]); (if (← orM (do isAM "Array" (← var "%bt5v")) (do isAM "Hash" (← var "%bt5v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt5v"]) else (do var "%bt5v")))])
    ) else (do
      pure .nil
    )
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«size_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«size».body = Range__sr_v.«size» call := by
  simp only [VersionRange.Range__sr_v.«size», Range__sr_v.«size», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def first(*n)` を翻訳した Lean のコード。 -/
def Range__sr_v.«first» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binopM call .gt (← dispatch call (← var "n") "size" []) (← lit 1)) (do notM (← isAM "NilClass" (← ivar "@a")))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← (do let _ ← assign "%bt6v" (← dispatch call (← var "n") "size" []); (if (← orM (do isAM "Array" (← var "%bt6v")) (do isAM "Hash" (← var "%bt6v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt6v"]) else (do var "%bt6v"))), ← strLit ", expected 1)"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← ivar "@a")).truthy then (do
      raiseCM "RangeError" (← strLit "cannot get the first element of beginless range")
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "n") "empty?" []).truthy then (do
      returnM (← ivar "@a")
    ) else (do
      pure .nil
    )
  let _ ← assign "m" (← dispatch call (← selfVal) "__sr_count" [← dispatch call (← var "n") "[]" [← lit 0], ← strLit "negative array size (or size too big)"])
  let _ ← assign "a" (← arrLit [])
  let _ ← sendBlock call (← selfVal) "each" [] (blockM ["v"] ["v"] (do
    let _ ← if (← binopM call .eq (← dispatch call (← var "a") "size" []) (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    dispatch call (← var "a") "<<" [← var "v"]
  ))
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«first_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«first».body = Range__sr_v.«first» call := by
  simp only [VersionRange.Range__sr_v.«first», Range__sr_v.«first», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_count(n, m)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_count» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "n")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "n")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:first(n) of a Range with a value other than an Integer" []
    )
  let _ ← if (← binopM call .lt (← var "n") (← lit 0)).truthy then (do
      raiseCM "ArgumentError" (← dispatch call .nil "%conv" [← strLit "%msg", ← var "m"])
    ) else (do
      pure .nil
    )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_count_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_count».body = Range__sr_v.«__sr_count» call := by
  simp only [VersionRange.Range__sr_v.«__sr_count», Range__sr_v.«__sr_count», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def last(*n)` を翻訳した Lean のコード。 -/
def Range__sr_v.«last» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binopM call .gt (← dispatch call (← var "n") "size" []) (← lit 1)) (do notM (← isAM "NilClass" (← ivar "@b")))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← (do let _ ← assign "%bt7v" (← dispatch call (← var "n") "size" []); (if (← orM (do isAM "Array" (← var "%bt7v")) (do isAM "Hash" (← var "%bt7v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt7v"]) else (do var "%bt7v"))), ← strLit ", expected 0..1)"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
      raiseCM "RangeError" (← strLit "cannot get the last element of endless range")
    ) else (do
      pure .nil
    )
  if (← dispatch call (← var "n") "empty?" []).truthy then
    ivar "@b"
  else
    dispatch call (← dispatch call (← selfVal) "to_a" []) "last" [← dispatch call (← var "n") "[]" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«last_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«last».body = Range__sr_v.«last» call := by
  simp only [VersionRange.Range__sr_v.«last», Range__sr_v.«last», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def max(*n, &f)` を翻訳した Lean のコード。 -/
def Range__sr_v.«max» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do binopM call .gt (← dispatch call (← var "n") "size" []) (← lit 1)) (do notM (← isAM "NilClass" (← ivar "@b")))).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "wrong number of arguments (given ", ← (do let _ ← assign "%bt10v" (← dispatch call (← var "n") "size" []); (if (← orM (do isAM "Array" (← var "%bt10v")) (do isAM "Hash" (← var "%bt10v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt10v"]) else (do var "%bt10v"))), ← strLit ", expected 0..1)"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
      raiseCM "RangeError" (← strLit "cannot get the maximum of endless range")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do notM (← isAM "NilClass" (← cvar "f"))) (do notM (← dispatch call (← var "n") "empty?" []))) (do andM (do ivar "@x") (do notM (← isAM "Numeric" (← ivar "@b"))))).truthy then (do
      let _ ← if (← isAM "NilClass" (← ivar "@a")).truthy then (do
          raiseCM "RangeError" (← strLit "cannot get the maximum of beginless range with custom comparison method")
        ) else (do
          pure .nil
        )
      let _ ← if (← isAM "NilClass" (← cvar "f")).truthy then (do
          returnM (← (if (← dispatch call (← var "n") "empty?" []).truthy then (do dispatch call (← dispatch call (← selfVal) "to_a" []) "max" []) else (do (if (← ivar "@x").truthy then (do dispatch call (← dispatch call (← selfVal) "to_a" []) "max" [← dispatch call (← var "n") "[]" [← lit 0]]) else (do dispatch call (← dispatch call (← dispatch call (← selfVal) "to_a" []) "last" [← dispatch call (← var "n") "[]" [← lit 0]]) "reverse" [])))))
        ) else (do
          pure .nil
        )
      returnM (← (if (← dispatch call (← var "n") "empty?" []).truthy then (do (do
        let _ ← assign "%bp8r" (← dispatch call (← selfVal) "to_a" [])
        (if (← (if (← isAM "Range__sr_v" (← var "%bp8r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp8r")) (do isAM "Hash" (← var "%bp8r"))) (do isAM "Range" (← var "%bp8r"))) (do isAM "Integer" (← var "%bp8r"))) (do isAM "String" (← var "%bp8r"))) (do isAM "Enumerator" (← var "%bp8r"))))).truthy then (do sendBlock call (← var "%bp8r") "max" [] (blockM ["a", "b"] ["a", "b"] (do
          dispatch call (← cvar "f") "call" [← var "a", ← var "b"]
        ))) else (do sendProcM call (← var "%bp8r") "max" [] (← procM false ["a", "b"] ["f"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")])) true))
      )) else (do (do
        let _ ← assign "%bp9r" (← dispatch call (← selfVal) "to_a" [])
        let _ ← assign "%bp9a0" (← dispatch call (← var "n") "[]" [← lit 0])
        (if (← (if (← isAM "Range__sr_v" (← var "%bp9r")).truthy then (do pure (.bool false)) else (do orM (do orM (do orM (do orM (do orM (do isAM "Array" (← var "%bp9r")) (do isAM "Hash" (← var "%bp9r"))) (do isAM "Range" (← var "%bp9r"))) (do isAM "Integer" (← var "%bp9r"))) (do isAM "String" (← var "%bp9r"))) (do isAM "Enumerator" (← var "%bp9r"))))).truthy then (do sendBlock call (← var "%bp9r") "max" [← var "%bp9a0"] (blockM ["a", "b"] ["a", "b"] (do
          dispatch call (← cvar "f") "call" [← var "a", ← var "b"]
        ))) else (do sendProcM call (← var "%bp9r") "max" [← var "%bp9a0"] (← procM false ["a", "b"] ["f"] (.send (.cvar "f") "call" [(.var "a"), (.var "b")])) true))
      ))))
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@x").truthy then (do
      dispatch call .nil "%oom:max of a Range that excludes a number" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← ivar "@a")).truthy then (do
      returnM (← ivar "@b")
    ) else (do
      pure .nil
    )
  if (← binopM call .gt (← dispatch call (← selfVal) "__sr_less" [← ivar "@a", ← ivar "@b"]) (← lit 0)).truthy then
    pure .nil
  else
    ivar "@b"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«max_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«max».body = Range__sr_v.«max» call := by
  simp only [VersionRange.Range__sr_v.«max», Range__sr_v.«max», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def cover?(v)` を翻訳した Lean のコード。 -/
def Range__sr_v.«cover?» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "Range" (← var "v")) (do isAM "Range__sr_v" (← var "v"))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_cover_range" [← var "v"])
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_inside" [← var "v"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«cover?_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«cover?».body = Range__sr_v.«cover?» call := by
  simp only [VersionRange.Range__sr_v.«cover?», Range__sr_v.«cover?», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_inside(v)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_inside» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "NilClass" (← ivar "@a")) (do binopM call .le (← dispatch call (← selfVal) "__sr_less" [← ivar "@a", ← var "v"]) (← lit 0))).truthy then (do
      pure .nil
    ) else (do
      returnM (.bool false)
    )
  orM (do isAM "NilClass" (← ivar "@b")) (do (if (← ivar "@x").truthy then (do binopM call .lt (← dispatch call (← selfVal) "__sr_less" [← var "v", ← ivar "@b"]) (← lit 0)) else (do binopM call .le (← dispatch call (← selfVal) "__sr_less" [← var "v", ← ivar "@b"]) (← lit 0))))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_inside_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_inside».body = Range__sr_v.«__sr_inside» call := by
  simp only [VersionRange.Range__sr_v.«__sr_inside», Range__sr_v.«__sr_inside», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_cover_range(r)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_cover_range» (call : Callee) : RubyM Value := do
  let _ ← assign "a" (← dispatch call (← var "r") "begin" [])
  let _ ← assign "b" (← dispatch call (← var "r") "end" [])
  let _ ← if (← andM (do notM (← isAM "NilClass" (← ivar "@b"))) (do isAM "NilClass" (← var "b"))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← ivar "@a"))) (do isAM "NilClass" (← var "a"))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "a"))) (do notM (← isAM "NilClass" (← var "b")))) (do (if (← dispatch call (← var "r") "exclude_end?" []).truthy then (do binopM call .ge (← dispatch call (← selfVal) "__sr_less" [← var "a", ← var "b"]) (← lit 0)) else (do binopM call .gt (← dispatch call (← selfVal) "__sr_less" [← var "a", ← var "b"]) (← lit 0))))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← isAM "NilClass" (← var "a"))) (do notM (← dispatch call (← selfVal) "cover?" [← var "a"]))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← ivar "@b")).truthy then (do
      returnM (← orM (do orM (do notM (← isAM "NilClass" (← var "b"))) (do notM (← ivar "@x"))) (do dispatch call (← var "r") "exclude_end?" []))
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "b")).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  let _ ← assign "c" (← dispatch call (← selfVal) "__sr_compare" [← ivar "@b", ← var "b"])
  let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← ivar "@x") (← dispatch call (← var "r") "exclude_end?" [])).truthy then (do
      returnM (← binopM call .ge (← var "c") (← lit 0))
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@x").truthy then (do
      returnM (← binopM call .gt (← var "c") (← lit 0))
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .ge (← var "c") (← lit 0)).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:cover? of a Range that excludes its end" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_cover_range_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_cover_range».body = Range__sr_v.«__sr_cover_range» call := by
  simp only [VersionRange.Range__sr_v.«__sr_cover_range», Range__sr_v.«__sr_cover_range», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_shown()` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_shown» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← (do let _ ← assign "%bt11v" (← ivar "@a"); (if (← orM (do isAM "Array" (← var "%bt11v")) (do isAM "Hash" (← var "%bt11v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt11v"]) else (do var "%bt11v"))), ← (do let _ ← assign "%bt12v" (← (if (← ivar "@x").truthy then (do strLit "...") else (do strLit ".."))); (if (← orM (do isAM "Array" (← var "%bt12v")) (do isAM "Hash" (← var "%bt12v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt12v"]) else (do var "%bt12v"))), ← (do let _ ← assign "%bt13v" (← ivar "@b"); (if (← orM (do isAM "Array" (← var "%bt13v")) (do isAM "Hash" (← var "%bt13v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt13v"]) else (do var "%bt13v")))]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_shown_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_shown».body = Range__sr_v.«__sr_shown» call := by
  simp only [VersionRange.Range__sr_v.«__sr_shown», Range__sr_v.«__sr_shown», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def inspect()` を翻訳した Lean のコード。 -/
def Range__sr_v.«inspect» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← (do let _ ← assign "%bt15v" (← (if (← andM (do isAM "NilClass" (← ivar "@a")) (do notM (← isAM "NilClass" (← ivar "@b")))).truthy then (do strLit "") else (do (do let _ ← assign "%bt14v" (← ivar "@a"); (if (← orM (do isAM "Array" (← var "%bt14v")) (do isAM "Hash" (← var "%bt14v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt14v"]) else (do (if (← isAM "Enumerator" (← var "%bt14v")).truthy then (do dispatch call (← dispatch call .nil "%conv" [← strLit "%inspect", ← arrLit [← var "%bt14v"]]) "[]" [← rangeM false (← lit 1) (← lit (-2))]) else (do dispatch call (← var "%bt14v") "inspect" [])))))))); (if (← orM (do isAM "Array" (← var "%bt15v")) (do isAM "Hash" (← var "%bt15v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt15v"]) else (do var "%bt15v"))), ← (do let _ ← assign "%bt16v" (← (if (← ivar "@x").truthy then (do strLit "...") else (do strLit ".."))); (if (← orM (do isAM "Array" (← var "%bt16v")) (do isAM "Hash" (← var "%bt16v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt16v"]) else (do var "%bt16v"))), ← (do let _ ← assign "%bt18v" (← (if (← andM (do isAM "NilClass" (← ivar "@b")) (do notM (← isAM "NilClass" (← ivar "@a")))).truthy then (do strLit "") else (do (do let _ ← assign "%bt17v" (← ivar "@b"); (if (← orM (do isAM "Array" (← var "%bt17v")) (do isAM "Hash" (← var "%bt17v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt17v"]) else (do (if (← isAM "Enumerator" (← var "%bt17v")).truthy then (do dispatch call (← dispatch call .nil "%conv" [← strLit "%inspect", ← arrLit [← var "%bt17v"]]) "[]" [← rangeM false (← lit 1) (← lit (-2))]) else (do dispatch call (← var "%bt17v") "inspect" [])))))))); (if (← orM (do isAM "Array" (← var "%bt18v")) (do isAM "Hash" (← var "%bt18v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt18v"]) else (do var "%bt18v")))]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«inspect_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«inspect».body = Range__sr_v.«inspect» call := by
  simp only [VersionRange.Range__sr_v.«inspect», Range__sr_v.«inspect», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def __sr_same?(v)` を翻訳した Lean のコード。 -/
def Range__sr_v.«__sr_same?» (call : Callee) : RubyM Value := do
  andM (do andM (do andM (do isAM "Range__sr_v" (← var "v")) (do binopM call .eq (← ivar "@x") (← dispatch call (← var "v") "exclude_end?" []))) (do binopM call .eq (← ivar "@a") (← dispatch call (← var "v") "begin" []))) (do binopM call .eq (← ivar "@b") (← dispatch call (← var "v") "end" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«__sr_same?_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«__sr_same?».body = Range__sr_v.«__sr_same?» call := by
  simp only [VersionRange.Range__sr_v.«__sr_same?», Range__sr_v.«__sr_same?», denote_unfold] <;> rfl

/-- `class Range__sr_v` の `def <=>(v)` を翻訳した Lean のコード。 -/
def Range__sr_v.«<=>» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "__sr_same?" [← var "v"]).truthy then
    lit 0
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Range__sr_v.«<=>_eq» (call : Callee) : denote call VersionRange.Range__sr_v.«<=>».body = Range__sr_v.«<=>» call := by
  simp only [VersionRange.Range__sr_v.«<=>», Range__sr_v.«<=>», denote_unfold] <;> rfl

/-- `def __sr_time?(e)` を翻訳した Lean のコード（引数はローカル変数 `e`）。 -/
def «__sr_time?» (call : Callee) : RubyM Value := do
  binopM call .eq (← interp [← (do let _ ← assign "%bt19v" (← dispatch call .nil "%conv" [← strLit "%class", ← var "e"]); (if (← orM (do isAM "Array" (← var "%bt19v")) (do isAM "Hash" (← var "%bt19v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt19v"]) else (do var "%bt19v")))]) (← strLit "Time")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_time?_eq» (call : Callee) : denote call VersionRange.«__sr_time?».body = «__sr_time?» call := by
  simp only [VersionRange.«__sr_time?», «__sr_time?», denote_unfold] <;> rfl

/-- `def __sr_range(a, b, x)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`, `x`）。 -/
def «__sr_range» (call : Callee) : RubyM Value := do
  let _ ← assign "m" (← orM (do isAM "Integer" (← var "a")) (do isAM "Float" (← var "a")))
  let _ ← assign "n" (← orM (do isAM "Integer" (← var "b")) (do isAM "Float" (← var "b")))
  let _ ← if (← orM (do orM (do andM (do var "m") (do var "n")) (do andM (do var "m") (do isAM "NilClass" (← var "b")))) (do andM (do isAM "NilClass" (← var "a")) (do var "n"))).truthy then (do
      returnM (← (if (← var "x").truthy then (do rangeM true (← var "a") (← var "b")) else (do rangeM false (← var "a") (← var "b"))))
    ) else (do
      pure .nil
    )
  dispatch call (← newObj call "Range__sr_v" [← var "a", ← var "b", ← var "x"]) "__sr_made" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_range_eq» (call : Callee) : denote call VersionRange.«__sr_range».body = «__sr_range» call := by
  simp only [VersionRange.«__sr_range», «__sr_range», denote_unfold] <;> rfl

/-- `def __sr_range_clamp(x, r)` を翻訳した Lean のコード（引数はローカル変数 `x`, `r`）。 -/
def «__sr_range_clamp» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do orM (do notM (← isAM "Range__sr_v" (← var "r"))) (do isAM "NilClass" (← var "x"))) (do isAM "TrueClass" (← var "x"))) (do isAM "FalseClass" (← var "x"))).truthy then (do
      returnM (← call "__sr_clamp" [← var "x", ← var "r"])
    ) else (do
      pure .nil
    )
  let _ ← assign "a" (← dispatch call (← var "r") "begin" [])
  let _ ← assign "b" (← dispatch call (← var "r") "end" [])
  let _ ← if (← andM (do dispatch call (← var "r") "exclude_end?" []) (do notM (← isAM "NilClass" (← var "b")))).truthy then (do
      raiseCM "ArgumentError" (← strLit "cannot clamp with an exclusive range")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do notM (← isAM "NilClass" (← var "a"))) (do notM (← isAM "NilClass" (← var "b")))) (do binopM call .gt (← call "__sr_range_clamp_by" [← var "a", ← var "b"]) (← lit 0))).truthy then (do
      raiseCM "ArgumentError" (← strLit "min argument must be less than or equal to max argument")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "a")).truthy then (do
      pure .nil
    ) else (do
      let _ ← assign "c" (← call "__sr_range_clamp_by" [← var "x", ← var "a"])
      let _ ← if (← binopM call .eq (← var "c") (← lit 0)).truthy then (do
          returnM (← var "x")
        ) else (do
          pure .nil
        )
      if (← binopM call .lt (← var "c") (← lit 0)).truthy then
        returnM (← var "a")
      else
        pure .nil
    )
  if (← andM (do notM (← isAM "NilClass" (← var "b"))) (do binopM call .gt (← call "__sr_range_clamp_by" [← var "x", ← var "b"]) (← lit 0))).truthy then
    var "b"
  else
    var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_range_clamp_eq» (call : Callee) : denote call VersionRange.«__sr_range_clamp».body = «__sr_range_clamp» call := by
  simp only [VersionRange.«__sr_range_clamp», «__sr_range_clamp», denote_unfold] <;> rfl

/-- `def __sr_range_clamp_by(a, b)` を翻訳した Lean のコード（引数はローカル変数 `a`, `b`）。 -/
def «__sr_range_clamp_by» (call : Callee) : RubyM Value := do
  let _ ← assign "c" (← dispatch call (← var "a") "<=>" [← var "b"])
  if (← isAM "NilClass" (← var "c")).truthy then
    dispatch call .nil "%oom:clamp of values that cannot be compared" []
  else
    var "c"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_range_clamp_by_eq» (call : Callee) : denote call VersionRange.«__sr_range_clamp_by».body = «__sr_range_clamp_by» call := by
  simp only [VersionRange.«__sr_range_clamp_by», «__sr_range_clamp_by», denote_unfold] <;> rfl

/-- `def __sr_range_text(v)` を翻訳した Lean のコード（引数はローカル変数 `v`）。 -/
def «__sr_range_text» (call : Callee) : RubyM Value := do
  if (← isAM "Range__sr_v" (← var "v")).truthy then
    dispatch call (← var "v") "__sr_shown" []
  else
    var "v"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__sr_range_text_eq» (call : Callee) : denote call VersionRange.«__sr_range_text».body = «__sr_range_text» call := by
  simp only [VersionRange.«__sr_range_text», «__sr_range_text», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Version` の `def initialize(number)` を翻訳した Lean のコード。 -/
def Version.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@number" (← var "number")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«initialize_eq» (call : Callee) : denote call VersionRange.Version.«initialize».body = Version.«initialize» call := by
  simp only [VersionRange.Version.«initialize», Version.«initialize», denote_unfold] <;> rfl

/-- `class Version` の `def <=>(other)` を翻訳した Lean のコード。 -/
def Version.«<=>» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "number" []) "<=>" [← dispatch call (← var "other") "number" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«<=>_eq» (call : Callee) : denote call VersionRange.Version.«<=>».body = Version.«<=>» call := by
  simp only [VersionRange.Version.«<=>», Version.«<=>», denote_unfold] <;> rfl

/-- `class Version` の `def succ()` を翻訳した Lean のコード。 -/
def Version.«succ» (call : Callee) : RubyM Value := do
  newObj call "Version" [← binopM call .add (← dispatch call (← selfVal) "number" []) (← lit 1)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«succ_eq» (call : Callee) : denote call VersionRange.Version.«succ».body = Version.«succ» call := by
  simp only [VersionRange.Version.«succ», Version.«succ», denote_unfold] <;> rfl

/-- `class Version` の `def inspect()` を翻訳した Lean のコード。 -/
def Version.«inspect» (call : Callee) : RubyM Value := do
  dispatch call (← interp [← strLit "v", ← (do let _ ← assign "%bt20v" (← call "__sr_range_text" [← dispatch call (← selfVal) "number" []]); (if (← orM (do isAM "Array" (← var "%bt20v")) (do isAM "Hash" (← var "%bt20v"))).truthy then (do dispatch call .nil "%conv" [← strLit "%inspect", ← var "%bt20v"]) else (do var "%bt20v")))]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Version.«inspect_eq» (call : Callee) : denote call VersionRange.Version.«inspect».body = Version.«inspect» call := by
  simp only [VersionRange.Version.«inspect», Version.«inspect», denote_unfold] <;> rfl

/-- `def supported?(version, low, high)` を翻訳した Lean のコード（引数はローカル変数 `version`, `low`, `high`）。 -/
def «supported?» (call : Callee) : RubyM Value := do
  dispatch call (← call "__sr_range" [← var "low", ← var "high", (.bool false)]) "cover?" [← var "version"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «supported?_eq» (call : Callee) : denote call VersionRange.«supported?».body = «supported?» call := by
  simp only [VersionRange.«supported?», «supported?», denote_unfold] <;> rfl

end SpinelSem.FromRuby.VersionRange.Code
