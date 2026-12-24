# Getting started with spinelean's Ruby subset

English | [日本語](spinelean-getting-started.md)

spinelean's Ruby subset is a subset of Ruby that runs on both CRuby and Spinel. For a Ruby file written in this subset, you can prove two kinds of theorems in Lean: a theorem that says "running this file prints this output", and theorems that state a specification for each method.
This document shows how to get ordinary Ruby code to pass as spinelean's Ruby subset. For how to write specification proofs, see [spinelean-spec-guide.en.md](spinelean-spec-guide.en.md). For what is proved and what is trusted, see [trust-boundary.en.md](trust-boundary.en.md).

Note: the messages printed by `bin/spinelean` are in Japanese, so the sample output below is in Japanese.

## 1. Workflow

```sh
cd lean && lake build && cd ..                 # once, at the start
bin/spinelean check my.rb                          # can spinelean read it, and does the semantics define its behavior?
bin/spinelean run   my.rb                          # run on CRuby, Spinel, and the semantics, and compare
bin/spinelean add   my.rb MyProg                   # make it a theorem target and prove the whole-output theorem
bin/spinelean add   my.rb MyProg --by-spec         # for heavy computation: generate only the statement and a template, then write the specification proofs by hand
```

`check` finds **all** the places that fall outside spinelean's Ruby subset. It shows each one with a line number, an explanation, and a suggested rewrite.

```
$ bin/spinelean check tests/spinelean/many_problems.rb
spinelean: tests/spinelean/many_problems.rb は spinelean の Ruby の外です（6 か所）
  4 行目: `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）はまだありません
       4 | LIMIT = File::SEPARATOR
         → トップレベルに `LIMIT = 10` のように代入した定数を使ってください
  ...
  27 行目: ブロックつきの `each_with_object` は spinelean の Ruby にありません
      27 | [1, 2].each_with_object([]) { |x, acc| print x }
         → `each` と外のローカル変数で書けます
```

If one statement has two unreadable places, `check` shows only the first one it finds. Fix it, then run `check` again.

## 2. What you can write (overview)

For the detailed mapping, see docs/coverage/features.md (Japanese) and `docs/decisions/` (Japanese).

- Values: Integer (multiple precision on CRuby; int64 on Spinel. Integer literals outside int64, and `**` and `<<` on two integer literals that Spinel types as Bignum at compile time (such as `2 ** 70`), are Bignums. A computation that overflows int64 at run time raises RangeError, and forms where Spinel might promote the value to a Bignum are out of model), Float, String (UTF-8; broken UTF-8 and ASCII-8BIT byte strings made with `b`, `byteslice`, and similar methods are values too, and `valid_encoding?` tells them apart), Symbol (the `:name` form), `true` / `false` / `nil`, Array, Hash (keys can be Integer, String, Symbol, nil, true, false, Float, and Arrays and Sets of these; Float keys exclude NaN and -0.0), Range (`a..b` and `a...b`)
- Expressions and statements: local variables; top-level constants (assigned once, as in `LIMIT = 10`, and readable from inside methods); multiple assignment (`a, b = b, a + b` and `a, b = xs`; the left side can also be `xs[i]`, `o.x`, `(a, b)`, or `*r`); compound assignment (`+=` and others, `||=`); `if` / `unless` / `elsif` / the ternary operator / trailing `if` and `unless`; `case/when` (values, ranges, classes, regular expressions, and variables); pattern matching with `case/in`, `expr in pat`, and `expr => pat` (value, array, Hash, and find patterns, binding with `=> x`, guards, `^x`, `deconstruct`, and `deconstruct_keys`); `while` / `until` / `begin ... end while`; `for x in c` (and `for a, b in c`); `&&` / `||` / `!`; unary `-x` and `+x` (Integer, Float, String; `s = +""` also works) and `~n` (Integer); safe navigation `x&.m(...)`; string interpolation `"#{x}"`; global variables such as `$count` (nil before assignment; of the variables that Ruby predefines, only some can be used, such as `$stdout` and `$stderr`, also when reassigned, `$~`, `$1`, `$!`, and `$/`)
- Methods: top-level `def` (required parameters, optional parameters with defaults placed after them as in `def f(a, b = a + 1)`, a rest parameter `*r`, and `&blk`), assignment methods `def x=(v)` and `def self.x=(v)`, required parameters after `*r` (`def f(*r, last)`), splat in calls (`f(a, *xs)`, also for built-in methods, `yield`, `super`, and `return`), recursion, `return`, `yield` / `block_given?`, `alias g f` and `alias_method :g, :f` (these copy a method defined earlier with `def f`, or an inherited method), `def` and `class` inside conditionals, loops, expressions, and other methods (the definition that ran last wins), `method(:f)` and `call`, and `catch` / `throw`
  - A top-level `def` becomes a method of Object. It can therefore use the name of a built-in method (such as `puts`, `format`, `size`, or `call`) only when the file shows that no built-in behavior changes. It cannot use a name that every object has (such as `to_s` and `class`), or a name that Ruby calls implicitly on values (such as `to_ary` and `to_str`). If you hit this, `check` suggests another name (such as `my_to_ary`).
  - Inside a class, module, or Struct body, you cannot call a top-level method or a built-in such as `format` or `loop` without a receiver when the class of self might have a method with the same name (for example, `sum` inside a Struct body, or `name` inside a module function). The file cannot be read in that case. `check` tells you which of the two names to change (docs/decisions/2026-12-04-receiverless-calls.md, Japanese).
- Exceptions: `raise "m"`, `raise C`, `raise C, m`, `raise C.new(m)`, and `raise e` (C is a built-in exception class; `Math::DomainError` also works); `begin ... rescue C1, C2 => e ... rescue => e ... ensure ... end`; `rescue` and `ensure` in a method or block body; `x rescue y`; `raise` with no argument; `raise` with `cause: x` (except `raise e`); `$!`; `e.message`; `e.cause`; `p e`. `x.class` (`p`, `puts`, `name`, `==`; use `is_a?` to compare with a class name such as `TypeError`). Class checks `x.is_a?(C)` and `x.kind_of?(C)` (built-in classes and modules, and classes defined in the file)
- Classes: `class C`, `initialize`, instance variables, `attr_reader` / `attr_writer` / `attr_accessor`. Inheritance `class C < P` (P is a class or exception class defined earlier in the file, or, in the supported forms, `Array`, `Hash`, `String`, `Range`, `Numeric`, or `BasicObject`), `super` (also in module methods and with a block), custom exception classes (`class MyError < StandardError; end`; the body can define `initialize`, methods, `message`, and `to_s`), reopened classes, `prepend M`, `undef`, `undef_method`, `remove_method`, `method_missing`, `respond_to_missing?`, `C.instance_methods(false)`, and `C.method_defined?(:f)` (only when the source shows that the rewritten form behaves the same), and the syntax that reopens Integer, Float, or String to add methods (`class Integer; def gcd(other) ... end; end`; you cannot add a method with the same name as a built-in method in the semantics). The reader also rewrites a method added to one object, `def o.f` (`o` is a local variable or constant that holds the result of `new` on `Object` or on a class in the file), and `self` at the top level (shown as `main`)
- Blocks: `each`, `map`, `times`, `each_pair`, `select`, `filter`, `reject`, `sum`, `count`, `inject`, `reduce`, `each_with_index`; Integer's `upto` and `downto`; String's `each_char`; Array's `each_slice`; `next` / `break`; `proc` / `lambda` / `Proc.new` and `call`; calls that pass a Proc with `&`. Parameters can also have defaults (`|a, b = 1|`), and can be `*r`, destructuring (`|a, (b, c)|`), `&b`, block-local (`|x; y|`), `it`, or keywords (`|a, k: 1, **opts|`). You can also run a block with another self (`o.instance_exec(x) { ... }`, `o.instance_eval { ... }`) and use Method objects (`m = o.method(:f)` with `call`, `arity`, `owner`, `unbind`, `&m` and so on, but not `inspect` or `==`)
- Struct, Data, and module: `P = Struct.new(:x, :y)`, `P = Data.define(:x, :y)` (also `def self.f` in the block, and `P.members`), `def`, `def self.f`, constants, and `M::K` in `module M`, and `include M`, `include Comparable`, and `include Enumerable`. The reader also rewrites classes and modules nested in a module or class (`M::C`), `include` and `attr_reader` in a module, `extend M`, `module_function`, `extend self`, instance variables of the class itself (`@x` in `def self.f`), and statements in a module body (`@table = {}`, `register(:a)`; not statements that might see a definition written after them), unless the file uses methods such as `const_get` or `ancestors`
- Enumerable and Enumerator: `map`, `select`, `sort_by`, `group_by`, `tally`, `chunk_while`, `each_slice`, `zip`, and more on built-in Array, Range, and Hash, and on classes that `include Enumerable`. Calling these without a block returns an Enumerator, which you can chain with `with_index`, `next`, `peek`, `size`, and so on. `Enumerator.new { |y| ... }` also works, even when the block prints or raises (`next` and `feed` continue from where it stopped), and so do `return to_enum(:each) unless block_given?` and `enum_for`. Also `step` (Integer and Float, including the endless form) and `loop do ... end`
- Exit hooks and `defined?`: `at_exit { ... }` and `END { ... }` (the last one registered runs first; `exit` and `abort` are not read), `defined?(X)`, `defined?(o.f)`, and similar forms (except in a file that creates constants or methods at run time), and `eval("...")` with a fixed literal
- Fiber: `Fiber.new { ... Fiber.yield v ... }` with `resume` and `alive?`. Write each `Fiber.yield` in the body, inside `if`, `case`, `while`, `begin`, `loop`, `times`, `each`, and similar loops, or in a method of the same class that the body calls. `Fiber.current`, `Fiber[:key]`, `transfer`, `Fiber#raise`, and `Fiber#kill` also work
- Thread: threads that you await with `value` or `join` right after you create them, and threads whose block neither changes anything outside nor prints (you can write `n += 1` inside the same `Mutex#synchronize`, use a `Queue` that one thread fills and one thread empties with `pop`, fill an array or Hash that no other thread writes, write `out[i] = x` when each index belongs to one thread, and append to an array with `out << x` inside the same `Mutex#synchronize` when you use only `out.sort`, `out.size`, and similar results afterwards). A file is read only when its source shows that the result is the same for every thread schedule. The reader and tests check this; it is not proved in Lean ([trust-boundary.en.md](trust-boundary.en.md))
- Math: `Math.sqrt`, `exp`, `log` (including `Math.log(x, b)`), `log2`, `sin`, `cos`, `ldexp`, `frexp`, `hypot`, `atan2`, `tan`, `atan`, `asin`, `acos`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `cbrt`, `log10`, `log1p`, `expm1`, `erf`, `erfc`, `gamma`, and `lgamma`, and `Math::PI` and `Math::E`. For `exp`, `log`, `log2`, `sin`, `cos`, `tan`, `atan`, `asin`, `acos`, `hypot`, and `atan2`, a result very close to a rounding boundary is out of model, because libm error means CRuby's value is not determined (docs/decisions/2026-12-15-math-functions.md and 2026-12-15-math-module.md, and 2026-12-21-math-tan-atan-asin-acos.md, Japanese). For the functions from `sinh` on, the result is in the model only when glibc's algorithm gives the correctly rounded value; `gamma` of a non-integer, and `lgamma` of a negative number, are out of model. The argument of `lgamma` and `frexp` must be a literal, a constant, or a local variable (docs/decisions/2026-12-22-math-libm-rest.md, Japanese).
- Other classes and libraries: `Marshal.dump` and `Marshal.load` (the dump is a byte String), `StringIO` (`require "stringio"`), the main methods of `StringScanner` (`require "strscan"`), `OpenStruct` (`require "ostruct"`), `JSON.generate`, `to_json`, and `JSON.parse` (`require "json"`), `Monitor`, and `Forwardable`, `Set`, `Thread::Mutex`, `Thread::Queue`, `SizedQueue`, `ConditionVariable`, and `MonitorMixin`, Rational and Complex, and regular expressions with MatchData
- Built-in methods (with a receiver): the available methods differ by class. The list below shows only the main ones; many more are supported (such as `nil?`, `dup`, `**`, and `divmod`; Array's `compact`, `sort!`, and `+`; and String's `center`, `insert`, `upcase!`, and `<`). See docs/coverage/features.md (Japanese) for all of them. For an unsupported combination, `check` reports it as out of model and shows a suggested rewrite if there is one.
  - Array: `length`, `size`, `[]`, `[]=`, `push`, `<<`, `pop`, `first`, `last`, `empty?`, `include?`, `reverse`, `join`, `sum`, `count`, `min`, `max`, `sort`, `to_s`, `inspect`, `shift`, `unshift`, `prepend`, `insert`
  - Hash: `[]`, `[]=`, `fetch`, `key?`, `has_key?`, `include?`, `member?`, `delete`, `keys`, `values`, `empty?`, `length`, `size`, `count`, `to_s`, `inspect`
  - String: `length`, `size`, `[]`, `to_i`, `to_s`, `inspect`, `reverse`, `upcase`, `downcase`, `split` (no argument, or one String as the separator), `chars`, `empty?`, `include?`, `ord`, `+`, `*`, `==`, `!=`, `<=>`, and `<` and the other comparison operators
  - Mutable String: create one with `String.new`, `String.new(s)`, `s.dup`, or a literal written as `+"..."`, and change it with `<<` (a String or an Integer from 0 to 127), `concat`, `prepend`, `replace`, and `clear`. You cannot change a literal, or the result of `"a" + b` or `"#{x}"`, as it is (recreate it with `+"..."` or `dup`). When you compare, concatenate, or repeat, as in `s == "a"`, `"a" == s`, `"a" + s`, and `s * 3`, the mutable String can be on either side (`s % x` is not supported yet).
  - Integer and Float: the four arithmetic operations and comparison; `to_s`, `to_f`, `to_i`, `floor`, `ceil`, `round`, and `truncate` (Float also accepts a number of digits); Integer's `even?`, `odd?`, `zero?`, `abs`, and `chr` (printable ASCII and named control characters such as `\n`)
  - Symbol: `==`, `!=`, `to_s`, `to_sym`, `inspect`, `length`, and `size` (including String's `to_sym`), and `when :a` in `case/when`
  - Range: `include?`, `member?`, `cover?`, `===`, `first`, `last`, `sum`, `count`, `min`, `max`
- Output: `puts`, `p`, `print`, and `printf` (`p` and `puts` print objects of your own classes the same way CRuby does). For format strings: `format`, `sprintf`, `"%05.2f" % x`, and `"%d-%d" % [a, b]` (`%d`, `%i`, `%u`, `%x`, `%X`, `%o`, `%b`, `%f`, `%s`, and `%%`, with the flags `-`, `0`, `+`, and space, plus width and precision)

## 3. Rewriting ordinary Ruby

These are the same rewrites that `check` suggests. Each one is in `tests/spinelean/rewrites.rb`, and `make check` confirms that CRuby, Spinel, and the semantics give the same result.

| Ordinary Ruby | In spinelean's Ruby subset |
|---|---|
| `s << t` (String) | `s = s + t` |
| `A::B` such as `File::SEPARATOR` (`Float::INFINITY`, `Math::PI`, and similar are allowed) | A constant assigned at the top level (`LIMIT = 10`) |
| `def hash` or `def eql?` that prints or changes an object | `hash` and `eql?` that only return a value. Ruby does not define how often or in which order it calls them. You can define `to_s` when the source shows every place that calls it. |

## 4. What you cannot write yet

`tests/spinelean_survey/` has 17 ordinary Ruby programs. As of 2026-12-19, 15 of them pass as they are.
The other 2 (`bank.rb` and `caesar.rb`) also pass in the versions in `tests/spinelean_survey/rewritten/`, which apply the rewrites in section 3.
(You can check this with `$CRUBY harness/spinelean_survey.rb [DIR]`.)

You cannot write the following yet (checked with `bin/spinelean check` on 2026-12-19). Some of them `check` reports as "outside spinelean's Ruby subset". Others can be read, but stop with "out of model" when you run them.

- Constants and assignment: `A::B` such as `File::SEPARATOR` (Float constants, `Math::PI`, `Math::E`, and `M::K` assigned in a module body are allowed); reassigning a constant
- Parameters: some keyword arguments of built-in methods (such as `shuffle(random: r)`; you can write `round(half: :even)`, `lines(chomp: true)`, `format("%<n>d", n: 3)`, and `Rational(s, exception: false)`), keyword arguments whose call target cannot be determined from the source, in a file that also inspects methods with `parameters`, `arity`, or `method(:f)` (in other files you can write them), and splat of more than eight elements into a method that takes any number of arguments (the program is read, but such a call is outside the semantics)
- Classes: reopening a class you defined yourself when statements between the two definitions use its methods (a file that only defines things in between is fine); `P.new(y: 2, x: 1)` with the members in a different order (Data); defining `inspect`, `hash`, `===`, and similar names in your own class (you can define operators such as `+`, `!`, and `=~`, and `to_s`, unless the file uses built-in methods such as `step` that may call them internally; `sum`, `inject(:+)`, and `sort` are fine)
- Built-in methods: creating an object from a class value (`x.class.new`); using an `object_id` as a number or a String (comparing two of them, and using them as Hash keys, works); using as a Hash key an object of a class that assigns no instance variable outside `initialize` (a value object); `sort_by` with duplicate keys; `min` on an array that mixes Integer and String; and so on
- Blocks: procs with defaults, `*r`, or keyword parameters whose callers cannot be determined from the source, such as a proc stored in an array
- Enumerator: `Enumerator.new` when the block stores `y` or passes it to another method; `next` on an `Enumerator.new` chained with `with_index`, `cycle`, and so on; `size` on an Enumerator made by `to_enum`; `next` on a Hash's Enumerator and on the Enumerator of an array's `each_slice`; `size` on a `loop` without a block that is stored in a variable
- Fiber: `Fiber.yield` in the block of `map` and similar methods, in a method of another object, or in a recursive method; `transfer` in a method that a Fiber calls; `Fiber#kill` on the running Fiber; `inspect`
- Thread: changing the same index, or the order of the elements, of an array or Hash from two or more threads; a `Queue` that two or more threads fill or empty; `n += 1` without a `Mutex`; changing something a block reads before you await the thread; threads that wait for each other with `ConditionVariable`, `SizedQueue`, or `Monitor`; `kill`, `priority=`, and `join` with a time limit
- Exceptions: `backtrace` and `full_message` of a raised exception; rescuing an integer overflow (RangeError) in Spinel mode
- Formatting: `%e`; `print` with no argument in a program that requires `stringio`; `s % x` where the right side is an object
- Changing a String that comes straight from a literal or from string interpolation (such as `s << t`; a literal is frozen in Spinel, so this raises FrozenError; recreate it with `+"..."` or `dup`)
- Global variables that Ruby predefines, such as `$_` and `$0`
- Calling a method with no receiver when the file does not define it (`rand`, `sleep`, `require` of a library the semantics does not have, or an undefined `foo`).
  In CRuby, a Kernel method might run or might raise NameError, so the results differ. spinelean refuses to read such code.

When you catch an exception in an instance variable, as in `rescue => @x`, the variable stays nil on Spinel because of a Spinel bug. Catch it in a local variable instead.
