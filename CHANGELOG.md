# Changelog

All notable changes to the `spinelean` gem and the Lean semantics are recorded here. Each release is the git tag `v<version>`. The gem and the Lean part of a release come from the same tag, and the CLI stops if they differ (see "The gem and the Lean part are one release" in the [README](README.md)).

The design records behind each change are in [`docs/decisions/`](docs/decisions/) (Japanese).

## Unreleased

### Language and semantics

- Keyword arguments (required, optional, and `**opts`) of methods defined in the file, anonymous `*`, `&`, and `...`, `_1`, `def` inside `class << self`, multiple assignment with `*`, class variables, instance variables of `main`, `then`, `tap`, `itself`, `inject(:+)`, `send(:name)`, `{**h}`, `[*xs]`, `:"a#{x}"`, and compound assignment such as `f(x)[i] += 1`. When a file cannot be read as it is, the reader rewrites these forms to equivalent Ruby, only when the source shows that the result behaves the same. This rewriting is part of the trusted computing base. `ruby harness/source_rewrite.rb FILE.rb` prints the rewritten program.
- Operator methods (`def +(other)`, `[]`, `[]=`, `==`, `<<`, `-@`, and others, but not `===`, `=~`, `!=`, and `!`) and `def to_s` in your own classes, and `require` of `strscan`, `ostruct`, `json`, `monitor`, `forwardable`, and `set`. The reader rewrites these too. It replaces the first four libraries with definitions written in Ruby (`harness/library_sources/`), which are part of the trusted computing base.
- Classes and modules nested in a module or class (`M::C`), `class A::B`, reopening a class or module defined in the file, `include` and `attr_reader` in a module, `extend M`, `module_function`, `extend self`, the `self.included` hook that only calls `base.extend(ClassMethods)`, `private` with arguments, `attr_accessor` inside `class << self`, instance variables of a class or module itself, and `def each(&block)` in a class that includes `Enumerable`. The reader rewrites these too. In Lean, the class `M::C` is named `M__sr_C`.
- Methods added to built-in classes (`class Array; def second = self[1]; end`), including replacements of built-in methods, `private`, `alias`, and `include M` inside them, and classes that inherit `Array`, `Hash`, or `String`, including `initialize`, instance variables, `attr_reader`, and `def self.make`. Statements may call the added methods between the definitions, and `super` may pass a block. Class methods (`class Array; def self.wrap(x) …; end`) and `respond_to?(:second)` are also read. The reader rewrites the methods to functions and each call to a dispatch on the value's class. Names that Ruby calls implicitly, such as `each`, `to_s`, and `==`, are not supported there.
- `super` in a module method, in a class function, and in a block, `super` that passes or inherits a block, and `super` without arguments in a method with optional, rest, or keyword parameters. The reader computes the ancestors from the file and rewrites `super` to a direct call of the next method. When there is no next method, the call raises NoMethodError.
- Splat arguments in every call (`f(a, *xs, b)`), including built-in methods, `yield`, `super`, `return`, and `when *xs`; blocks passed to methods with a rest parameter; required parameters after `*r`; `case` without a subject; and a received `&blk` passed on to a built-in method. The reader rewrites a splat to a choice between ordinary calls by the number of elements. With more than eight elements (four for most built-in methods), a call whose method takes any number of arguments is outside the semantics.
- Optional, rest, required-after-rest, destructuring, and `&b` parameters of blocks, procs, and lambdas (`{ |a, b = 1, *r| … }`, `->(x, y = x) { … }`), block-local variables (`{ |x; y| … }`), `it`, `yield` inside a proc or in a method that takes `&blk`, and `xs.map(&f)` for a proc in a local variable. The reader rewrites these to required parameters, only when the source shows where each proc is called from.
- Keyword parameters of blocks, procs, and lambdas (`{ |x, k: 1, **opts| … }`, `->(x, rate:) { … }`, `**nil`), and keywords passed with `yield` and `call`; required parameters after optional ones and destructuring parameters in every `def` (`def m(a, b = 1, *r, z)`, `def m((a, b))`), and `&b` in class functions and in `C.new(&b)`. The reader rewrites keywords to one Hash passed after the positional arguments, only when the source shows where each proc is called from.
- Multiple assignment to elements, attributes, constants, and nested targets (`xs[i], xs[j] = xs[j], xs[i]`), `Hash.new { |h, k| … }`, `public_send`, `method(:f)`, `def C.f` and methods defined on one object, blocks passed to functions of modules and classes, and blocks of `fetch`, `merge`, and `C.new`. The reader rewrites most of these to calls of small methods placed in the file.
- Keyword arguments of built-in methods: `round(half:)` with or without digits, `chomp:` of `lines`, `each_line`, `gets`, `readline`, and `readlines`, `unpack(offset:)`, `named_captures(symbolize_names:)`, `clone(freeze:)`, `Rational(x, exception: false)`, `String.new(capacity:)`, named references in a literal format (`format("%<n>d", n: 1)`), and keywords that become a Hash argument (`xs.push(k: 1)`, `h.merge(**opts)`). Also `Struct.new(:a, keyword_init: true)` and `C.new(a: 1)` for a Struct. The reader rewrites these to calls without keywords. `half:` with upper-case letters, such as `"EVEN"`, is outside the semantics, because Spinel rejects it and CRuby accepts it.
- Keyword arguments passed to a method in the file that takes no keyword parameters, even when the receiver may also be a built-in object (`target.update(step: 1)` where `target` is an object of your class or a Hash), together with `*xs`, `**expr`, and `&b`. Also `C.new(**h)`, `Hash.new(x, **opts)`, and `x.class.new(k: v)` for a Data. The reader rewrites the keywords to one Hash passed as the last argument.
- `Enumerator.new { |y| … }` when the block only passes values to `y`, including endless ones (`fib.lazy.select { … }.first(3)`). The reader rewrites it to an object whose `each` yields the values. In a file that uses `next`, `peek`, or `zip`, the block must also give the same values each time and have no other effects.
- Statements in a module body (`@table = {}`, `register(:a)`, `puts`), local variables in class and module bodies, `private_constant`, and `attr_accessor` in a module; `Object.new` in programs that show its class; and `Regexp.new`, `/…#{x}…/`, `Regexp.escape`, `Regexp.union` of Strings, and `Regexp.last_match`. The reader runs a statement in a module body after the module is defined, only when the source shows that no later definition is visible to it. A pattern made at run time that is invalid or not supported is outside the semantics.
- Fixed a constant in a class or module body whose value calls, through another function, a function defined later in the body. CRuby raises NoMethodError, and the semantics returned a value. Such a file is no longer read.
- The hooks `self.inherited`, `method_added`, `singleton_method_added`, `included`, and `extended`, called when Ruby calls them, statements in a class body, class functions inherited through `<` and `super`, instance variables of a class, `x.class.new` and `k.new` on class values, comparison of classes (`<`, `<=`, `>`, `>=`, `<=>`), `superclass`, and `include?`.
- Value objects as Hash keys: objects of a class that defines `eql?` and `hash`, and Struct and Data instances, as Hash keys, Set elements, and values for `uniq`, `tally`, and `group_by`. `include?`, `index`, `count`, `delete`, `rindex`, `assoc`, and `rassoc` call the `==` that an element's class defines. Outside the semantics: `hash` and `eql?` that print or change an object, and the number that `hash` returns, because it changes on every run ([docs/decisions/2026-12-24-value-object-keys.md](docs/decisions/2026-12-24-value-object-keys.md)).
- `ARGV`. `program_output` covers a run without arguments. `spinelean add FILE.rb Module --argv` also creates a skeleton for a theorem about the output for any arguments. The arguments are frozen Strings: `ARGV[0].frozen?` and the FrozenError from `ARGV[0] << "z"` match CRuby in programs that mention `frozen?` or FrozenError. In other programs, changing an argument in place is outside the semantics.
- Standard input (`gets`, `readline`, `readlines`, and `read`, `each_line`, and `eof?` of `$stdin`) and `ENV`. `program_output` covers a run with empty standard input and no environment variables. `spinelean add FILE.rb Module --input` also creates a skeleton for a theorem about the output for any input. `$stdin` can also be read by character (`getc`, `readchar`, `each_char`), by byte (`getbyte`, `readbyte`, `each_byte`, `read(n)`), and up to a separator, a paragraph, or a byte limit (`gets(",")`, `gets("")`, `gets(80)`, and the same arguments of `readline`, `readlines`, and `each_line`). Files that also start child processes or use `Time` are not supported. A `# input: {"stdin": "a\n", "env": {"A": "1"}}` line at the top of a file gives `spinelean run` an input.
- `StringIO` with UTF-8 contents: positions count bytes, `getc` and `each_char` read one UTF-8 character, `read(n)` returns an ASCII-8BIT String, and writes must start and end on character boundaries. Reading characters from the middle of a character is outside the semantics, because CRuby marks such a result as valid UTF-8.
- `StringIO#seek(offset, whence)`, `grep`, `grep_v`, and `lazy`.
- `String#to_c` in Spinel mode for strings like `"1x"` and `"hello"`, where the leading digits, signs, `i`, and spaces are followed by a character that does not continue a number.
- `Math.sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `cbrt`, `log10`, `log1p`, `expm1`, `erf`, `erfc`, `gamma`, and `lgamma`. A result is in the semantics when glibc's algorithm gives the correctly rounded value.
- `Complex#arg`, `angle`, `phase`, and `polar`, `Math.atan`, and `Math.atan2` for more arguments, `Complex#**` with Float, Rational, and Complex exponents, and `Float#i` and `to_c` in Spinel mode.
- Fixed `Complex#**` turning a Rational part with denominator 1 into an Integer: `Complex(Rational(1, 2), 0) ** -4` is `((16/1)+(0/1)*i)`, as in CRuby.
- Fixed `case x` with a number pattern (`when 2`, `in 2`) and `2 === x` when the class of `x` defines `==` or includes Comparable: they call `x == 2`, as in CRuby. They were always false. The same fix applies to a number in a variable (`n === x`, `in ^n`, `when n`) and to `any?(2)`, `all?`, `none?`, `one?`, `grep`, and `grep_v`.
- Fixed `1 == x` when the `==` of `x` returns a value other than true or false: the result is now true or false, as in CRuby. `Float::INFINITY == Complex(0, 0)` is also in the semantics.
- Fixed `case @x` with a pattern that changes `@x`, such as `when n` where `x == n` assigns `@x`: later patterns compare the value read first, as in CRuby.
- `String#encoding` and `StringIO#external_encoding` for ASCII-only Strings, and the constants `Encoding::UTF_8`, `US_ASCII`, `ASCII_8BIT`, and `BINARY`. The reader traces how each String is built. It answers UTF-8 or US-ASCII only when the source proves it; other ASCII-only Strings stay outside the semantics. Spinel has no US-ASCII and reports UTF-8, and Spinel mode does the same.
- String literals that are not valid UTF-8 (`"\xFF"`), and more methods on such Strings and on ASCII-8BIT Strings: `+`, `*`, `<<`, `join`, interpolation, comparison, `[]`, `chars`, `each_char`, `reverse`, `split`, `setbyte`, `unpack`, and others. `Integer#chr` accepts 128 and above and an encoding. `append_as_bytes`, `setbyte`, and `<<` can add bytes above 127 to a String when the source proves that it is UTF-8. Changing such a literal in place stays outside the semantics, because it is frozen in Spinel and not in CRuby.
- `encoding` of the results of `join`, `inspect`, and `chr`, when the source proves it.
- Fixed `strip` on a String that starts with an invalid byte, and `Marshal.load` of a negative length. Both raise ArgumentError, as in CRuby.
- Fixed three results that differed from CRuby. `StopIteration#result` of an Array's `map`, `collect`, or `flat_map` Enumerator has one `nil` per yielded value, even when the Array got shorter between calls to `next`. `Array#slice!(i, n)` raises ArgumentError when `i + n` overflows a 64-bit integer. The TypeError of `"a" + true` says `true`, not `TrueClass`.
- `Enumerator#next` on `reject`, `min_by`, `max_by`, `combination`, or `permutation` of an Array that changes after the first `next` is now outside the semantics, and so is a nested `map` (such as `map.with_index`) of an Array that gets shorter. The results could differ from CRuby.
- `Set#compare_by_identity`, `Set#dup`, and `Set#freeze` and `frozen?`. In a Set compared by identity, looking up a String that was never changed in place can be outside the semantics, because the semantics does not track the identity of such Strings.
- Hashes as Hash keys and as elements of a Set, `uniq`, `tally`, and the set operations of Array, compared by contents regardless of the order of the pairs. Sets, objects, and mutable Strings can also be keys of a Hash literal.
- Fixed `Set#^` with an Array that repeats an element: `Set[1] ^ [1, 1]` is `Set[]`, as in CRuby.

## 0.2.0 (2026-12-20)

### Distribution

- Projects that depend on spinelean through `spinelean init` now download a prebuilt semantics (`.olean` files and `spinel-sem`) from the tag's GitHub Release, on Linux x86_64 and macOS arm64. The first build takes a few minutes instead of tens of minutes. On other platforms, or when the download fails, Lake builds from source as before. To check everything with your own Lean kernel, delete `.lake/packages/spinelean/lean/.lake` and run `lake build --no-cache`. `--no-cache` alone keeps the files that were already downloaded. This adds the prebuilt files to the trusted computing base for dependent projects ([`docs/trust-boundary.en.md`](docs/trust-boundary.en.md)).
- GitHub Pages: coverage tables, a syntax reference, and the semantics in mathematical notation, in English and Japanese (<https://kokuyouwind.github.io/spinelean/>).

### Language and semantics

- Pattern matching: `case/in`, `expr in pat`, and `expr => pat`, with value, array, Hash, and find patterns, `=> x` bindings, guards, pinning (`^x`), and `deconstruct` / `deconstruct_keys`.
- Bignum in Spinel mode: integer literals outside int64, and `**` and `<<` on integer literals that Spinel types as Bignum at compile time, are Bignums, following Spinel's own typing rules. Run-time overflow still raises RangeError.
- Strings are UTF-8 throughout (arguments, mutable Strings, `partition`, `scan`, `lines`, `bytes`, Unicode case mapping, `casecmp?`, `inspect`, and `dump`). Broken UTF-8 and ASCII-8BIT byte strings are values, so `byteslice`, `b`, and `valid_encoding?` work, and methods that raise on broken strings raise in the semantics too.
- `Marshal.dump` and `Marshal.load` (the dump is a byte String).
- `p`, `puts`, and `print` show objects of user-defined classes as CRuby does.
- Rest parameters (`def f(a, *r)`), splat in calls to methods of your own classes (`o.f(a, *xs)` and `__send__(m, *xs)`), and assignment methods (`def x=(v)`).
- `catch` / `throw` and `method(:name)`.
- `StringIO`, `Thread::Mutex`, and `Thread::Queue`.
- `Hash#delete` during `each`, `map`, `sum`, `count`, and Enumerable methods; `Hash#sum` with a one-parameter block; `Hash#default=` and `default_proc = nil`.
- `Math.hypot`, `Math.atan2`, `rationalize(eps)`, `String#to_c`, `sub` with a block on mutable Strings, the blockless `gsub` Enumerator, and `Enumerator#inspect`.

### Proofs

New specifications in `lean/SpinelSem/Specs/`: `Observable` (Spinel's `packages/observer`; observers removed during notification are skipped, and adding one raises RuntimeError), `ByteTruncate` (byte truncation of a valid UTF-8 String gives valid UTF-8), `MarshalDeepCopy`, `BignumLimbs`, `PatternArea`, `HashMapDelete`, and `InspectPoint`. No frozen statement in `Correct.lean` changed.

### Fixes

- `spinelean check` (and `make coverage`) no longer crashes on `super(k: v)`. It now reports the keyword argument as outside the subset.
- The 18 mismatches that `make coverage` found on 2026-12-19, where CRuby and Spinel agreed but the semantics did not. After these fixes, `make coverage` finds no program in Spinel's test suite or in CRuby's `bootstraptest` whose result in the semantics differs from the expected output. Three of the programs left are outside the semantics instead (passing a Proc with `&` to a built-in method, a Complex exponent, and `nil.step`).
  - Integer and Float methods given a Rational or Complex: `===` (also in `case`/`when`), `**`, `fdiv`, and `div`.
  - Operator assignment (`t += x`) on Rational, Complex, Set, and Time values.
  - `Range#bsearch` on Float ranges (it now searches the doubles in order, as CRuby does) and on beginless and endless Integer ranges.
  - `Time#+` and `Time#-` with a Float that is a whole number of nanoseconds.
  - The message of `NoMethodError` on `nil`, `true`, and `false` (`undefined method '+' for nil`), and of `KeyError` for a `nil` key.
  - `make coverage` now ignores a carriage return at the end of a line, as Spinel's own test runner does.

### Documentation

- The getting-started guide and the roadmap list what is newly writable and what is still missing, as of this release. The README shows refreshed `make coverage` counts.

## 0.1.0 (2026-12-16)

First release on RubyGems. The gem holds the CLI (`bin/spinelean`) and the Ruby harness it reads. `spinelean init` pins the Lean semantics as a Lake git dependency on the commit of the same tag.
