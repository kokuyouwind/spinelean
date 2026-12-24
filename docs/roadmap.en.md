# Roadmap (spinelean's Ruby subset)

English | [日本語](roadmap.md)

This is the plan as of 2026-12-20.

## Goal

**Cover as much Ruby code that Spinel can compile as possible, and let users write Lean proofs about that code.**
To do this, we extend spinelean's Ruby subset until it covers all the Ruby syntax elements that Spinel supports
(docs/decisions/2026-12-05-oss-name-purpose.md, Japanese).

We measure progress by how many programs we can handle in a set that we did not pick by hand (Spinel's tests and CRuby's bootstraptest)
(`make coverage`; the results are in [docs/coverage/](coverage/) (Japanese)).
We treat proofs as a demonstration that we can show useful properties on top of the semantics.

## Lines

| Line | Contents | Status |
| --- | --- | --- |
| L0 | Integer, Float, ASCII String, Array, Hash, Range, blocks, Proc, classes without inheritance, return, and commonly used built-ins | Reached |
| L1 | Symbol, constants, multiple assignment, `raise` / `rescue` (`else`, `ensure`, `retry`), `is_a?`, parameters with defaults, inheritance, the syntax that reopens built-in classes, Struct, Data, `include` of a module, `def self.f`, `M::K`, Comparable, Enumerable, Enumerator, `step`, and `format`, plus rest parameters `*r`, assignment methods `def x=(v)`, pattern matching with `case/in`, and `catch` / `throw` | Reached. Keyword arguments and multiple assignment with `*` are rewritten before reading (forms whose call target cannot be determined remain). |
| L2 | Bit operations, binary String, `bytes` / `pack`, and mutable String | Reached. Strings are UTF-8, and broken UTF-8 and ASCII-8BIT byte strings are values too. Bignum in Spinel mode and `Marshal.dump` / `load` are also in. (`pack` is not in the semantics.) |
| L3 | I/O, regular expressions, threads, and metaprogramming | Partly in: regular expressions and MatchData, StringIO, `Thread::Mutex` and `Thread::Queue`, and `respond_to?`, `__send__`, and `method(:name)`. Theorems can cover any command-line arguments (`ARGV`), standard input (`gets` and others), and `ENV`. Other outside input (`File`, `system`, and `Time.now`) needs a design decision about passing it in as an argument, so it is not in yet. A Fiber is read when each `Fiber.yield` is written directly in its body. A file that uses Thread is read only when its source shows that the result is the same for every thread schedule. |

We put the syntax that reopens built-in classes (`class Integer; def gcd(other) ... end; end`) in L1.
Spinel itself writes `builtins/*.rb` with this syntax, so it is in scope for coverage.

### Next additions

We pick from the most common reasons a program cannot be read in `make coverage`. As of 2026-12-23, the most common are:

- Parameter forms: keyword arguments to methods with keyword parameters whose call target cannot be determined, optional and keyword parameters of procs whose callers cannot be determined, and some keyword arguments of built-in methods (`random:`, `in:`, `buffer:`)
- Inheriting from or reopening built-in classes
- Global variables that Ruby predefines, such as `$!`, and Symbols that are not in identifier form (such as `:+`)
- Outside input (`File`, `Time.now`, and libraries loaded with `require`), which needs a design decision. Theorems can already cover any `ARGV`, standard input, and `ENV`

## Demonstrations

We pick the subjects from built-in features and libraries that Spinel and CRuby actually write in Ruby.

### Proved

| Subject | Source | Property proved |
| --- | --- | --- |
| `Integer#times` | CRuby 4.0.4 `numeric.rb` | The semantics' built-in `times` and this Ruby definition agree for any block (including `break`, `next`, exceptions, and output). `tests/programs/int_times.rb` and `Specs/IntTimes.lean` |
| `Integer#to_s(base)` and `String#to_i(base)` | A C implementation in Spinel; rewritten in Ruby | The result of `to_s` has only base-`base` digits and no leading 0. `to_i(to_s(n, b), b) = n`. `tests/programs/int_base.rb` and `Specs/IntBase.lean` |
| Calendar calculation | Spinel `packages/date` (the pure Ruby version of ruby/date) | The round trip between the Julian day number and a valid year-month-day (Gregorian calendar). `tests/programs/date_jd.rb` and `Specs/DateJd.lean` |
| `Integer#gcd` and `Integer#lcm` | Spinel `builtins/integer.rb` | With the syntax that reopens a built-in class kept as written, they equal `Int.gcd` and `Int.lcm` for any Integer. A non-Integer argument raises TypeError. `tests/programs/int_gcd_open.rb` and `Specs/IntGcdOpen.lean` |
| Comparable | Spinel `builtins/comparable.rb` | The general specification of `clamp` and `between?` for a class whose `<=>` returns an integer. `Specs/MoneyClamp.lean` |
| `Integer#ceildiv`, `bit_length`, and `digits` | Spinel `builtins/integer.rb` | With the syntax that reopens a built-in class kept as written, `ceildiv` and `bit_length` give the same results as the semantics' built-ins (we renamed them to `ceildiv_r` and `bit_length_r`). If b > 0, then `b·(q−1) < a ≤ b·q`; if n > 0, then `2^(r−1) ≤ n < 2^r`; each digit of `digits` is less than the base and `Σ dᵢ·baseⁱ = n`; 0 gives `[0]`; a negative number raises Math::DomainError. `tests/programs/int_digits_open.rb` and `Specs/IntDigitsOpen.lean` |
| Enumerator helpers | Spinel `builtins/enumerator.rb` | The `__enumw_*` helpers, which Spinel rewrites an Enumerator call into when the block uses `break`. When the receiver is an array, `__enumw_each_entry(xs)` gives the same result as `xs.each` for any block (including `break`, exceptions, output, and the heap). `__enumw_map`, `select`, and `reject` give the same results as the built-in `map`, `select`, and `reject` for blocks that do not change state. `tests/programs/enumw_helpers.rb` and `Specs/EnumwHelpers.lean` |
| Set | Spinel `packages/set/set.rb` | We modeled the core, which stores elements in an array, under the name `ArySet`. Elements can be Integer, String, Symbol, nil, true, or false (mixed is allowed). `include?` tests membership, `delete` is `filter`, and union, intersection, and difference are arrays without duplicates that satisfy the membership laws (`∨`, `∧`, and `∧ ¬`). We also added the general specification of the built-in `Array#delete_if`. `tests/programs/ary_set.rb` and `Specs/ArySet.lean` |
| Core of IPAddr | Spinel `packages/ipaddr` (ruby/ipaddr 1.2.8) | We modeled the IPv4 branch under the name `Ip4Addr`. The network `ip4(a).mask(p)` contains the host `ip4(x)` exactly when `x & mask == net` (the top p bits are equal). The result of `mask(p)` is the address that keeps the top p bits, together with a mask of length p, and its `prefix` is p. An address out of range raises ArgumentError. `tests/programs/ip4_addr.rb` and `Specs/Ip4Addr.lean` |
| IPv6 in IPAddr | Spinel `packages/ipaddr` (ruby/ipaddr 1.2.8) | We modeled the IPv6 branch under the name `Ip6Addr`. Even for addresses above 2^64 (CRuby mode), the same `include?` property as IPv4 holds (`x >> (128 − p) == a >> (128 − p)`), and the `prefix` of `mask(p)` is p. `ipv4_mapped?` is equivalent to being contained in `::ffff:0:0/96`. Spinel gives the same result as CRuby (an integer literal beyond int64 is a Bignum). `tests/programs/ip6_addr.rb` and `Specs/Ip6Addr.lean` |
| Observable | Spinel `packages/observer` | `notify_observers` notifies nobody unless `changed`, and otherwise calls each observer exactly once, in the order of `add_observer`. During notification, an observer removed before its turn is skipped, a rewritten method is the one called, and adding a new observer raises a RuntimeError (as in CRuby), which stops the notification. `tests/programs/observable.rb` and `Specs/Observable.lean` |
| Byte truncation | Written for spinelean (`byteslice` and `valid_encoding?`) | For a valid UTF-8 `s` and an integer `n ≥ 0` (within int64 in Spinel mode), `truncate_bytes(s, n)` returns the longest valid UTF-8 prefix of `s` that is at most `n` bytes (no encoding error can occur). `tests/programs/byte_truncate.rb` and `Specs/ByteTruncate.lean` |
| Deep copy with Marshal | Written for spinelean (`Marshal.load(Marshal.dump(xs))`) | For an array of Integers in range, `deep_copy(xs)` returns a different array with equal contents and leaves the original unchanged. `tests/programs/marshal_deep_copy.rb` and `Specs/MarshalDeepCopy.lean` |
| Splitting a Bignum | Written for spinelean | For any integer `x`, in both modes, `hi(x)` and `lo(x)` are the quotient and remainder of floor division by `2 ** 64`, and `join(hi(x), lo(x))` gives back `x` (in Spinel mode too, beyond int64, as in CRuby). `tests/programs/bignum_limbs.rb` and `Specs/BignumLimbs.lean` |
| Pattern matching | Written for spinelean (`case/in`) | `area` returns the area for each pattern, `[:circle, r]` and `[:rect, w, h]`, and 0 for a value that is not a shape. `tests/programs/pattern_area.rb` and `Specs/PatternArea.lean` |
| Enumerable and Enumerator | Spinel `builtins/enumerable.rb` and others | General lemmas that derive the specifications of `sum`, `count`, `find`, `any?`, `all?`, `none?`, `uniq`, `tally`, `group_by`, `chunk`, `chunk_while`, `slice_when`, and others from the specification of `each`, and the specifications for chained Enumerators. `Specs/ScoreCard.lean`, `Specs/ChunkMap.lean`, and others |

### Candidates

| Subject | Source | Property to prove | Line needed |
| --- | --- | --- | --- |
| shellwords | CRuby `lib/shellwords.rb` | `shellsplit(shelljoin(xs)) == xs` | Regular expressions are now in the semantics. We still need to check that what `shellsplit` uses (`\G`, the atomic group `(?>...)`, `scan` with a block, and `gsub!`) fits the semantics. |

## How we run demonstrations

- Keep them separate from changes that add features. They are not part of the completion criteria for a line.
- Copy the subject from the real source into `tests/programs/` and record the source (file and commit) and the license.
  Make it a theorem target with `bin/spinelean add`, and write the specification below the "Method specifications" heading in `Specs/<Module>.lean`.
- Note at the top of the file any place you changed when copying (for example, passing the receiver as an argument). Keep changes to those that do not alter the meaning.
- If a copied subject gives different results on CRuby and Spinel, classify it the same way as a mismatch in differential testing.
