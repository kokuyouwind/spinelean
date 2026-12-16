# Roadmap (spinelean's Ruby subset)

English | [日本語](roadmap.md)

This is the plan as of 2026-12-07.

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
| L1 | Symbol, constants, multiple assignment, `raise` / `rescue` (`else`, `ensure`, `retry`), `is_a?`, parameters with defaults, inheritance, the syntax that reopens built-in classes, Struct, Data, `include` of a module, `def self.f`, `M::K`, Comparable, Enumerable, Enumerator, `step`, and `format` | The original items are reached. We are adding the rest, such as parameter forms (see "Next additions" below). |
| L2 | Bit operations, binary String, `bytes` / `pack`, and mutable String | Not yet |
| L3 | I/O, regular expressions, threads, and metaprogramming | Not in the semantics |

We put the syntax that reopens built-in classes (`class Integer; def gcd(other) ... end; end`) in L1.
Spinel itself writes `builtins/*.rb` with this syntax, so it is in scope for coverage.

### Next additions

We pick from the most common reasons a program cannot be read in `make coverage`. As of 2026-12-07, the most common are:

- Parameter forms: rest (`*args`), keyword arguments, multiple assignment with `*`, and splat in a call
- Commonly used built-ins: `nil?`, `dup`, `class`, and `**`
- `include` in a module body, and built-in constants such as `Float::INFINITY`
- Unary `+` (`+"..."`; we handle it in L2 together with mutable String)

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
| Enumerable and Enumerator | Spinel `builtins/enumerable.rb` and others | General lemmas that derive the specifications of `sum`, `count`, `find`, `any?`, `all?`, `none?`, `uniq`, `tally`, `group_by`, `chunk`, `chunk_while`, `slice_when`, and others from the specification of `each`, and the specifications for chained Enumerators. `Specs/ScoreCard.lean`, `Specs/ChunkMap.lean`, and others |

### Candidates

| Subject | Source | Property to prove | Line needed |
| --- | --- | --- | --- |
| Observable | Spinel `packages/observer` | `notify_observers` notifies each observer exactly once, in the order of `add_observer`, only when `changed` is true, and `changed?` is false afterward | The semantics now has object keys (heap objects), `respond_to?`, `defined?(@x)`, `__send__`, and module instance variables (docs/decisions/2026-12-16-object-introspect.md, Japanese). What remains is variable-length parameters `*arg` (in definitions and calls) and `def` of assignment methods (`def price=(v)`). A value object cannot be used as a key on the observer side. |

We do not use shellwords, uri, time, and similar libraries as demonstrations, because their implementations use regular expressions (L3).

## How we run demonstrations

- Keep them separate from changes that add features. They are not part of the completion criteria for a line.
- Copy the subject from the real source into `tests/programs/` and record the source (file and commit) and the license.
  Make it a theorem target with `bin/spinelean add`, and write the specification below the "Method specifications" heading in `Specs/<Module>.lean`.
- Note at the top of the file any place you changed when copying (for example, passing the receiver as an argument). Keep changes to those that do not alter the meaning.
- If a copied subject gives different results on CRuby and Spinel, classify it the same way as a mismatch in differential testing.
