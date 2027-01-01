### Language and semantics

- `a.eql?(b)` on nested arrays, hashes, and structs now calls the program's own `eql?` in order. `Hash#rehash` re-inserts every key.
- `values_at`, `fetch_values`, `slice`, and `except` with Array, Hash, or object keys. Exceptions, Procs, Time values, and `x.hash` results as hash keys.
- Keys whose `hash` or `eql?` has side effects, when CRuby and Spinel call them the same number of times.
- `inspect` of the enumerators returned by `step`, `%`, and `each` on a range of objects or of mutable strings.
- `def inspect = super` and `def to_s = super`.
- `array * "sep"` with elements that define `to_s`, `to_str`, or `to_ary`, `join` with a separator that is not a String, and `to_h` with elements that define `to_ary`.
- Messages of NoMatchingPatternError that show objects inside arrays and hashes.

### Fixes

- `1.step(10, by: 3).inspect` is now `(1.step(10, by: 3))`, as in CRuby. It was `(1.step(to: 10, by: 3))`.
- A string literal that holds one interpolation and ends with a line continuation returns the interpolated string itself, as in CRuby.
- A hash that mixes keys whose `hash` returns an integer with built-in keys no longer calls `eql?` with the built-in key. It could raise a wrong NoMethodError.
- A method named `pack` that is made with `alias` is no longer read as `Array#pack`.
- Regular expressions that start with a multiline `.*`, such as `"ab".rindex(/.*b/m)`, are now tried only at the position where the search starts, as in CRuby.
- Division of a Complex with a Rational part by `-0.0` has the same sign as in CRuby.
- `klass.new(a: 1)` no longer raises NameError when a Struct or Data constant is defined later in the file.
