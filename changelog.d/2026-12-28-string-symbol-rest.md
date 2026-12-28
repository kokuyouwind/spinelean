### Features

- `encode` and `force_encoding` accept `Encoding` objects, and `scrub` accepts replacement strings. Encodings that spinelean supports raise the same conversion errors as CRuby.
- Binary strings and strings with broken UTF-8 support `[]=`, `insert`, `slice!`, `ljust`, and case methods with options. Binary strings also support `succ`.
- `split`, `index`, `match?`, `lines`, `upto`, `between?`, and `clamp` accept more argument types and positions, and raise `TypeError` or `ArgumentError` for the rest.
- Calls that change a frozen string raise the argument error or `FrozenError` in the same order as CRuby.
- Strings that exceed the size limit of Spinel raise `ArgumentError` or `NoMemoryError` in the Spinel mode.

### Fixes

- `String#match` with a string pattern reads the pattern as a regular expression, so `"abc".match("a.")` finds a match.
- Comparison errors quote symbols that need quotes, such as `:"a b"`.
- `s[/(a)(b)?/, -1] = "x"` reports the number of the group that did not match.
- `slice!` stops as out of model when it removes the last non-ASCII characters from a place other than the start, because CRuby then answers `ascii_only?` with `false`.
- Programs that define a top-level method named `call` and may ask an enumerator without a size for its `size` are no longer read. They used to print `nil`.
- `Struct#values_at` with a range that ends at `2**63 - 1` matches Spinel in the Spinel mode, and long ranges report the same index as CRuby.
- `Struct` subclasses accept `s.[]=(*args)`, `s[*args]`, and `s&.[](i)`, and `dig` with a float out of range returns `nil`.
- `s["a"]`, `slice`, `partition`, and `rpartition` on a binary string return the found string in the encoding of the argument.
