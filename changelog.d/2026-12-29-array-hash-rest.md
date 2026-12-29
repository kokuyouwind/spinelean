### Features

- `Array` and `Hash` methods raise the same `TypeError`, `ArgumentError`, or `NoMethodError` as CRuby for more argument types and argument counts.
- Calls that change a frozen array or hash raise the argument error or `FrozenError` in the same order as CRuby.
- `Array.new(n)` and `Array.new(n, value)` accept a size that is known only at run time.
- `include?`, `index`, `count`, `delete`, `assoc`, and similar searches support a user-defined `==` that changes the array being searched.
- `zip` accepts ranges, hashes, enumerators, and `Enumerable` objects, and any number of arguments, with or without a block.
- `fetch` and `product` accept a block, and `each_pair`, `each_key`, `each_value`, and `map` on a hash return an enumerator without one.
- `inject` accepts an operator name alone.

### Bug fixes

- `Regexp#match` and `Regexp#match?` raise `RangeError` for a position that does not fit in 64 bits, even when the subject is `nil` or not a string.
- `+s` returns a copy of a string literal in programs that also call `Marshal.dump`.
- The enumerators from `combination` and `repeated_combination` show the original argument, such as `combination(2.5)`.
