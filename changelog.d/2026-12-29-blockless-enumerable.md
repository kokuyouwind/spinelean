### Features

- Methods called without a block, such as `select`, `sort_by`, `group_by`, and `each_entry`, return an `Enumerator` on arrays, hashes, ranges, sets, structs, enumerators, and classes that include `Enumerable`.
- `Enumerator::Chain`, `Enumerator::Product`, `Enumerator#+`, and `Enumerator::Yielder` are supported.
- `Enumerator#next` and `peek` work on hashes, sets, and classes that define `each`, when `each` has no side effect.
- `to_enum` and `enum_for` are supported on built-in values and structs.
- `Array#[]` accepts an arithmetic sequence such as `(0..).step(2)`.
- `hash` of a `Hash`, `Set`, `Struct`, or `Data` value is computed from its contents.

### Bug fixes

- The value of a block passed to `with_index`, `each_with_index`, or `with_object` reaches the original method of the enumerator, and other methods return `nil` to it, as in CRuby.
- Assigning to a frozen array at a negative index before its start, such as `a[-9] = 5`, raises `IndexError` in CRuby mode, as in CRuby.
- `String#split` with the regular expression `/ /x` splits at each space, as in CRuby, instead of at every character.
- `each_slice` and `each_cons` with a huge count raise `ArgumentError` for a class whose `size` returns `nil`, as in CRuby.
- Changing an array that `next` returned from `each_slice` on an `Enumerator.new` value no longer changes the next slice.
- `$1` read after `String#partition` or a similar method is no longer `nil` in a program that redefines that method inside a condition. Such a program is now reported as unsupported.
