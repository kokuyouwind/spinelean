### Added

- `new(*xs, **h)` on `Struct` and `Data` classes, and `Array.new(*xs)` without a block.
- `NameError.new`, `NoMethodError.new`, `KeyError.new`, and `FrozenError.new` with a name, arguments, a receiver, or a key.
- A key written twice in a call that also passes `**h`, such as `f(a: 1, a: 2, **h)`.
- Blocks such as `|a, b = 1, *rest|` in programs that define `to_ary`.
- `...` parameters that the method never forwards.
- `freeze` and `frozen?` methods that a class defines.
- `freeze` in more programs that use `StringIO` or files.

### Fixed

- `File#path` no longer changes when the program modifies the string that it passed to `File.open`.
- `NameError#name` is `nil` for an error that the program raises with only a message, also when the program calls `equal?`.
- A subclass of a reopened `String` or `Array` with its own `method_missing` keeps the built-in methods.
