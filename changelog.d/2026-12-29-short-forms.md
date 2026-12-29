### Added

- Constants whose value changes: `A += 1`, `A ||= 1`, `M::X = 2`, and multiple assignment to `M::X`.
- `return` in the middle of `initialize`.
- `$_`, bare `print`, a bare `/regexp/` in a condition, and `~/regexp/`.
- The `-n`, `-p`, `-l`, `-a`, `-0`, `-F`, and `-w` switches on a `#!ruby` line.
- `$\`, `$VERBOSE`, `$DEBUG`, and `$LOAD_PATH.unshift(...)` as a statement.
- `{ x:, y: }`, `s[i, 2] += t`, `for $g, @h in xs`, `BEGIN { ... }`, `END { ... }`, and `# shareable_constant_value: literal`.
- `object.extend(M)` for an object held in a top-level variable, and `include M` at the top level when `M` only holds constants.
- Nested targets such as `(a, b), c = value` when the value converts with `to_ary`.
- `redo` in a block that has its own `rescue`.
- `in [a, ]` and `in ->(x) { ... }` patterns.

### Fixed

- A method that calls a top-level method before its definition runs now raises `NameError` instead of `NoMethodError`.
- `nil =~ regexp` no longer clears `$~`.
- A method that reads an outer constant before its class is reopened with a constant of the same name no longer raises `NameError`. This form now stops as unsupported.
- Lazy stages of an enumerator that yields two values, such as `xs.each_with_index.lazy.map { |v, i| ... }`, and the block of `xs.slice_when { |a, b| ... }.each`, now receive both values in a file with a class that defines `to_ary` or `method_missing`.
- A name that `defined?(name = value)` turns into a local variable is no longer read as a method call. This form now stops as unsupported.
- `super` no longer loses the block when the parent method is redefined later without one. This form is no longer read.
- `([a, b]).max` with parentheses now calls `<=>` in the same order as `[a, b].max` in a file with a subclass of `Numeric`.
