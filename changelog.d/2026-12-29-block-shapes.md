### Added

- A proc with optional, rest, or destructuring parameters can now be stored in an array, a hash, or an instance variable and called with any number of values.
- Classes that include `Enumerable` can now have an `each` that takes parameters or yields different numbers of values.
- Methods with an unused `&block`, or with `...`, when no call in the file passes a block.
- `raise(cause: e)`, `raise(**options)`, and `raise(*args, &block)`.
- `break` in a block given to `Proc#call`.
- `parameters` on a proc, lambda, or top-level method written in the file, when a parameter name is repeated or the block uses `_1` or `it`.
- Default values that read `$~` or `$1` set by an earlier default value.
- `map!.with_index`, `select!.each`, `pack` with `**options`, `next 1, key: 2`, and the value of `class_eval` on a class with a path such as `Shop::Till`.

### Fixed

- `map(&:class)` on a class whose `each` yields any number of values other than one no longer returns a result. CRuby raises `ArgumentError` there, and spinelean now reports the form as unsupported.
- `select!.each { |*pair| … }` on a hash now receives the key and the value as two values.
- `block_given?` no longer returns true without a block in a file that redefines `NilClass#nil?`.
- A proc with optional or rest parameters called through `q.call(...)` with one array and no keywords no longer receives the elements of the array as separate values.
- `each_slice` and `each_cons` with a size of `2**20` or more, stored in a variable, no longer return a result where CRuby raises `ArgumentError`.
- A lambda passed with `&` before the definition of a class whose `each` yields two values no longer raises `NameError`.
