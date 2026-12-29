### Added

- Classes that define methods Ruby calls implicitly (`to_str`, `to_ary`, `to_int`, `to_hash`, `to_proc`, `to_path`, `coerce`, `method_missing`, `respond_to?`, and `respond_to_missing?`) can now be read when their objects reach built-in methods in places that the source rewriting cannot cover. The semantics asks the object in the same order as CRuby. Forms whose order or result is not modeled stop as unsupported.

### Fixed

- `1.pow(-1, x)` now raises `RangeError` before it checks the type of `x`.
- Some programs printed a value that differs from CRuby. They now print the same value or stop as unsupported: `Rational#clamp` with objects that define `==` but not `<=>`, `format` with an object that defines `to_ary`, `freeze`, `dup`, and `clone` of an object with `method_missing`, `inspect` of an object with its own `respond_to?`, and operators called on an object whose `method_missing` takes keyword arguments.
- `super(first, last)` in `initialize` of a class that inherits from `Range` now returns `nil`.
