### Added

- `included`, `extended`, and `inherited` hooks whose body defines methods under a condition, aliases methods, or extends modules that share a name.
- Conditional `def` inside a reopened built-in class, and a conditional `class Module` or `class Class`.
- A class whose superclass is defined under a condition.
- A module passed as a value to `any?`, `all?`, `none?`, `one?`, `is_a?`, and `const_defined?`.
- `%`, `+`, and `to_sym` in files with nested classes of the same name.
- A `module_function` method that calls a class reopened later.
- `object.public_send(:name, *args)` when `name` is private or protected in some class.

### Changed

- Files with thousands of methods load much faster. A file with 30,000 methods loads in about 23 seconds instead of 9 minutes.

### Fixed

- `"#{x}!"` keeps the binary encoding of `x` in a file that has both nested classes and an anonymous `Struct`.
