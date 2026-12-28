### Added

- Method visibility that changes while the program runs: reopened classes, calls in the middle of a class body, `instance_exec`, and `public_send`.
- `puts`, `print`, string interpolation, and `format` of a class that is nested in a module, and `self` and `name` in the body of such a class.
- `class String::Helper`, constants such as `X = Float::INFINITY` inside a module, and `NameError` for a constant that only another module defines.
- `initialize` and `self.append_features` in a module.
- `Class.new(Parent)` without a block in a method, block, or loop that runs up to eight times.
- Constants in a class body that build objects of the class, such as `ONE = new(1)`.

### Fixed

- A call that runs before and after its method becomes private now reports the right `NoMethodError` message.
- `respond_to?` in a class body no longer answers `true` for a method that a later `include`, `attr_accessor`, or `alias` adds.
- `join` and `unpack` no longer raise `NameError` when they run before a class that defines both `to_s` and `to_ary`.
