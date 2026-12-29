### Added

- Classes made with `Struct.new` or `Data.define` that alias their constructors, such as `class << Row; alias build []; end`.
- `def self.f` at the top level when the file also defines a top-level `def f`.
- `dup` and `clone` of an object that has its own singleton methods, singleton methods on an object whose class uses `prepend`, and `def (object).f`.
- `protected` and `private` class methods declared inside `class << self`.
- Private conversion methods, such as `private def to_str`.
- `alias` of a method that calls `super`.
- `module_function` and `private` in a module when the file also uses `method(:name)`.
- `module Errno` with constants of your own, and `const_defined?(:NAME)` without a receiver.

### Fixed

- A call to `private_class_method`, `constants`, or another method of `Module` in a class body no longer runs a top-level method of the same name.
- A block that calls a top-level method before its definition now raises `NameError` instead of `NoMethodError`.
- The `NoMethodError` message of a block call to a method that is not defined yet no longer ends its name with `&`.
- `P[…]` on a `Data` class `P` that defines its own `[]` in `class << P` is no longer read as the built-in constructor.
- `parameters` of a `Proc` made from a `Method` value no longer shows invented argument names.
- `upcase(:turkic)` on a string that may be US-ASCII now stops as unsupported even when the file defines its own `upcase`.
