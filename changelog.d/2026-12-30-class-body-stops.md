### Added

- `alias f initialize`, with or without `public :f`.
- A private `===` that `case` or `grep` calls, and `map(&:name)` when some class makes `name` private.
- `public_send("na" + "me")` with a name built from string literals.
- `def self.new` and `def self.allocate` in an exception class, `allocate` inside a `Struct` class's own `new`, and `def Base.new` inside a method that runs later.
- `begin … end` without `rescue` around `def` in a class body.
- `return` and `yield` inside methods and lambdas that an `included` hook defines.
- A class that includes a module with `extend self`.
- `remove_method` for conversion methods such as `to_str`, when a superclass also defines them.
- `instance_variables`, `display`, and `undef` of a member on a `Struct` subclass.
- `k::Name` for a constant that no class has. It raises the same `NameError` as CRuby.

### Fixed

- `x = self` at the top level now keeps the main object. Before, `x.class` could return `NilClass`.
- A method that `alias f initialize` creates is now private, as in CRuby.
- `super` inside `def self.new` of a reopened `Struct.new(...)` class is no longer read as creating an instance.
