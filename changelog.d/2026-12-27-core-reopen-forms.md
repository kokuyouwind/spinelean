### Language and semantics

- Replacing `new`, `[]`, `allocate`, and `open` of a built-in class (`class Array; def self.new(*a) = …; end`), and constants added to a built-in class.
- Replacing `initialize`, `message`, and `to_s` of the built-in exception classes. The messages of exceptions that built-in operations raise are recomputed too.
- Replacing `inspect` of a built-in class: `p`, `puts`, interpolation, and the `inspect` of collections call the new definition.
- Methods added to `Class` and `Module`, private methods in a reopened built-in class, and modules included in both a built-in class and a class of the file.
- `x.public_send(:f)` for a method added to a built-in class.

### Fixed

- `join` calls `to_s` of objects inside nested arrays, and `String(x)` calls a `to_s` defined in the file.
- `super()` in the `initialize` of a reopened exception class calls the replaced `initialize` of a superclass.
- `self.class` in a method added to `Object` is `Module` when the receiver is a module.
