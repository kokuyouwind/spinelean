### Language and semantics

- Classes that inherit `Array`, `Hash`, or `String` may define `initialize`, instance variables, `attr_reader`, and `def self.make`.
- `super` in a module method, in a class function, and in a block, `super` that passes or inherits a block, and `super` without arguments in a method with optional, rest, or keyword parameters. The reader computes the ancestors from the file and rewrites `super` to a direct call of the next method. When there is no next method, the call raises NoMethodError.
