### Language and semantics

- `Struct.new` and `Data.define` are read outside a top-level constant, for example `k = Struct.new(:a)` or `def f = Struct.new(:a).new(1)`. Inside methods and blocks, they are read only when the program cannot observe that each run creates a new class.
- Member lists such as `Struct.new(*KEYS)` and `Struct.new(*DEFAULTS.keys)` are read when the program text determines them.

### Fixes

- `name` of an anonymous class with a `name` reader is `nil`.
- `puts` with an array of Struct values prints each value as Ruby does when the Struct is read as a class.
