### Language and semantics

- `Kernel.proc { ... }`, `Kernel.lambda { ... }`, and `Class.new(base) { ... }` with the superclass in a variable are read.
- `k.new(...)` on a class held in a variable is read when the `initialize` of one of the classes takes a block.
- `to_proc` and `&h` are read for a hash with a default block.
- Programs that use files can pass keywords such as `String.new(capacity: 16)` and `unpack1("C", offset: 1)`.
- `x.public_send(name)` with a computed name is read in programs that add methods to `Object` or a built-in class. It stops as out of the model when `name` is one of the added methods.
- `puts a, b` shows the right value when evaluating a later argument changes an earlier one, as in `puts t, t.gmtime`.
- `xs.map(&:class)` and messages of rescued exceptions no longer show the names of helper classes. `case o when o.class` for a value of a subclass of `Array`, `Hash`, or `String` is no longer read, because it took the wrong branch.
