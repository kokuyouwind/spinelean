### Language and semantics

- Programs that redefine or undefine `Range#each`. `map`, `to_a`, `sum`, and the other methods that call `each` follow the definition in effect.
- More forms in reopened built-in classes: instance variables, `super` that reaches an Enumerable method, a method that is defined more than once, and calls with the wrong number of arguments.
- `Range.new(a, b)` and `Range.new(a, b, true)`.
- `send(name)` when a local variable holds the name and every value that it can have is a literal in the source.
