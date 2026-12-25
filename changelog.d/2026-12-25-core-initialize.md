### Language and semantics

- Programs that replace `initialize` of `Array`, `Hash`, `String`, or `Range` with `prepend` or by reopening the class. `new` calls the `initialize` in effect, and `super` reaches the next one or the built-in one.
