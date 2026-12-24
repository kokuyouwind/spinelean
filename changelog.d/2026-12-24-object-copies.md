### Language and semantics

- `dup` and `clone` for objects of your own classes, `Struct`, and `Data`, including `clone(freeze: …)`, `x&.dup`, and `xs.map(&:dup)`.
- Your own `initialize_copy`, `initialize_dup`, and `initialize_clone`, with `super`, and your own `dup` and `clone`.
- `dup` of `nil`, `true`, `false`, and numbers whose type is known only at run time.
