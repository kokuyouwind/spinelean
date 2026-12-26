### Language and semantics

- Blocks passed to `new` on a class held in a variable, to module methods and class methods with a `&b` parameter, and through `super`.
- Procs, lambdas and blocks that take a block, such as `lambda { |x, &b| b.call(x) }`, and calls such as `f.call(1) { |v| v + 1 }`.
- `Array.new(n, &b)`, `Array.new(n, v) { … }`, `Hash.new(&b)`, `proc(&b)`, `loop(&b)`, and `String#scrub` and `scrub!` with a block.
- `yield` and `block_given?` in a method that assigns to its `&b` parameter.
- Default values that are procs, such as `def f(n, g = -> { n += 1 })`.
