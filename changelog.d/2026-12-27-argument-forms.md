### Language and semantics

- `f(**h)`, `K.new(**h)` and `send(:f, **h)` when the method takes no keywords. An empty `h` passes nothing, and any other `h` becomes the last argument.
- Default values that use `rescue`, `raise`, `yield`, a block or an instance variable assignment, such as `def f(a, b = (Integer(a) rescue 0))`.
- Blocks with `|*r|` or optional parameters when the source doesn't show whether the receiver is an `Array` or a `Hash`.
- `K.new(b: 1, a: 2)` for a `Data` class whose members are in a different order.
- Lambdas called with `*x` and other arguments.

### Fixes

- `f(a: 1, b: 2, a: 3)` passes the keywords in the same order as CRuby (`b`, then `a`).
- `f(*a, a.pop, k: 1)` is now outside the model. CRuby reads `a` after `a.pop` in some spellings of this call, and spinelean gave a different value.
