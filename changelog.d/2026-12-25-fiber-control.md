### Language and semantics

- `Fiber.current`, `Fiber[:key]`, `Fiber[:key] = v`, `Fiber#storage`, `Fiber#blocking?`, `Fiber.blocking?`, `Fiber.blocking { ... }`, and the `blocking:` and `storage:` options of `Fiber.new`.
- `Fiber#transfer`, `Fiber#raise`, and `Fiber#kill`, with the `FiberError` messages of CRuby.
- `Fiber.new(&blk)`, `Fiber.yield(*xs)`, and `Fiber.yield` in a method that the Fiber's body calls on `self`. A `Fiber.yield` in any other place stops as out of the semantics when it runs, instead of making the whole file unreadable.
- Fibers inside a `Thread` whose result does not depend on the order of switches.
