### Added

- `super` to a method that a module or superclass names with `alias`, and `super(expr)` to a method that uses its block.
- `super` from a class's own `initialize` to an included module's `initialize`.
- `f.call(&:name)` on a `Proc` that takes a block.
- `def inspect(depth = 1)` in a module, when every parameter is optional.
- `next` on an enumerator of an `each` that returns `self.dup` for an empty receiver, and on `(1..3).map` in a file that redefines `Range#each`.
- `Set` operations with an `Enumerable` object that has no `each`. They raise the same `NoMethodError` as CRuby.
- `resume` and `transfer` on a `Fiber` that another thread created.
- A `Queue` that several threads fill, when the main thread uses only the sum, the sorted values, or the count.
- Files that add methods to `Object` and also use `File`.

### Fixed

- `transfer` from another thread to a fiber that is waiting in `Fiber.yield` now reports "attempt to transfer to a yielding fiber".
