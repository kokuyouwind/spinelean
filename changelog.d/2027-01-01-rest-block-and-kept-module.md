### Fixed

- A block or `proc` that takes only `*x` no longer overwrites an outer variable named `x`.
- Calling `new` on a constant that holds a module, such as `K = [M].first`, no longer creates an object. Such programs now stop as unsupported instead.
