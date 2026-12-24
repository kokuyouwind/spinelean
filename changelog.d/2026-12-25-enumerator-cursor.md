### Language and semantics

- `next`, `peek`, `rewind`, `feed`, `next_values`, `peek_values`, and `StopIteration#result` of an `Enumerator.new` whose block prints, assigns outer variables, or raises. Each call continues from where the block stopped, instead of making the file unreadable.
- `Enumerator.new` with `begin`/`rescue`/`ensure` in its block, with a size argument, and with `y.yield` whose value is used.
- `y.yield` with zero, two, or more values, read by blocks such as `{ |a| ... }`, `{ |*r| ... }`, `{ |a, *r| ... }`, and `&:name`.
- `array.zip(e)` for an `Enumerator.new`.

### Fixed

- An `Enumerator.new` whose block matches a regular expression no longer hides `$1` and `$~` from the code outside the block. Such a file is now reported as unreadable.
