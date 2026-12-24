### Language and semantics

- Assignment methods of a class (`def self.x=(v)`, also through inheritance, `extend`, and a class held in a variable).
- `!`, `!=`, and `=~` defined in a class, and `[]`, `<`, and similar operators on a class held in a variable.
- `sum`, `inject(:+)`, `sort`, `min`, and `max` in programs that define `+`, `<`, or `>`.

### Fixed

- `[x].include?(x)` and `[x] == [x]` no longer call a user-defined `==` when both sides are the same object.
