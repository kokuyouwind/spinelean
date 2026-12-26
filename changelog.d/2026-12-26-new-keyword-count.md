### Language and semantics

- `String.new(*xs, capacity: n)` and `Hash.new(*xs, capacity: n)` with too many arguments no longer count the keyword in the "given" of the `ArgumentError` message, as in CRuby.
