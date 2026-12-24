### Language and semantics

- `initialize` that uses `self`, calls a method of its own object, or creates a proc, and `equal?` between objects of a user-defined class.
- `deconstruct_keys` on Struct and Data, and `**rest` in a hash pattern on such objects.
- `Rational()` and `Complex()` with a String or a Float.
