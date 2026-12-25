### Language and semantics

- Classes that inherit from `Time` are read (`class Deadline < Time`), including overridden methods with `super`, their own `initialize`, instance variables, and copies. `Time` can also be passed as a value (`[Time, Deadline].map { |k| k.at(0) }`), and `class Time` can add class methods that call `at`, `now`, or `utc`.

### Fixed

- A method added to `Object` no longer hides the method of the same name that a class gets from `Comparable` or `Enumerable`.
- `Hash#sum` skips a pair that its block deletes before reaching it, also in a file that defines a class with `+`.
