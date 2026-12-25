### Language and semantics

- A call without a receiver to a method that only subclasses define (`class Shape; def show = area; end`).
- A call without a receiver to a name that nothing defines raises `NameError` or `NoMethodError` with the message of CRuby. `spinelean check` warns about
  each such name with its line number, and still exits with 0.
