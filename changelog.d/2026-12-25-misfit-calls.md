### Language and semantics

- Calling a method that only a reopened core class has on another value raises `NoMethodError` with the message of CRuby.
- `o.set(*xs)` and `Hash.new(*xs)` with a wrong number of elements raise `ArgumentError`.
- `&blk` passed to a class method, and to a method of a class that includes `Enumerable`.
- `round(half:)`, `step(by:, to:)`, `lines(chomp:)` and `each_line(chomp:)` when a class in the file defines the same name with keywords.
- `lines("")` of a string with carriage returns, and an empty separator known only at run time.
- `KeyError#key` for `Hash#fetch_values` and `ENV.fetch`.

### Fixed

- A program that defines a method both at the top level and in a reopened core class, and rescues errors, is no longer read. The message of its `NoMethodError` differed from CRuby.
