### Added

- Keyword arguments passed to a method of a class that is defined after the call, and an anonymous `**` passed to `send` and to built-in methods.
- `curry` with keyword arguments and with a count that is not a literal.
- `ArgumentError` for a wrong number of arguments to `Hash.new`, `Array.new`, `String.new`, `Set.new`, `StringIO.new`, and the functions of `Math`.
- `NoMethodError` for a call with keyword arguments or a splat to a method that does not exist.
- `Struct` classes with `keyword_init: true` that the program prints, `keyword_init?`, and String keys for their members.

### Fixed

- `f(@i, **{ k: (@i = 9) })` now passes the value that `@i` had before the `**` operand ran.
- Printing an array that contains a `keyword_init: true` class now shows `(keyword_init: true)`.
- `line[/(\d+)/]` now sets `$1` in a program that also redefines `[]` in a subclass of `Array` or another built-in class.
