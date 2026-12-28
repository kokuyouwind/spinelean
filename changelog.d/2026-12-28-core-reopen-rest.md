### Added

- Modules prepended to built-in classes: `String.prepend(M)`, `prepend M` in a reopened class, and `Array.prepend(Module.new { … })`, with `super`.
- Built-in classes changed from an `included` hook, and `define_method` over a literal list of names in a built-in class.
- `!=`, `===` and `case` on a `MatchData` whose `==` or `===` the program redefines.
- A redefined exception `message` that also runs for an uncaught exception, when it only builds a string from the exception.
- `instance_variable_get`, `instance_variable_set`, `instance_variables` and `defined?(@x)` on Arrays, Hashes and Strings with instance variables.
- An `inspect` that returns a value other than a String, a private built-in operator, and `to_enum` in more methods of reopened classes.

### Fixed

- `Time.now(**h)` and `Math.sqrt(x, **h)` raised `ArgumentError` when the file defines a method with the same name that takes keywords.
- The argument count in the `ArgumentError` message of a class function with `&block` called as `f(0, **h)` with an empty `h`.
- `for` over an object whose class (or another class in the file) defines `each(&block)`: the block was `nil`.
- `Comparable` and `Enumerable` methods of a class that is reopened later, when `<=>` or `each` comes from its superclass.
- `$1` after `s[regexp]` in a file whose own class defines `[]`: such programs are no longer read.
- `respond_to?` on an object whose class includes a module that its superclass already includes.
- A subclass of `Time` whose `initialize` does not call `super`, and a `Data` class given String keys or reopened with an `initialize` after its first use, no longer give a wrong value. They are now out of the semantics or unread.
