### Fixed

- Exception classes with a body no longer give a different result from CRuby for methods in `class << self`, messages that contain a newline, a frozen exception raised in a `rescue`, `raise new("x")` inside the class, and a `to_s` that reads a value changed after the exception was created. A file that may change a value after it was given to an exception is not read.
- `instance_eval` and `instance_exec` on a subclass of `Array`, `Hash`, or `String` no longer call the wrong method when a top-level method has the same name, and `instance_exec` evaluates its arguments when the block takes none.
- `super(*x)` in the `initialize` of such a subclass accepts a value that is not an array, and `puts` and `[*x]` no longer call its own `to_ary` or `to_a`.
