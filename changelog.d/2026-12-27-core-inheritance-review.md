### Fixed

- Exception classes with a body no longer give a different result from CRuby for methods in `class << self`, messages that contain a newline, a frozen exception raised in a `rescue`, `raise new("x")` inside the class, and a `to_s` that reads a value changed after the exception was created. A value that may change after it was given to an exception is out of model.
- `instance_eval` and `instance_exec` on a subclass of `Array`, `Hash`, or `String` no longer call the wrong method when a top-level method has the same name, and `instance_exec` evaluates its arguments when the block takes none.
- `super(*x)` in the `initialize` of such a subclass accepts a value that is not an array, and `puts` and `[*x]` no longer call a `to_ary` defined in a subclass of `String` or a `to_a` defined in a subclass of `Array`.
