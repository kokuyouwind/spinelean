### Fixed

- `ancestors`, `superclass`, `subclasses`, and `include?` on a class no longer give a different answer from CRuby inside `END`, before the module in the argument is defined, or when the file redefines `size`, `first`, or `name` on `Array` or `Module`.
- `Kernel.puts -1` prints `-1` when a local variable has the name `puts`, `RUBY_ENGINE` is not replaced by a constant of the same name inside a class, and `Regexp.linear_time?` gives the right answer for nested lookaheads and atomic groups.
- In a reopened builtin class, a bare name that does not exist raises `NameError` instead of `NoMethodError`, and the message names the receiver as CRuby does (`main`, `nil`, `class String`).
- Files that add `to_a`, `to_ary`, `to_hash`, `coerce`, or `deconstruct` to a builtin class, or alias a builtin method that a subclass overrides, are no longer read when a builtin operation could give a different result.
- In a module method, a bare name that only some of the including classes define raises `NameError` for the others, and a lambda passed to `find` as the fallback is called without arguments in a file that also stores lambdas with different parameters.
