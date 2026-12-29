### Added

- `K[i] ||= v`, `K[i] &&= v`, and `K[i] += v` where a class or module defines `[]` and `[]=` as its own methods.
- `a, b = v` in a file that defines `to_ary` on `String`, when no other expression converts a value to an array.
- `private_class_method :new` on a built-in class such as `Array`.
- Methods added to `Object` in a file that has a class with `method_missing`.
- `instance_exec` on a `BasicObject` subclass, when the block does not use `self`.
- More files that reopen a built-in class, define operators, or ask `method_defined?`. The reader no longer stops on names and definitions that cannot affect the result.

### Fixed

- `self.f(x)` inside a class, where `f` is a top-level method, no longer raises `NoMethodError`.
- When a file redefines `to_s` or `inspect` on `Integer` or `Float`, numbers inside a `Rational`, `Complex`, `Range`, or exception are no longer printed with the original method. Such programs are now reported as unsupported.
- Calling a top-level method from a class before its `def` runs raises `NameError` again when the file also contains the string `"*"` or an unrelated symbol with the same name.
- `o.instance_exec(1, 2) { |a, b| ... }` passes both values in a file that has a class with `method_missing` or `to_ary`.
