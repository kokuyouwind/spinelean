### Added

- `super` inside `==` added to `Integer` or `String`.
- `x += v`, `a[i] += v` and `o.f += v` in a file that redefines an operator of a core class.
- `send(name)` with a computed name in a file that has a subclass of a core class.
- `include` and `def self.=~` in the body of a reopened core class.
- `to_a(*args)` on a subclass of `Array`, and `String.new(*args)` when `String` has its own `initialize`.
- `instance_methods`, `method_defined?` and similar questions in a file with a conditional `def` or a `define_method` inside a method, when the question is about an unaffected class.
- `def to_proc(*)`, and a `to_proc` that only raises.
- `begin … ensure … end` around `def` in a class body, when the `ensure` part is only a value.

### Fixed

- `"a" == x` and `["a"].include?(x)` now ask `x == "a"` when `x` has both `to_str` and its own `==`, as in CRuby.
- `x == x` is now true for a `Comparable` object that has a conversion method such as `to_str`, even when `<=>` does not return 0.
- `f(*list, &x)` now stops as out of model when `x.to_proc` can change `list`. Before, the call could receive the old elements.
- `raise e, message` with an exception held in a variable no longer raises `NameError` when another exception class is defined later in the file.
- Keywords given to a `Proc` made from a `Symbol` now stop as out of model in a file that defines its own `call`. Before, the method received a `Hash`.
- A file that uses `it` and compares a string with a local variable no longer stops the reader with an internal error.
