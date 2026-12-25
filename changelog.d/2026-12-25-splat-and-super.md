### Language and semantics

- `[*x]`, `a, b = *x` and `o.x, o.y = *x` in programs where a class defines `to_a`.
- `super` inside a method named like a built-in one (`method`, `class`, `p`), also when the method is in a module.
- Built-in classes reopened inside a condition (`class String … end if c`), and conditional methods in a subclass of `String`, `Array` or `Hash`.
- `to_enum(:m)` inside a reopened built-in class.
- Exception classes with an empty body below an exception class that has methods of its own.

### Fixes

- `format` with a first argument that is not a String raises the same `TypeError` message as CRuby.
- `o.f(a, b, *xs)` with a wrong number of arguments no longer claims an `ArgumentError` message that differs from CRuby 4.0.4, which counts the arguments twice there. The program is outside the semantics instead.
