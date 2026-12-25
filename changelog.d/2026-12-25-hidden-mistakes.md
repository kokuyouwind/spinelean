### Fixed

- `p Object.new` and `p o` for an object with singleton methods no longer print the name of an internal class.
- `p x` as the last statement of a `rescue` or `if` branch returned `nil` instead of `x`.
- A method of your own with the name of a builtin method (`is_a?`, `nil?`, `include?`, `synchronize`, `sum`, `with`, `puts`, or an `alias` to such a name) was treated as the builtin one in some programs.
- A top-level method called from a method of a reopened builtin class called other top-level methods where CRuby calls the builtin method of `self`. Such programs are now rejected as unreadable.
- Arguments are evaluated once and in order in `f(e).receiver`, `nil.bind(f(1))`, and `puts a, b` with a `to_s` that prints.
- `h.sum(0) { … }` sees the changes that the block makes to `h`, and `[a, b].min` compares objects of a `Numeric` subclass in the same order as CRuby.
- `extend` of a module that defines the same method twice uses the second definition.
- Reading a class or a constant before its definition raises `NameError` in more programs, with the name that CRuby shows (`uninitialized constant Holder::X`).
