### Language and semantics

- `def` and `class` inside conditionals, loops, expressions, and other methods. A call runs the definition that was executed last, and raises `NoMethodError` or `NameError` when none has run yet.
- `def C.name` and `class << C` in the middle of a file, and `def obj.name` for an object of a class in the program.
- Top-level methods named like built-in ones, such as `size`, `call`, and `raise`.
- `alias` of inherited methods, of methods from an earlier opening of the class, and of attribute readers.
- `alias $new $old` at the top level.
- `rescue` and `ensure` on a class or module body.
