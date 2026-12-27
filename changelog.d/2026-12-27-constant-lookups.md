### Language and semantics

- `const_get` and `const_defined?` on nested classes and modules, with inherited and included constants, a `false` second argument, and names such as `"A::B"`.
- `const_defined?` on a class held in a variable.
- `public_send(:x=, v)` with a setter.

### Fixed

- The name of a module or a built-in class used as a value was read as an unset constant when a class in the same file had a constant with the same name.
