### Language and semantics

- `bin/spinelean run` now runs many programs that it could not read, or that stopped outside the semantics, because of how they use classes: visibility changes, `super` through modules, `method_missing`, `define_method`, nested constants, singleton classes, and `Struct` or `Data` features. It retries such programs with a second reader that keeps classes, methods, and constants in a table. The output says when this reader was used. You cannot write theorems about these programs with `bin/spinelean add` yet.
