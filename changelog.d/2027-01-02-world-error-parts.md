### Added

- Programs that only the class-table reader can read now support `name`, `receiver`, `args`, and `key` of `NameError`, `NoMethodError`, `KeyError`, and `FrozenError`, including exceptions that the program creates with these values.
- The class-table reader now supports `include`, `private`, `public`, and `define_method` at the top level, and `bind_call`, `super_method`, and `original_name` of methods. It can also call a `Method` that was taken from a built-in method.

### Fixed

- The class-table reader now gives the same result as CRuby for `super` in a module method that is bound to an object of a class that does not include the module, for a protected method whose visibility a subclass changed, and for `K::X` when a module that `Object` includes has the constant `X`.
