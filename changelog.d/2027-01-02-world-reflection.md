### Added

- The class-table reader now supports lists of methods (`methods`, `public_methods`, `instance_methods` and similar) where the order does not affect the result, `parameters` of methods that the program defines, `private_constant`, `freeze` of classes and modules, `defined?(K::X)`, and `method` of an object that has `respond_to_missing?`.

### Fixed

- In the class-table reader, `instance_method` and `method_defined?` of a class's singleton class no longer find the instance methods of that class.
- The class-table reader now stops as out of model when a list of names with two or more elements comes from `send` or a `Method` value and the order can affect the result. CRuby does not define the order of such a list.
- In the class-table reader, a call to `module_function` from outside the module now raises `NoMethodError`.
