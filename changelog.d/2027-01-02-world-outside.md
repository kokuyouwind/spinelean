### Added

- Programs that only the class-table reader can read now support `ENV`, `RUBY_ENGINE` and the other `RUBY_*` constants, and exception classes such as `NotImplementedError`, `LoadError`, and `RegexpError`.
- The class-table reader now supports the default block of a `Hash`, `new` of `Hash`, `String`, and `Array` with all their arguments, `Time.at` and `Time.utc` with integers, `Regexp.new`, `BasicObject.new`, `Rational` and `Complex` with floats and rationals, and `exception:` of `Integer` and `Float`.

### Fixed

- The class-table reader now stops as out of model when a program redefines a built-in method after it takes that method as a `Method` value. Before, the value called the new definition.
