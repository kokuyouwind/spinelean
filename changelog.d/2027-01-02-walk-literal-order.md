### Fixed

- In a program that redefines `Range#each`, `min` and `max` of a parenthesized array literal, such as `([x, y]).max`, now call a user-defined `<=>` in the same order as CRuby.
- In a program that redefines `Range#each`, methods such as `to_a` and `map` now use the redefined `each` when the range comes from a constant in a module (`M::R`) or from a method such as `to_a` that the program defines.
