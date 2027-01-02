### Fixed

- In a program that redefines `Range#each`, `min` and `max` of a parenthesized array literal, such as `([x, y]).max`, now call a user-defined `<=>` in the same order as CRuby.
