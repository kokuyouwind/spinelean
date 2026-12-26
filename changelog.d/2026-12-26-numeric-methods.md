### Language and semantics

- Counts, positions, and digits may now be a Float, a Rational, or a Complex with an exact zero imaginary part, and values past the 64-bit range raise the same errors as CRuby: `[3, 1, 2].first(1.9)`, `"ab" * 2.9`, `10.digits(-1.5)`, `5[1.9]`. A Rational whose integer part is past the 64-bit range (also as the real part of a Complex) is still outside the semantics.
- `Integer ** Rational`, `fdiv`, `coerce`, `Integer()`, `Float()`, and `rationalize` accept numbers of other classes.
- `step`, `upto`, `downto`, `Range#cover?`, `sum`, and `sort` blocks accept Rational values.
- `Float#round`, `floor`, and `ceil` with 15 or more digits are now also in the semantics in Spinel mode.

### Fixed

- `Float#floor` and `Float#ceil` with 15 or more digits returned a wrong last digit for some values.
- `Float#round` with `half:` and 15 or more digits rounded exact ties to the wrong side.
