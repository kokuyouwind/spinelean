### Language and semantics

- Symbols that are not in identifier form, such as `:+`, `:@v`, and `:"a b"`, are now supported, including their `inspect`.
- Binary strings with non-ASCII bytes can now be used as Hash keys.
- `String#%` with an array literal or a variable that holds one, `minmax` with a block, and `size` on the enumerators of `combination`, `permutation`, and `cycle` are now supported.
- A class can now be mentioned in code that may run before its definition; it raises `NameError` there, as in CRuby.

### Fixes

- Interpolating an ASCII-only binary string now gives a binary string, as in CRuby.
- `sum` no longer returns the value of a `break` that CRuby never reaches because an earlier block value cannot be added. It is now out of model.
- `size` on the enumerators of `repeated_permutation` and `repeated_combination` no longer returns the length of the array.
- `x.is_a?(C)` and `when C` now raise `NameError` when `C` is not defined yet; they used to be false.
