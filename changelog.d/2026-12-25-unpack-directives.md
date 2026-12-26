### Language and semantics

- `String#unpack` and `unpack1` with every directive but pointers, on Strings with non-ASCII bytes, with `offset:`, and with a format that is not a literal. Integers of 2**63 or more are read exactly.
- `Array#pack` of Floats of 2**63 or more into integer directives.
