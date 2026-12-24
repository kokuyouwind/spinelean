### Language and semantics

- Keyword arguments whose callee the source does not decide, for example when two classes define the same method with different keywords, or when `send` makes the call. Errors for the wrong number of arguments and for missing or unknown keywords have the same message as in CRuby.
- `K.new(**h)` and `x.with(**h)` for a `Data` class, and String keys.
- A `&b` parameter of a class or module function that shares its name with an instance method, and `C.f(&x)` where `x` can be a value that is not a Proc.
- `Array#pack` with `buffer:`.
