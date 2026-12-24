### Fixes

- `Name.new(args)` on a class that is not defined yet now raises `NameError` before the arguments run, with the same message as Ruby.
- Assigning to a very large array index, such as `a[2**62] = 1`, no longer crashes the semantics. An index outside 64 bits raises `RangeError`, and other huge indexes are reported as outside the semantics.
