### Language and semantics

- Modules can be used as values, for example `store = Json; store.load(s)` or `xs.grep(Comparable)`. This covers `Comparable`, `Enumerable`, `Kernel`, and modules of the program that are never included, extended or prepended.

### Fixes

- `raise k, "message"` raises `TypeError` when `k` holds a class that is not an exception class. The semantics could raise `ArgumentError` instead.
