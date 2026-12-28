### Fixes

- `super(n, value)` in the `initialize` of an `Array` subclass keeps `value` when the class is also created with a block. `super(n, value) { … }` can be read too.
- `IO#read(n)` after a buffered read now reads ahead as CRuby does, so a later `sysread` raises `IOError`, and a later `rewind` of a pipe no longer returns data that CRuby has dropped.
