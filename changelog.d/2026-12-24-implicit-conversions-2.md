### Language and semantics

- Classes that define `coerce`: `3 * money`, `1 < money`, and the other arithmetic, bitwise, and comparison operators of Integer, Float, Rational, and Complex. Files that pass such an object to `sum`, `step`, or another built-in that calls `coerce` internally are still not supported.
- Redefinitions of `<=>` on built-in classes and on `Object`, and modules that define `<=>`.
- Classes that define `to_proc`, used as `&obj` or `obj.to_proc`.
- Modules that define `inspect`, for objects of the classes that include them.

### Fixes

- A reopened built-in method whose `super` ran before the method it calls was defined could be read as a call to a different definition. Such files are now rejected.
