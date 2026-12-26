### Language and semantics

- `Marshal.dump` and `Marshal.load` of objects of your own classes, Structs and Data, including shared and cyclic references, and the exceptions for broken input.
- `instance_variables` when the order of assignment depends on the run.

### Fixes

- `instance_variables` of an object made by `allocate` no longer lists the variables in the order of `initialize`.
