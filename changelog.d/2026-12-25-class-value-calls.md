### Language and semantics

- When a class is held in a variable, you can now pass a block to its class methods and to `new`, and call `k[...]` and `k.members`. The class is looked up when the program runs, so it does not have to be visible in the source.
- `Array.new`, `Hash.new`, and `String.new` accept arguments when the class is held in a variable.
- Fixed: a block passed to `chunk`, `chunk_while`, or `slice_when` read outer variables as `nil` when a class in the same file defined a method with that name.
