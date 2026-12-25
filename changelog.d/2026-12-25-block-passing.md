### Language and semantics

- `return` and `break` of a proc in a file that rescues `LocalJumpError`, including a proc that outlives the method that made it.
- A value that is not a Proc passed with `&` raises `TypeError` with the message of CRuby.
- A block given to `tap`, `then`, `size`, `chunk_while` and similar methods when a class in the file defines the same name with `&blk`.
- `Symbol#to_proc` of a name built at run time, and `Method#to_proc` of a method with optional arguments.
- `Hash#min`, `Hash#max`, `Hash#minmax` and `Hash#inject` with a block passed with `&`.

### Fixed

- `{ a: 1 }.map(&f)` where `f` is a lambda with two parameters passes the key and the value separately, as CRuby does.
