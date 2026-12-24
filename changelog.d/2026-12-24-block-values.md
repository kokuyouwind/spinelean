### Language and semantics

- `xs.map(&k)` where `k` is a Symbol, a Hash, or `nil` known only at run time, in addition to a Proc.
- Passing `&k` to `fetch`, `delete`, `zip`, `to_h`, `fill`, `gsub`, `tap`, `then`, `Hash#merge`, and other built-in methods, to built-in methods that ignore the block, and to methods that call it with `yield`.
- A block written at a call such as `v.each { … }` when a class in the file defines `each(&blk)`, even if `v` can also be a built-in value.
