### Language and semantics

- Blocks passed to built-in methods that ignore them, such as `xs.first { … }`, and `x.send(:m) { … }` with a literal name.
- `slice_before` and `slice_after` with a block, a pattern, or `&:sym`, `Enumerator.produce`, and `x&.chunk_while { … }`.
- `kind.new(…) { … }` and `kind.f { … }` when the class is a value, and `Class.new(Parent) { … }`.
- Blocks for `fetch` with a default, `then`, `tap`, `merge` with several arguments, `Range#%`, `product`, and `C.class_eval { … }` whose body does not use `self`.
