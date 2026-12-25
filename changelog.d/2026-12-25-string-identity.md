### Language and semantics

- `str.equal?(other)` and `str.frozen?` can now be read for computed strings, including in files that never modify a string.
- Computed strings in the branches of `cond ? a : b`, `a || b`, and `a && b` can now be modified afterwards.
- In files with `# frozen_string_literal: true`, string literals are read as frozen strings: `frozen?` returns `true`, and modifying one raises `FrozenError`.
