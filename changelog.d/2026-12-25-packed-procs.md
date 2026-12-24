### Language and semantics

- Procs with optional parameters, `*rest`, or `&blk` that are stored in arrays, hashes, or instance variables, so that the call sites are not known.
- Keyword arguments passed to a `Method` value (`m = method(:f); m.call(1, k: 2)`).
- `class_eval`, `module_eval`, and `class_exec` with a block or with a string written in the source, including `class_eval "def #{name} ..."` in an `each` over a literal list.
- Longer bodies of the hooks `included`, `extended`, `prepended`, `inherited`, `append_features`, `extend_object`, and `prepend_features`.
- Classes that `extend Enumerable`.
