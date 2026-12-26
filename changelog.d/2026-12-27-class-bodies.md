### Language and semantics

- Constants of a class held in a value: `k::X`, `self.class::X`, `k.const_get(:X)` and `defined?(k::X)`.
- Reading a constant that is defined nowhere, such as `Nope` or `class C < Nope`, raises `NameError`, as in CRuby.
- Constants assigned inside a statement of a class or module body: `A, B = f`, `p(A = 1)` and `A ||= 1`.
- `include Enumerable` in a class without `each`, and `include Comparable` in a class without `<=>`.
- `undef` of `===`, `dup` and `clone`.
