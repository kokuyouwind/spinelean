### Language and semantics

- `undef`, `undef_method`, `remove_method`, `prepend M`, `method_missing`, `respond_to_missing?`, method lists and questions such as `C.instance_methods(false)`, `x.methods - Object.instance_methods`, and `C.method_defined?(:f)`, and a class reopened after it was used. The reader rewrites these (except the reopened class) to ordinary definitions, only when the source shows that the result behaves the same. A `method_missing` becomes one `def` for each name that the file calls, so a theorem is about that `def`.
- `include M` in a class whose superclass already includes `M` no longer moves the methods of `M` in front of those of the superclass.
