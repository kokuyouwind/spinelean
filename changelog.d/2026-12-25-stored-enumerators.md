### Language and semantics

- Enumerators kept in a variable, passed to a method, or made by a nil `&b`: the blockless `map`, `select`, `each_pair`, `transform_values`, and similar methods of `Hash`; `map!`, `select!`, `bsearch`, and `sort_by!` of `Array`; and `each_slice`, `each_cons`, and `each_with_index` of classes that include `Enumerable`. `with_index`, `each_with_index`, `next`, `peek`, `size`, and `to_a` work on them.
- `lazy` on such an enumerator.
