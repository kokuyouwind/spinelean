### Language and semantics

- `sort`, `sort!`, `min`, `max`, `minmax`, and `<=>` on arrays call the `<=>` of your own classes, or the block, in the order the implementation uses. Output, exceptions, and `break` inside a comparison are kept. Spinel mode follows Spinel's merge sort. CRuby mode covers up to two elements, and longer arrays when the result does not depend on the order of the calls, because CRuby uses the C library's `qsort_r`.
- `inspect`, `to_s`, and string interpolation of an array or a hash call the `inspect` of your own classes. `Enumerator#inspect` is also covered.
- Objects of a class without `hash` can be hash keys and set elements, compared by identity. `dig` calls your own `dig`, and `"text" <=> object` calls `to_str` or `<=>` on the object.
- More argument forms are covered: `with_index(nil)`, `chomp(nil)`, `byteslice` with a range, `raise C, nil`, and a block given to a `String` method that ignores it.

### Fixes

- `Enumerable#sum` of `Float` values now uses the same error correction as `Array#sum`, as in CRuby and Spinel.
