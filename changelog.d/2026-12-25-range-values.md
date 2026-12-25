### Language and semantics

- Ranges whose ends are not numbers or plain strings: objects with `<=>` (and `succ`), symbols, `Time`, mutable strings, and `nil..nil`. This covers `cover?`, `include?`, `===` and `case`, `each` and the Enumerable methods, `first`, `last`, `min`, `max`, `step`, `overlap?`, `==`, `inspect`, and `clamp` with such a range.
