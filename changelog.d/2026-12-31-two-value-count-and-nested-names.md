### Fixed

- Passing `&b` to `count`, `filter_map`, `any?`, `uniq` and similar methods of an Enumerator that yields two values (`{ a: 1 }.select`, `to_enum`, `Enumerator.new`) no longer gives `nil` for the second value.
- `C::V` now finds the same `C` as CRuby when several classes or modules share a name, for example inside a nested `class ::D` or `class A::B`, or when a superclass defines `C`.
- `(1.5..5).reverse_each.size` reports the same `TypeError` as CRuby in a file that also uses `Fiber`. The `size` of `each` and `reverse_each` of a range such as `nil..nil` or `1r..3` no longer returns `nil` where CRuby raises.
- `receiver` of an exception no longer calls the `<=>` of a class that includes `Comparable`.
