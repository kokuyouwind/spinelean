### Language and semantics

- `inject` and `reduce` now take a method name in every form: a literal such as `:gcd`, a value known only at run time such as `inject(op)`, and a splat such as `reduce(*args)`.
- `find`, `find_index`, `index`, `rindex`, `take_while`, `drop_while`, `sort_by`, `group_by`, `minmax_by`, `partition`, and `collect_concat` without a block now return an Enumerator that you can run with `each` or `with_index`.
- `each_slice`, `each_cons`, `each_with_index`, `reverse_each`, `map`, `select`, and similar methods without a block now also work on objects of your own classes that include Enumerable.
