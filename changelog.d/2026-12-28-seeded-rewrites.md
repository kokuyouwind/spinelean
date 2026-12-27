### Fixes

- Calling `join` on a value that isn't an array no longer calls a `to_s` that you defined yourself before it raises `NoMethodError`.
- In a file that defines `to_ary`, a block with two parameters no longer loses the second value when an enumerator yields two values at once. Such programs are now reported as out of the model.
- In a file that defines its own `===`, `any?(pattern)`, `all?`, `none?`, and `one?` no longer drop the second value of enumerators such as `each_with_index`.
- `super` now calls the method of an included module before the method of the superclass when both define it.
