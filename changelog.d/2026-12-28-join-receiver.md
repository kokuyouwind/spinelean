### Fixes

- Calling `join` on a value that isn't an array no longer calls a `to_s` that you defined yourself before it raises `NoMethodError`.
