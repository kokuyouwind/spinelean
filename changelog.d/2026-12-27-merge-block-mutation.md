### Language and semantics

- The block of `Hash#merge`, `merge!`, and `update` can change the receiver and the argument hashes. These methods also accept keys whose class defines `hash` and `eql?` without side effects.
- `clear`, `shift`, `compact!`, `select!`, `update`, `replace`, and `rehash` are covered while an `each` of the same hash is running.

### Fixes

- Adding a new key to the receiver in the block of `Hash#update` raises `RuntimeError`. Before, the semantics returned a value.
- `Hash#transform_keys!` removes the current key even when its block freezes the receiver.
- A block call on a reopened `String`, `Integer`, or `Float` no longer raises `NoMethodError` when another class defines a method of the same name with a `&block` parameter.
- `Hash#update` reads the updated contents when a later argument is the receiver itself, as in `h.update({ a: 2 }, h)`.
- `Hash#select!` and similar methods follow each implementation when their block freezes the receiver.
