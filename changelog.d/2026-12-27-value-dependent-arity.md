### Fixes

- `puts` calls your own `to_ary` on one argument at a time, so output written inside `to_ary` appears in the right order.
- Calls that pass too many arguments to `last`, `digits`, or `chr` no longer raise the wrong exception when the result depends on the receiver's value. If the value isn't known from the source, the program is reported as out of the model.
- Passing a block with `&` no longer calls a `nil?` that you defined yourself.
- `each_entry` with arguments on a literal is out of the model even when your own class defines `each_entry`. Before, the semantics raised `ArgumentError`.
- A method that yields is now found when it's added in the second or a later `class Integer`, `class Float`, or `class String` body.
- `p` and `inspect` print `[...]` for an array that contains itself in a file that defines its own `inspect`.
