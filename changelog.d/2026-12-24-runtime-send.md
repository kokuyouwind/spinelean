### Language and semantics

- `o.send(m, …)`, `__send__`, and `public_send` with a method name known only at run time, for built-in values, operators, `x=`, blocks, and top-level methods. The names come from the Symbols and strings in the file and from the methods that match an interpolated name such as `"on_#{x}"`. A name that is not among them stops as out of model.
- `Symbol#to_proc` on a value, such as `k.to_proc.call(x)`.
