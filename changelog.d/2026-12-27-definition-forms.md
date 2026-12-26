### Language and semantics

- `o.x += 1` when the class defines `x=` with `def`. The value of the expression is the sum, not the value that `x=` returns.
- Methods whose names start with a capital letter, such as `def Integer(x)`.
- A call without a receiver to a method that only an unrelated class defines raises `NameError` or `NoMethodError`, as in CRuby.
- A top-level `def` with the name of a built-in method, such as `def size(v)`, in a file that also uses the name as a Symbol.
