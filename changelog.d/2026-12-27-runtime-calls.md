### Language and semantics

- `send`, `__send__`, and `public_send` on built-in values work when the method name is known only at run time.
- A Proc, lambda, or Symbol of unknown origin can be passed with `&` to methods that `yield` and to more built-in methods.
- `Symbol#to_proc` works as a value, and so do Procs whose only parameter is `*args`.
- Classes can define their own `instance_exec` and `instance_eval`, and call `super` from them.

### Fixes

- Passing a lambda with `&` to an `Enumerable` method no longer gives a wrong result when the class's `each` yields zero values or two values.
- `&:size` calls your own `size` when the element is an object of your class, even if the file also uses the built-in method.
- `Set#to_set` with a block uses the block.
- `NoMethodError` messages use the name that `def self.name` returns.
