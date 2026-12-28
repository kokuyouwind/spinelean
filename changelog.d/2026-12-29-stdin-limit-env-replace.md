### Fixes

- `$stdin.gets(n)` no longer leaves an empty line behind when it reads up to the end of the last character of the input, so `eof?` is `true` and the next `gets` is `nil`.
- `ENV.replace` raises the `ArgumentError` for a name with a NUL before it checks the type of the value, as CRuby does.
- A call of a lambda with both `*x` and keywords, such as `f.(*nil, 7, z: 1)`, no longer reports a different "given" count from CRuby when `f` is also passed to a method. The call is not read.
- `super` in a module that one class includes and another extends calls the right method when class methods of the same name also use `super`.
- A method that is private in the superclass raises `NoMethodError` until a reopened subclass defines its own public version. Before, the superclass's method was called.
- `printf` on an object that is neither an `IO` nor a `StringIO` reports `private method 'printf' called`, not `print`.
- A bare name that only an unrelated class has defined so far raises `NameError`, not `NoMethodError`.
- Programs that pass the `name` of a nested class through another call into `equal?` are no longer read. They gave `false` instead of `true`.
- `to_h`, `select`, and similar methods of a `Hash` with a block such as `{ |k, *r| … }` could lose the value when the receiver was not known from the source. They now stop as out of the model.
