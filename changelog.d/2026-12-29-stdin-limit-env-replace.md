### Fixes

- `$stdin.gets(n)` no longer leaves an empty line behind when it reads up to the end of the last character of the input, so `eof?` is `true` and the next `gets` is `nil`.
- `ENV.replace` raises the `ArgumentError` for a name with a NUL before it checks the type of the value, as CRuby does.
- A call of a lambda with both `*x` and keywords, such as `f.(*nil, 7, z: 1)`, no longer reports a different "given" count from CRuby when `f` is also passed to a method. The call is not read.
