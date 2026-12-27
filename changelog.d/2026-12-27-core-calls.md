### Language and semantics

- `RUBY_ENGINE`, `RUBY_VERSION`, and the other constants that describe the running Ruby. Their values come from outside (`ruby` of `ProgramInput`), so a theorem can cover every implementation.
- `ancestors`, `subclasses`, `included_modules`, and `include?` on classes and modules.
- A module that is both mixed into a class and used as a value, such as `traits.select { |t| t === x }`.
- Functions called on built-in classes and modules: `Kernel.puts`, `Array[*xs]`, `Integer.sqrt`, `Complex.polar`, `Regexp.linear_time?`, `Encoding.find`, `Warning[]`, `Array.try_convert`, and others.
- Reopening a class through another name (`A = Foo; class A`), and class methods called with `send`.
