### Language and semantics

- Fixed `method_missing` after a bare `private`, or written as `private def method_missing`. The reader made the generated methods private, so each call raised NoMethodError.
- Fixed `puts e`, `"#{e}"`, and `e.to_s`, which called `message` on a variable that only shared its name with a `rescue => e` variable. This happened in files that use `Object.new` or nested classes.
- A Struct that is reopened to include a module with constants no longer stops the reader with an internal error. The same is true for `return x` inside a lambda in a file that uses `Enumerator`.
- These forms gave a wrong result and are now rejected or reported as out of the model: undefining a method twice, reopening a class with a different superclass, reopening a subclass of `Array`, `Hash`, or `String` after its first definition, `class A < A`, and `to_enum` on a method that keeps its block as a Proc.
