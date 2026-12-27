### Language and semantics

- `x.is_a?(k)`, `x.kind_of?(k)`, and `x.instance_of?(k)` with a class held in a variable, and `x.is_a?(Class)`.
- Classes that define their own `self.name`, `self.to_s`, or `self.inspect`: `puts`, `p`, interpolation, `join`, and `map(&:to_s)` use them.
- `k.method_defined?(n)`, `k.instance_methods(false)`, and similar questions to a class held in a variable.
- `instance_variable_get`, `instance_variable_defined?`, and `instance_variables` with a computed name or an arbitrary receiver.
- `defined?(@x)` in a class method, `defined?(super)`, comparisons of `object_id`, `self.class.const_get(name)`, and `source_location` of a proc.

### Fixed

- `instance_variables` missed a variable that only `attr_reader` names and `instance_variable_set` fills under a computed name.
- `defined?` answered `nil` for methods that come from `Comparable` or `Enumerable`, and did not run the block of a receiver such as `xs.map { … }`.
- Method lists asked in `END { … }`, in `lazy.map { … }`, or in the middle of a class body were those of another moment.
- In files with nested classes, `p a, b` showed `a` as it was before `b` changed it, for example `p h, h["x"]` with a default block or `p xs, f.()`.
- In files with nested classes, `k.to_s`, `k.name`, `xs.join`, and `$stdout.puts k` could print the internal name of a class (`M__sr_C`).
- `const_get(:K)` in a method of `C` ignored subclasses written as `class D < Object.const_get(:C)`.
- A public method inherited from a superclass raised `NoMethodError` when it was called before a reopened class body made its own version private.
- `x.dup` raised `NoMethodError` when it ran before the program opened a built-in class to add instance variables.
