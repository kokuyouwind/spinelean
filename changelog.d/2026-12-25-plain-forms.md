### Language and semantics

- Top-level `define_method` (sharing the outer local variables) and `public def` are read.
- Methods and operators of built-in classes can be replaced after they have already been called, for example `class Integer; def <(o) = false; end`. `!` and `=~` can be replaced too, and `attr_reader`, `attr_writer`, and `attr_accessor` work in built-in classes.
- `[1, **h]`, `x[*i] = v`, `s[0, 1] ||= v`, `catch` without a tag, `X = Module.new`, `[A, B].each { |k| k.class_eval("...") }`, and `super` in a method with required parameters after optional ones are read.
- `*args` can be passed to methods added to built-in classes when they have required parameters.
- `def self.f(...) = super` is read when the parent's method takes a fixed number of arguments and does not use `self`.
