### Language and semantics

- Exception classes with a body: `initialize`, instance variables, `attr_reader`, ordinary methods, `message`, and `to_s`. `e.cause` works with them. `backtrace`, `full_message`, and copying such an exception are still not supported.
- Classes that define `to_ary`, wherever a built-in converts the object to an array: `[1] + w`, `concat`, `zip`, `flatten`, `join`, `a, b = w`, `puts w`, and others.
- Redefinitions of `==` on built-in classes (`class Integer; def ==(o) = …; end`), including `!=`. Files that also use `case`, `include?`, or another built-in that compares values internally are still not supported.
