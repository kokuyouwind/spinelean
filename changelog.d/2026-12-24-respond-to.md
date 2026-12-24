### Language and semantics

- `respond_to?` with a second argument, on classes and modules, in programs with `private` methods, and with your own `respond_to?` or `respond_to_missing?`.
- The value and the arguments of `super` in `initialize`, and `super` at the top level (a `NoMethodError`).
- `x.class` for values made by `Object.new`, and `x.instance_of?(Object)`.
- `instance_variable_get`, `instance_variable_set`, and `instance_variable_defined?` on a class or a module.
- Modules that are both included and marked with `module_function`.
