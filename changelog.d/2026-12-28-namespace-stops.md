### Added

- Nested classes in files that define `inherited`, `included`, and other hooks, and in files that call `ancestors`, `method`, `instance_method`, `warn`, or `instance_exec`.
- Constant aliases for classes, such as `Failure = ArgumentError` and `Alias = M::C`, as superclasses, in `rescue`, and as receivers.
- `class Child < self`, `class Foo < Foo` in a module, and `class C < (Base)`.
- `NameError` for a nested constant that the file never defines, and `defined?(M::C)`.
- `rescue K => e` directly in a class or module body.

### Fixed

- `"#{self}"` in a class method shows the right name when a nested class inherits the method or gets it from `extend`.
- A module function that runs before its module assigns a constant no longer raises `NameError` when an outer constant has the same name. spinelean now reports this form as unsupported.
- A bare name in a class body raises `NameError`, not `NoMethodError`, when the class defines the method with `def self.` further down.
- spinelean no longer hangs on `class E < E` when no outer class `E` exists.
