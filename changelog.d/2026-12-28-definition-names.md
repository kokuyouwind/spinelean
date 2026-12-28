### Added

- `Data` classes that define their own `initialize`, including keyword defaults, and `with` on those classes.
- Operators that an `alias` or `alias_method` defines, and `send` with a computed name in a file that defines operators.
- `alias new build` in `class << self`, and factory methods that call `allocate` and then `send(:initialize, …)`.
- `public :name` and a bare `public` at the top level.
- `initialize` and `respond_to_missing?` inside a condition, and `p(def name; end)`.

### Fixed

- A subclass whose `initialize` calls `super` without arguments no longer raises `ArgumentError` when the parent's `initialize` takes keywords.
- In a file that rescues `NoMethodError`, a `Struct` or `Data` class that is reopened with `class` keeps its member methods.
- `Math.log(x)` no longer raises `TypeError` in a file where a class defines its own `log` with keyword arguments.
- An unnamed `Struct` prints without a made-up class name in a file that also has a class inside a module.
