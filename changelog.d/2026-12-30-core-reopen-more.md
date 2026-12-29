### Added

- Redefined unary operators (`-@`, `+@`, `~`) on built-in classes.
- One module included in several unrelated built-in classes, with `super`.
- `respond_to?(:"acts_like_#{kind}?")`, `send("#{name}")` and similar computed names in a file that reopens a built-in class. The run stops as unsupported if the name turns out to be a redefined one.
- `instance_eval` and `instance_exec` on the program's own objects in a file that reopens a built-in class.
- A top-level method with the same name as a method added to a built-in class.
- `respond_to?`, `instance_variables`, `methods`, `singleton_methods`, and `new` redefined on `Object` or a built-in class, when no built-in method depends on the answer.
- `attr_accessor :name` on a subclass of a built-in class, and keyword arguments passed to an `initialize` that takes a Hash.
- `public` in a reopened built-in class, and `private` for a method that a module such as `Comparable` received.

### Fixed

- A method added to `Object` no longer hides the method of the same name that `Data` values already have.
- `self.puts(x)` and other private `Kernel` methods called on `self` in a method of a reopened built-in class no longer raise `NoMethodError`. This form is now unread.
- A name such as `base` that a later top-level `def` defines raises `NameError`, not `NoMethodError`, also in a file that calls `dup` on a proc.
