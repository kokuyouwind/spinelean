### Fixed

- A lambda passed to `min_by`, `select`, `find`, `sort_by` and similar methods of an `Enumerable` class whose `each` yields two values no longer raises an `ArgumentError` when an unrelated class defines a method with the same name.
- A block with a splat or optional parameters no longer receives the wrong values from `select.each`, `reject.map` and similar chains on a `Hash` when the program defines a method with the same name. These programs now stop as unsupported.
- `remove_method` now also cancels an earlier `undef` of the same method in the same class, so a call reaches the superclass method. Before, it raised a `NoMethodError`.
- `each_slice` and `each_cons` on an `Enumerable` object that defines `method_missing` no longer raise a `NoMethodError` for `size` when the program calls `size` on another object.
- A method of an exception class that keeps its own state no longer raises a `NoMethodError` when the program also adds an instance variable to `Hash`, `Array` or `String`.
- A `break` in the block of `Hash.new` now raises a `LocalJumpError` that `rescue` can catch when another class defines `self.new`. Before, the program stopped.
