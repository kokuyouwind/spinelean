### Language and semantics

- Calls such as `min_by { … }` without a receiver, in a class that includes `Enumerable`, no longer become a `NoMethodError` when the file also reopens `Enumerable` (the same holds for `Comparable` and `Kernel`).
- `::Kernel.proc { … }` and `::Kernel.lambda { … }` inside a class that inherits from `BasicObject` are reported as unsupported instead of being read as a `NoMethodError`.
