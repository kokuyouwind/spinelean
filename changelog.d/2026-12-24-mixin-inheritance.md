### Language and semantics

- Classes that include `Enumerable` or `Comparable` can now be inherited, and a class with a superclass can include them. Inherited methods use the subclass's own `each` or `<=>`.
- `collection.map(&:name)` and similar calls are now read for objects of classes that include `Enumerable`, when `each` yields one value at a time.

### Fixes

- A file that defines `<`, `<=`, `>`, `>=` or `==` in a module or superclass of a class that includes `Comparable` is no longer rewritten to call that definition instead of the one from `Comparable`; it is reported as unreadable.
