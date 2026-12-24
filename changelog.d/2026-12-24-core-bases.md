### Language and semantics

- Classes that inherit `Range`, `Numeric` or `BasicObject` can now be read. Inherited methods such as `Numeric#abs` use the subclass's own operators.
- Classes that inherit `Array`, `Hash` or `String` can redefine names that built-in methods call, such as `==`, `to_s` and `each`. If a built-in method would call the new definition in a way that spinelean does not model, the run stops as outside the semantics.

### Fixes

- A file that asks `defined?(object.name)` about a private or protected method is no longer rewritten to one where the answer is always `"method"`; it is reported as unreadable.
