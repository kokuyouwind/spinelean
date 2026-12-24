### Language and semantics

- An `Enumerator::Lazy` can be stored in a variable, passed to a method, and extended with more stages before it is forced.
- `object_id` is read when it is used to tell whether two values are the same object: comparing two ids, or using them as Hash keys. Using an id as a number or printing it stops as out of model.
- `instance_variables`, `redo`, `loop` without a block, `bytesplice`, `undump`, `Range.new`, `Hash(x)`, `chain` followed by `to_a`, `each_grapheme_cluster` without a block, `Comparable === x`, rational literals such as `1.5r`, and the exception classes `ScriptError`, `NotImplementedError`, `LoadError`, `SecurityError`, and `RegexpError` are read.

### Fixed

- `String#clamp` returned a copy, so a change made through its result was lost and `equal?` answered `false`. It now returns the receiver or the bound itself, as CRuby does.
