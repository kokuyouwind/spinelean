### Language and semantics

- More keyword arguments of built-in methods are read, including `**h`, unknown keywords and computed values: `encode(undef:, invalid:, replace:)`, `clone(freeze:)`, `unpack(offset:)`, `String.new`, `Hash.new`, `detailed_message(highlight:)`, `Proc#parameters(lambda:)` and others.
- A built-in method called with the wrong number of arguments raises the same `ArgumentError` as CRuby when the call is inside a `rescue`, or when no built-in class accepts that number.
