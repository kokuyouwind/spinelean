### Language and semantics

- Calling a method that does not exist now raises `NoMethodError` in the semantics for objects of your own classes, `Struct` and `Data` objects, class values, `Enumerator`, `Regexp`, exceptions, and more. Names that CRuby defines but the semantics does not know still stop as out of the model.
- `respond_to?` now answers for class values, `Struct`, `Enumerator`, `Regexp`, `Proc`, exceptions, and classes that include `Comparable` or `Enumerable`.
- `===` and `<=>` that your class inherits from `Object`, nested `send`, and `5 =~ /x/` are now in the semantics.

### Fixed

- Calling a top-level method with an explicit Integer, Float, or String receiver now reports `private method 'm' called for ...`, as CRuby does.
