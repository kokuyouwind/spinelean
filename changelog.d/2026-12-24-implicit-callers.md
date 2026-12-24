### Language and semantics

- Redefinitions of built-in methods that built-ins may call internally (`class Array; def size = …; end`, `each`, `<`, and others), when no operation in the file calls the method internally. A table measured on CRuby (`harness/implicit_callers.rb`) decides this. The reader also reads a redefined `to_s` with interpolation, `puts`, `print`, `join`, and `String(x)`, and a redefined `to_proc` with `&x`. `inspect`, `==`, `<=>`, and `initialize` are still not supported there.
- A class that defines `to_s` is now read even when nothing else in the file needs rewriting.
- `class ::Integer` and `class ::C` written inside a module now open the top-level class. The rewriting used to drop the leading `::`.
