### Language and semantics

- `require` is read where its value is used, under a condition, with a name computed at run time, and for a file that does not exist (`LoadError`).
- `require "date"` is read for programs that use `Date` with whole days: constructors, arithmetic, `>>`, comparison, ranges, `strftime`, and `parse` of numeric formats. `DateTime`, `Date.today`, and fractional days are not read.
- `[*"a".."e"]`, `[*xs.each_slice(2)]`, `Hash[*xs]`, `attr_reader(*NAMES)`, and `singleton_class.attr_accessor(...)` are read.
