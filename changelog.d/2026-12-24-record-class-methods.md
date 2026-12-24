### Language and semantics

- Class methods in the block of `Struct.new` and `Data.define` (`def self.f` and `class << self`), and `C.members`.
- `def obj.name` for an object held by a constant and for `Object.new`.
- `self` at the top level (`main`).
- `undef` of `==`, `eql?`, `hash`, `to_s`, `inspect`, and `<=>` in a class of the program.
