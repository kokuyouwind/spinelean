### Language and semantics

- Calls such as `{ a: 1 }.map.min_by(&:first)` stop as out of model again. They used to raise a `NoMethodError` that CRuby does not raise.
