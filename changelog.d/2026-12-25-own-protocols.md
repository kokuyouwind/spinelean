### Language and semantics

- Classes that decide their own conversions and copies: `def self.to_hash`, `self.to_str`, and `self.to_int`; a `clone` that takes `freeze:`; and classes whose `method_missing` forwards every call, operators included, to the value they hold. A forwarder that a built-in method would ask for a conversion stops as out of model.

### Fixes

- `h.update(o)` and `h.replace(o)` no longer raise too early when `o.to_hash` freezes `h`. They stop as out of model.
