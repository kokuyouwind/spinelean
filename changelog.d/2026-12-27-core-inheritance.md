### Language and semantics

- Exception classes with a body: `def self.new`, `def self.exception`, `raise k, "x"` for a class held in a variable, `dup`, `exception("y")`, `freeze`, and a `to_s` that `p`, `puts`, and interpolation call.
- `rescue` with an expression: `rescue k`, `rescue *list`, `rescue M` for a module, and a constant that is defined nowhere.
- Subclasses of `Array`, `Hash`, and `String`: `super(*args)` in `[]`, parameters after a splat, destructured parameters, `to_ary`, `to_hash`, and `to_str`, `x.send(:f)`, and `instance_eval` and `instance_exec` with a block.
