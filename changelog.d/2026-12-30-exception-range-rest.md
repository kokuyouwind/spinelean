### Language and semantics

- `catch` and `throw` with a tag that is not a Symbol (a String, a number, `nil`, or any object), and `UncaughtThrowError#tag` and `#value`. The search uses object identity.
- `NameError#name` and `NoMethodError#name` without rewriting the call that raised the error.
- `(nil..nil)`, `Range#cover?` of any built-in value, `Range#%` of a Range in a variable, and `step` with a step that is not a number.
- `clamp` with an open Range, and `values_at` with a Range outside the array.

### Fixes

- `step` and `%` of a beginless Range now raise `ArgumentError` when the end or the step is not a number, and accept a step of 0, as in CRuby.
- `("a".."e").step(0.0)` now raises `TypeError` instead of "step can't be 0".
- A refused private call with `&v` no longer hides the `TypeError` for a `v` that is not a Proc.
- `(1..3) === x` with an instance of a subclass of `Numeric` is now out of model. It gave `false`; CRuby calls `coerce`.
