### Fixes

- Integers that do not fit in 64 bits now raise `RangeError` when used as an index, count, or length, as in Ruby. For example, `[1, 2, 3][2**70]` used to return `nil`.
- Huge counts and widths now behave as in Ruby at the 64-bit boundary, such as `"x".ljust(2**63 - 1)` (`ArgumentError`). Results that may not fit in memory, such as `1 << 2**62`, are reported as outside the semantics instead of crashing.

### Breaking changes

- Some lemmas now need the premise that a count or width fits in 64 bits, or is at most 2^30. Number literals are discharged automatically.
