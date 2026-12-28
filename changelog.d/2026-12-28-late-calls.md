### Added

- A file that contains a call spinelean can't read now runs up to that call. If the program never reaches the call, the result is complete. `spinelean check` warns about each of these calls. Files with an unreadable `exec`, `exit!`, or `fork` are still reported as unsupported.
- `__method__`, `__callee__`, `fail`, `pp` for values that fit on one line, and calls such as `then` and `instance_variables` without a receiver.
- `allocate` on a class held in a variable, `LocalJumpError#reason` and `#exit_value`, and `H = Hash; H.new`.

### Fixed

- `clone`, `dup`, and similar calls no longer return the receiver itself when the class defines an `==` that always returns true.
- `raise(*[TypeError, "message"])` no longer mistakes the message for the cause.
- A private `hash`, `freeze`, or `frozen?` called with a receiver no longer returns a value.
- A repeated block parameter such as `|_a, _a|` now has the first value, not the last.
- spinelean now reports two forms as unsupported instead of giving a wrong result: a block in a class body that reads an outer constant before the class assigns its own, and `UncaughtThrowError.new`.
