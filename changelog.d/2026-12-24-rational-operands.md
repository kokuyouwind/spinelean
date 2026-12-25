### Language and semantics

- `Rational` arithmetic, comparison, and rounding now work in Spinel mode whenever the reduced denominator and the absolute value of the reduced numerator are less than 2**63. The limit was 2**31 before.
- `Rational#div`, `divmod`, `%`, `remainder`, and `fdiv` now take a Float, and `Math` functions take a Rational.
- `Rational#===` and `Complex#===` now work in `case`.
- A Rational with an operand that is not a number now raises the same TypeError as CRuby. `Rational()` and `Complex()` do the same for values they cannot convert.
- `Complex` can now have infinite or NaN parts. You can print, add, subtract, and negate such values, and call `abs`, `finite?`, and `infinite?`. Multiplying two of them, `/`, `**`, and `arg` are still outside the model.
- `defined?(@x)` now works in methods of a frozen object.
- `Thread::Queue#pop(true)` on a closed, empty queue now raises ThreadError. It returned nil before.
- Calling a method that the class does not have, such as `update` with a block on a frozen array, now raises NoMethodError. It raised FrozenError before.
- `(-Float::INFINITY).rationalize` now raises FloatDomainError with the message `Infinity`, as CRuby does.
- Calling a method that a built-in value does not have with a block, such as `nil.each { }`, now raises NoMethodError. It was outside the model before.
- Methods of an immutable String now accept a mutable String as an argument, such as `"abc".include?(s)` after `s << "b"`.
- `Integer(x, base)` now raises RangeError when the base does not fit in a C int, as CRuby does.
