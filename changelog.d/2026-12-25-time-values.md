### Language and semantics

- `Time` values that the program text determines are read: `strftime`, UTC offsets (`Time.new(2024, 2, 29, 0, 0, 0, "+09:00")`, `in:`, `getlocal`), fractional seconds, and `Time.new`, `Time.iso8601`, and `Time.parse` with a full date, time, and offset. A program stops as out of the semantics where it reads a value that depends on the time zone of the machine. `Time.now` is not read.
