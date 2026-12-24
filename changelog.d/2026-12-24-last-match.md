### Language and semantics

- Methods that read `$~` or `$1` can now also call `String#[]`, `slice`, `slice!`, `partition`, `rpartition`, `index`, `byteindex`, `byterindex`, and `start_with?` with a Regexp, `Regexp#===`, `case`/`when` with Regexp patterns, `match` with a block, and `gsub(re).with_index`.

### Fixed

- In a method that reads `$~` or `$1`, `str[re]`, `str[re] = value`, and `str[re] += value` were read as if they left `$~` unchanged, so a later `$1` could have the value of an earlier match. These calls are now either read correctly or reported as unsupported.
