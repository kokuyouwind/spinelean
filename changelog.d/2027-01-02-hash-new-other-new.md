### Fixed

- `Hash.new(&lambda)` with a lambda that cannot take two arguments now raises `TypeError` even when the program defines `new` in an unrelated class.
