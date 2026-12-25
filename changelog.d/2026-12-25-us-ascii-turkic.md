### Fixes

- `upcase(:turkic)` and its relatives leave ASCII-only symbols alone, as CRuby does. A string that may be US-ASCII is out of the model when the option would change it.
- `lstrip` and `strip` with a character set raise `ArgumentError` when the text left starts with a broken UTF-8 byte.
- `Rational#round` with `half:` raises `TypeError` when the digit count is not an Integer.
- `Float#ceil`, `floor`, `round`, and `truncate` with a Float digit count return the exact Integer in Spinel mode, even beyond 64 bits.
- `Marshal.load` reads any sign byte other than `-` as positive in a large Integer.
- `Integer($stdout)` returns the file number in CRuby mode and raises `TypeError` in Spinel mode.
