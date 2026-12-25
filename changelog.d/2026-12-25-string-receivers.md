### Language and semantics

- Strings returned by `to_s`, `inspect`, `[]`, `slice`, `delete` and `reverse` can be modified even when the class of the receiver is only known at run time.
- `Lazy#size` and `Lazy#zip` with arrays are supported.

### Fixed

- `"abc".frozen?` is now true in the Spinel mode, as it is in Spinel.
