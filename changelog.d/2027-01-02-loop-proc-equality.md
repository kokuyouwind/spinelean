### Fixed

- Two procs that a `while` or `until` loop, a `retry`, or a `redo` creates from the same `proc { }` in the same call are now equal with `==` and `eql?` in the CRuby mode, as in CRuby. They stay different in the Spinel mode, as in Spinel.
- `clamp` with a Hash as the lower bound now raises `ArgumentError` with the message that CRuby gives, not `TypeError`.
