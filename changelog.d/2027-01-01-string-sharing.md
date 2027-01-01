### Language and semantics

- Programs that mutate strings now track the identity of nearly every string they create, including strings that pass through arrays, arguments, and exceptions. Programs with very large loops keep the old behavior.
- Mutable strings as exception messages, `format` arguments, `join` separators, range ends, and frozen patterns of `gsub` and `scan` with a block.
- Identity of the strings returned by `partition`, `rpartition`, `slice!`, `uniq!`, and `union`.
- `split` with a block on byte strings.
- `freeze` and `frozen?` on a Proc, Method, Mutex, or class, and `Proc#dup`.
- RangeError from `<<` and `concat` with an integer that is not a character.

### Fixes

- `4294967294.chr("UTF-8")` and `4294967295.chr("UTF-8")` now raise `invalid codepoint 0xFFFFFFFE in UTF-8`, as in CRuby.
- `append_as_bytes` of non-ASCII bytes on a string that may be US-ASCII, such as `3.to_s`, is now out of model for CRuby. The resulting encoding was wrong.
