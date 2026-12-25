### Fixes

- `format` and `sprintf` now raise `TypeError` when the first argument is not a String. Before, they called `%` on that value.
- `$~` and `$1` are now correct after `s[re]` and `re === s` in files that use `default_proc=` or `Method` values. Before, they kept the previous match.
