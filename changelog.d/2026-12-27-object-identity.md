### Language and semantics

- `equal?` and `frozen?` are now decided for strings returned by built-in methods (`Symbol#name`, `Module#name`, `true.to_s`, `MatchData#[]`, `Hash#keys`, and others), for frozen strings that the implementation shares (`-str`, `"text".freeze`), and for exceptions.
- `==`, `include?`, `index`, `delete`, `assoc`, `key`, and similar methods call your own `==` on objects inside arrays, hashes, and structs, in the order the implementation uses.
- `Method#==` compares the receivers by identity. `frozen?` is covered for procs, methods, enumerators, and exceptions. `String#encoding` is covered for ASCII-only strings in Spinel mode.

### Fixes

- `Set#|`, `&`, `-`, `^`, `merge`, `subtract`, `intersect?`, and `disjoint?` accept objects that include `Enumerable`, hashes, and structs. Before, the semantics raised `ArgumentError`.
