### Language and semantics

- `str.split(nil)`, `str.split(" ", limit)`, `str.lines("")`, `str.each_line("")`, blockless `each_byte`, `each_codepoint`, and `each_grapheme_cluster` followed by a method such as `sum` or `map`, `str.gsub!("a") { … }`, and `str.gsub("a", "[\\&]")` can now be read.
- Strings built by `join`, `"%d" % n`, `a + b`, `str[0, 2]`, or a `map` block can now be modified afterwards.
- Methods that read `$1` inside a `gsub` block can now also call `str.split(/re/)` and `str.sub("a", "b")`.
