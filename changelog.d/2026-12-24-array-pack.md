### Language and semantics

- `Array#pack`, and `String#unpack` with 8-byte integer and floating-point formats. The reader inserts a definition in Ruby that follows CRuby's `pack.c`. Pointers (`p`, `P`) and NaN are out of model.
- Classes and modules that define their own `===`. `case`/`when`, `case`/`in`, `any?(p)`, `all?(p)`, `none?(p)`, `one?(p)`, `grep(p)`, and `grep_v(p)` call it.
- Names that the program computes: `Object.const_get(name)`, `instance_variable_get`, `instance_variable_set`, `instance_variable_defined?`, `xs.inject(op)`, and `o.respond_to?(m, include_all)`. A name that the source cannot decide is out of model.
- Symbols whose name is not an identifier, such as `:+` and `:@value`.
- `default(k)`, `values_at`, `dig`, and `gsub(pattern, hash)` on a Hash with a default block, and `Set.new(xs) { |x| … }`.
