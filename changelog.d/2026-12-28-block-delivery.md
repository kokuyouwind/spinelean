### Fixes

- Lambdas passed with `&` to `select`, `find`, `group_by`, `min_by`, `sort_by`, `zip`, and similar methods receive packed values the way CRuby passes them.
- `Struct#to_h` with a block passes the member name and the value as two arguments.
- `each_slice` and `each_cons` reuse the array they pass to a block that has no required parameter, as CRuby does.
- `b.lambda?` raises `NoMethodError` when no block was given, and `Hash.new(&lambda)` raises `TypeError` when the lambda cannot take two arguments.
- A Proc made from a Symbol passes keyword arguments on to the method.
- `method_missing` receives operators from `x += 1`, `inject(:+)`, `=~`, and values that a block destructures.
- Calling a missing method with `&x` raises `TypeError` first when `x` cannot become a Proc.
- `sum` with a block stops at the first value it cannot add, also for hashes and for a Float initial value.
- `+s` returns `s` itself in files that start with `# frozen_string_literal: false`.
- A class that includes `Enumerable` and defines its own `select(&b)` or `map(&b)` receives the Proc passed with `&` instead of `nil`.
