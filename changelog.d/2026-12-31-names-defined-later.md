### Fixed

- A name in a method no longer refers to a nested class that the program defines later when an outer class has the same name. Such programs are now rejected.
- A program is now rejected when a constant in a class body has the same name as a class (`class A; M = Z; end`) and the program uses that name as a class in a body, as in `M.new`, `rescue M` or `M::K`. The name of a built-in class in a constant path (`Float::INFINITY`) can still be read. Before, these used the outer class.
- `xs.index(v)` no longer runs as `xs[v]` in a file that also uses `xs[i]` and reads `$~` or `$1`.
- A class that uses `undef` on a name that is also a top-level method is now rejected, unless the `undef` has no effect on the program and can be removed. Before, the `NoMethodError` message said `private method`.
- A block given to a method that the program adds to a built-in class (`class String; def run(a) = yield(a); end`) no longer receives its value wrapped in an array.
