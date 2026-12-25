### Language and semantics

- `defined?` is read for constants, methods, variables, and `yield`, not only for instance variables. `Object.const_defined?(:X)` is read too.
- `eval` with a fixed string literal, `Proc.new(&b)`, `proc(&b)`, `def C.f` in the body of `class C`, flip-flop conditions (`if a..b`), regular expressions with the `o` flag, `Thread::Mutex`, and `set_trace_func` with an empty block are read.

### Fixed

- Calling a private method with an explicit receiver and a block returned a value. The program is now rejected as unreadable, as it already was without a block.
- `module C` after `class C` reopened the class. It now raises `TypeError`, as CRuby does.
- `A::C = 1` on a constant `A` that is not a class or module was read as a definition. The program is now rejected as unreadable.
