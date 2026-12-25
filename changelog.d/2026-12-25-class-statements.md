### Language and semantics

- Class variables (`@@x`) are read in general: shared between a class and its subclasses or includers, `||=`, `&&=`, multiple assignment, `defined?(@@x)`, `class_variable_get`, `class_variable_set`, and `class_variable_defined?`. Reading one before it has a value raises `NameError`.
- `class` and `def` inside expressions, loops, and other class bodies are read in more places, including `break` and `next` that leave a class body.
- `"#@x"` and `"#$x"` in strings, `def self.const_missing`, `binding` together with `eval` of a fixed string, `"a".frozen?` in files with `# frozen_string_literal: true`, `print $~`, `Object::X ||= v`, and `alias` or `undef` with an interpolated symbol are read.
- Opening `class C` on a module, or with a different superclass, inside a `rescue` raises `TypeError`, as in CRuby.

### Fixed

- `return` in a top-level proc ended the program quietly in a file that also uses lambdas, where CRuby can raise `LocalJumpError`. The program is now rejected as unreadable.
