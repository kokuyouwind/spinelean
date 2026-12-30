### Added

- `File` in a program with threads, when the program waits for each thread as soon as it starts it.
- Methods that a program adds to `Thread`, `Fiber`, `BasicSocket`, and `IO::Buffer`.
- `Fiber.yield` inside a `catch` block that no `throw` targets.
- `Errno` classes as values, such as `raise make(Errno::ENOENT)`, and `Errno::ENOENT::Errno`.
- `to_enum(:times)` and similar calls inside a reopened core class.
- `next` on one enumerator beside enumerators of other methods that print or define something.
- `Dir.chdir(dir, &block)`, a class with its own `open` method, and `public_send(:name) { ... }`.
- A class named `Socket` or `Monitor` inside another module or class.

### Fixed

- `raise Errno::ENOENT, true` now reports "true", as CRuby does.
- A string with a process ID or a temporary directory name that a block returns no longer prints an internal marker character. The program stops as unsupported.
