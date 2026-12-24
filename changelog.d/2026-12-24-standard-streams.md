### Language and semantics

- `$stdout`, `STDOUT`, `$stderr`, and `STDERR` can be used as values (passed to methods, stored, compared), and `$stdout` and `$stderr` can be reassigned to a `StringIO` or to an object with a `write` method. `warn`, `putc`, and `display` are read, and so are `$/`, `$,`, and `$;` when the program does not assign them. Theorems say nothing about what is written to standard error, because the semantics' result does not contain it.
