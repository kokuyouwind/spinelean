### Language and semantics

- `at_exit { ... }` and `END { ... }` are read. The blocks run in reverse order when the program ends, also when it ends with an exception.
