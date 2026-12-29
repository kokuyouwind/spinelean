### Fixes

- `%f` with fewer than 300 decimal places accepts a subnormal `Float` such as `5.0e-324` in every format string. Before, some programs stopped as out of the model.
- An empty `syswrite`, `write_nonblock`, or `write("", "")` no longer moves the read position of a `File` opened to append, or pads the file with NUL bytes.
