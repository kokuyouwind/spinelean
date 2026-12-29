### Fixes

- `%f` with fewer than 300 decimal places accepts a subnormal `Float` such as `5.0e-324` in every format string. Before, some programs stopped as out of the model.
- An empty `syswrite`, `write_nonblock`, or `write("", "")` no longer moves the read position of a `File` opened to append, or pads the file with NUL bytes.
- Reading only what has arrived on a TCP socket, such as `recv_nonblock` after several small writes, stops as out of the model when Linux may still hold back a part of the data. Before, all of it was returned.
- `o.each_with_index(x, &b)` and `each_entry` with a `nil` block stop as out of the model instead of raising `ArgumentError`. CRuby returns an `Enumerator`.
- `o.update(*xs)` and `o.merge!(*xs)` on an object with its own `update` or `merge!` pass all arguments in one call, also in a program where a class defines `to_hash`.
- `puts` of an array that contains itself prints `[...]` in a program that replaces `$stdout`.
