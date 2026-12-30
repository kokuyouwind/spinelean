### Fixes

- `instance_variable_get` and `instance_variables` work again in a program whose `Struct` is read as an ordinary class. Before, some of these programs stopped as out of the model.
- `recv_nonblock` and `recvfrom_nonblock` on a socket with buffered data raise `IOError` with the message `recvfrom for buffered IO`, as in CRuby.
