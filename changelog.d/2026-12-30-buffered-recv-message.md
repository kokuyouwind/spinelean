### Fixes

- `recv_nonblock` and `recvfrom_nonblock` on a socket with buffered data raise `IOError` with the message `recvfrom for buffered IO`, as in CRuby.
