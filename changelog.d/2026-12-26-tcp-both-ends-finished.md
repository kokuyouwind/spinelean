### Language and semantics

- On a TCP socket whose two ends have both finished writing, `peeraddr`, `remote_address`, `getpeername` and `shutdown` raise `Errno::ENOTCONN` as in CRuby. They used to answer as if the socket were still connected.
- `send` after `close_write` raises `Errno::EPIPE` instead of `IOError`.
