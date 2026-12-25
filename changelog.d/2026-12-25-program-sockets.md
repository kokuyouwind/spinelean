### Language and semantics

- `require "socket"`: `TCPServer`, `TCPSocket`, `UDPSocket`, `UNIXSocket`, `UNIXServer`, `Socket`, `Addrinfo`, and `IO.select`, for sockets that connect to each other inside the same program. Theorems assume that loopback connections succeed and that no other program connects. A program that prints the number of a free port, or that would wait for data forever, stops as outside the semantics.
