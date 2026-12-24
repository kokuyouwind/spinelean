### Language and semantics

- Threads connected by a `Queue`, when one thread pushes and closes it and one thread takes values with a blocking `pop`, and arrays or Hashes that only one thread fills. `size`, `empty?`, and `closed?` can be used after every thread is awaited.
