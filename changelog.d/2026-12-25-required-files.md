### Language and semantics

- Programs split into files with top-level `require_relative` are read as one program. Error messages name the file and line. Programs whose files would interact when joined, for example through top-level local variables with the same name, are not read.
- `if __FILE__ == $0` is read.
