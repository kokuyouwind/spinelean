### Language and semantics

- `File`, `Dir`, and `IO.pipe`, for files, directories, and pipes that the program itself creates: opening, reading, writing, seeking, deleting, renaming, listing, `Dir.mktmpdir`, and path methods such as `File.join`, `File.basename`, and `File.expand_path` with a base. Theorems assume that writes succeed and that no other program touches the same files. A program whose result depends on files that existed before it started, such as `File.exist?` on a file it did not create, stops as outside the semantics.
- `SystemCallError` and common `Errno` exceptions, with `errno` and messages.
