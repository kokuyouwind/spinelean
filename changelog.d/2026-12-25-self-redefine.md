### Language and semantics

- Class methods that redefine themselves with `define_singleton_method` on the first call to keep the result.
- `Proc#dup` and `Proc#clone` in a program that also asks `equal?` of procs.
- `merge`, `merge!` and `update` with a block of several lines when a class in the file defines the same name.
