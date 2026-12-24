### Language and semantics

- `def f.g` in a reopened class, where `f` is not `self`, is now rejected. The reader skipped the definition without a message.
- A file that uses one name for both a class and a module is now rejected with a message instead of an internal error.
- A string literal that is not valid UTF-8 no longer stops the reader with an internal error in a file that calls `allocate` or `instance_variable_get`.
- Fixed calls to a method that a class defines and that the file also adds to `Object`. If the file reopened the class later, calls before that point ran the `Object` method.
