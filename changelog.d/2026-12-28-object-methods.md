### Features

- Programs can use the default `to_s` and `inspect` of their own objects as values. The address is an external input, so theorems hold for every address.
- Objects of user classes, structs, and data classes answer `eql?`, `===`, `<=>`, `is_a?`, `values_at`, and other methods that they inherit from `Object`, `Struct`, and `Data`.
- Classes that include `Enumerable` answer `cycle`, `grep`, `grep_v`, and `to_set`.
- `instance_variables_to_inspect` selects the variables that `inspect` shows.

### Fixes

- A call to a missing method by its bare name raises `NameError`.
- `NoMethodError` messages say `private method` when the program defines a top-level method with the same name.
- `puts` with several arguments converts and writes them one at a time, so output from a redefined `inspect` appears in the right order.
- Checks that the reader adds no longer call a redefined `Kernel#is_a?`.
- `m.name.equal?(M.name)` is true when `m` holds the module `M`.
- `p` on a copy made with `dup` no longer shows instance variables that were never assigned.
- `each_slice` and similar methods redefined with `super` stop as out of model when they are called without a block and repeat their output. They used to print it once.
