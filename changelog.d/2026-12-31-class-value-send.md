### Language and semantics

- Calls on a class held in a variable: `k.send(:name)`, inherited class methods, `k.include?(M)`, `k.superclass`, `k.new`, and `k < A` when one side is a class constant.
- Calling `initialize` again on a finished object, directly from its own methods or with `send`.
- `send` of `==`, `eql?`, `===`, `<=>`, `is_a?`, `instance_of?`, `dup`, `clone`, `to_s`, `inspect`, and top-level methods on an object of a user class.
- `dup` and `clone` with `initialize_copy`, `initialize_dup`, or `initialize_clone` when the name is known only at run time.
- A `Struct` member named `p`, and `@x` inside `5.instance_exec { ... }`.

### Fixes

- `ks.map(&:make)` now runs an inherited class method with the class it was called on as `self`. It used the parent class.
- `"abc".ljust(4, "hé")` is now out of model. CRuby marks the result as not ASCII-only even though only `h` was added, so it is a different Hash key.
- `H.new { ... }` with a constant assigned from a class (`H = Hash`) no longer loses the block. It is out of model when the class is built in.
- `(1..2).each_cons(3)` with a redefined `Range#each` now yields nothing, as in CRuby.
- `x.to_enum(:each_slice, 2)` no longer raises NameError when an `Enumerable` class is defined later in the file.
- `o.initialize_copy`, `o.initialize_dup`, `o.initialize_clone`, and `o.respond_to_missing?` are now out of model with an explicit receiver. CRuby raises NoMethodError because these methods are always private.
