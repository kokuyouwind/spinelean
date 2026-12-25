### Language and semantics

- `&x` where `x` is a Symbol, a Method or a Hash held in a variable, `&:sym` passed on to a block that receives two values (`select` on a Hash, `inject`), and `&b` whose receiver may be a class of the program or a built-in class. A value that cannot become a Proc raises `TypeError`.

### Fixes

- A block written after `super(...)` now sees the block parameter and the other local variables of the method around it when the parent method takes `&blk`. The semantics used to read them as `nil`.
