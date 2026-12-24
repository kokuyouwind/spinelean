### Language and semantics

- Fixed the value of `yield` in the `each` of a class that includes `Enumerable`. `to_a`, `count`, `map`, and most other methods now give nil, `each_with_index`, `each_with_object`, `each_slice`, and `each_cons` give the value of your block, and `to_h` gives the Hash being built, as in CRuby. Before, an `each` that stops when the block returns a true value could stop after the first element. A program that defines a class whose `each` uses these values after an `Enumerable` class whose `each` only walks another object is outside the semantics.
