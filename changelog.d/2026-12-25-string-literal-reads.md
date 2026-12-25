### Language and semantics

- String literals can now be modified (`s = "abc"; s << "d"`) and tested with `frozen?` and `equal?`. The semantics follows each implementation: literals are mutable in CRuby and frozen in Spinel.
