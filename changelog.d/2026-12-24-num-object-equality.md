### Language and semantics

- Fixed `==` and `!=` between an Integer or a Float and a Rational or a Complex. `[2 ** -1].count(0.5)`, `[Rational(1, 2)] == [0.5]`, `include?`, `delete`, `assoc`, `Hash#value?`, and other methods that compare with `==` now compare by value, as in CRuby. A program with `2 ** -1` can now use the Rational in `+`, `<`, and other operators. When the exponent is a variable, these operators on the Rational are outside the semantics. Before, they raised an exception that CRuby does not raise.
