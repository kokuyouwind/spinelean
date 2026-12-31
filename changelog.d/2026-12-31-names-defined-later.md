### Fixed

- A name in a method no longer refers to a nested class that the program defines later when an outer class has the same name. Such programs are now rejected.
- A constant in a class body that has the same name as a class (`class A; M = Z; end`) is now rejected. Before, `M.new`, `rescue M` and `M::K` used the outer class.
