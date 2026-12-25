### Language and semantics

- Programs whose result can depend on random numbers are read: `rand`, `srand`, `Random.new`, `Random#rand`, `Random#bytes`, `Array#shuffle`, `Array#shuffle!`, and `Array#sample`. The random numbers are made from a list of integers that is an input of the program (`ProgramInput.random`), so a theorem can cover every value. A seed does not fix the values, because CRuby and Spinel use different generators, but the same seed gives the same values for the same sequence of requests.
