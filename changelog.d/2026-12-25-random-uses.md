### Language and semantics

- Uses of random numbers whose result is the same for every value are read, such as `rand(2) > 5`, `xs.shuffle.sort`, `xs.sample(3).size`, and `[x].sample`. The numbers themselves are not read, even with a seed, because CRuby and Spinel generate different sequences.
