### Language and semantics

- The `each` of a class that includes `Enumerable` can now yield two or more values (`yield key, value`), take optional parameters that no call passes (`def each(n = 2)`, `def each(*args, &block)`, `def each(...)`), and pass `&block` on in a file that also uses lambdas. A file in which the number of yielded values would be visible in a way the rewriting cannot preserve is still reported as unreadable.
