### Language and semantics

- A program can define a top-level `def self.run`, and a class can call a `run` that only its subclasses define. The reader took both for a helper of its own named `run`.
- In Spinel mode, a `Float` seed outside the 64-bit range (`Random.new(1e300)`) is now out of the semantics. It always raised `RangeError`, but Spinel raises only when it cannot type the seed at compile time.
