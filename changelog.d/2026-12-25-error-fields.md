### Language and semantics

- `receiver` of `NameError`, `NoMethodError`, `KeyError`, and `FrozenError`, `NoMethodError#args`, and `KeyError#key`, including after the exception is raised again.
- Calls to a method that an object of your own class, `Struct`, or `Data` does not have now raise `NoMethodError` instead of stopping as out of the model.
