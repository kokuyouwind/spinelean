### Language and semantics

- More of `Method` and `UnboundMethod`: a method name known only at run time (`o.method(name)`), operators and `x=`, methods with keyword parameters, methods from an included module or an `alias`, `==` / `eql?` / `hash`, `>>` and `<<`, and `is_a?(Method)`.
- `arity`, `parameters`, `owner`, `inspect`, `unbind`, and `bind` for built-in methods, and the `NameError`, `TypeError`, and `NoMethodError` that CRuby raises for an unknown name or a receiver of the wrong class.
- `inspect` of a method defined in the file and `source_location` still stop as out of model, because they show a file position.
