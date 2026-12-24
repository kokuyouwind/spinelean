### Language and semantics

- `protected`, `public`, `private def f`, `private :f`, `private attr_reader :f`, and `private_class_method :f`. The reader removes the marks and turns each call that Ruby refuses into an expression that raises the same `NoMethodError`, only when the source shows which classes hide the method.
