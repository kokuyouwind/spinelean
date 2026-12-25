### Language and semantics

- Classes that define `to_int`, `to_str`, or `to_hash`. Built-in methods call them on their arguments, in the same order and with the same `TypeError` messages as CRuby: `xs[slot]`, `"a" + label`, `h.merge(options)`, `Integer(x)`, `"%d" % x`, `**options`, and others.
