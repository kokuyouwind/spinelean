### Added

- `instance_variable_get`, `instance_variable_set`, `instance_variable_defined?`, and `instance_variables` on String, Array, Hash, and Struct values.
- Instance variable names computed from a value, such as `instance_variable_set("@#{key}", value)`.
- `klass.new(a: 1)` when `klass` is a variable that holds a Struct or Data class.
- `String.new(s, encoding:, capacity:)`, `Hash.new(capacity:)`, `strip(chars)`, `sub!`, `gsub!`, `transform_keys`, and `pack` with arguments that convert with `to_str`, `to_int`, or `to_hash`.
- `list.pack(format, buffer: b)` in a file that also defines its own `pack`.
- `object.send(:name=, **options)`.
- A class method with `&block` called without a block on a receiver whose class is not known.
- Error messages that name a built-in class in a file that also defines a subclass of a built-in class.

### Fixed

- `Integer(x)` no longer returns from the enclosing method when `x.to_int` calls a proc that uses `return`. This form now stops as unsupported.
- `pack("M", buffer: b)` and `pack("m", buffer: b)` no longer show control characters in `b` as `\u0000`. This form now stops as unsupported.
- A value of a String subclass that becomes a Hash key through `to_h`, `Hash[...]`, `transform_keys`, or `invert` is no longer read as a plain String. This form now stops as unsupported.
- `count`, `delete`, and `squeeze` with two or more arguments that convert with `to_str` now check each range before they convert the next argument.
- `"text".sum(x)` no longer raises `TypeError` when `x` defines `to_int`. This form now stops as unsupported.
- `String.new` now reports an unknown encoding name before a wrong `capacity`.
