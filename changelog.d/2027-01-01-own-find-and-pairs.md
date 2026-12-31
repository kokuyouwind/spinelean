### Fixed

- `[x].include?(y)`, `member?` and `index` now call the `==` of a subclass of a built-in class when the program also redefines `include?`, `member?` or `index`.
- `find`, `detect`, `map` and `collect` on an enumerator from `Struct#each_pair` now stop as unsupported when the program passes a lambda with two required parameters. Before, they raised an `ArgumentError`.
- `Time.name` and `time.class` no longer print `Time::v` in a program that also has a class inside a module.
- An object now uses the `inspect` of an included module until the program reopens its class and defines `inspect`. Before, the output was `#<L>`, or a call with arguments raised an `ArgumentError`.
