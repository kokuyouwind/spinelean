### Fixes

- A call such as `m(1, 2, 3, *[])` that passes too many arguments before the splat is now reported as outside the semantics. Before, the `ArgumentError` message could show a different count from CRuby.
