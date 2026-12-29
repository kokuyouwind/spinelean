### Fixes

- `%f` with fewer than 300 decimal places accepts a subnormal `Float` such as `5.0e-324` in every format string. Before, some programs stopped as out of the model.
