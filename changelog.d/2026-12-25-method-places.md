### Language and semantics

- `inspect` and `source_location` of a method defined in the file, and `__FILE__`. The file name is the one the program is started with, so a theorem about such output assumes that you start it by the same path.
- `super_method` of a method with keyword parameters.
- Instance variables of the top level (`@x` in `main`) in files that also define classes, including inside top-level methods and blocks, and `self.f` at the top level.
