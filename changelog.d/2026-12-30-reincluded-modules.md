### Fixed

- `alias_method` in a subclass that includes a module its superclass already includes now points to the superclass method, as in CRuby.
- A superclass that includes a module after its subclass included the same module is no longer read. The subclass used to call the wrong method.
