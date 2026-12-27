### Fixes

- `Set#merge` with several arguments now gives the right result when the `each` of one argument freezes the receiver. If that `each` uses the receiver as a hash key and the method then changes the set, the semantics reports that the program is out of its scope instead of giving a wrong value.
