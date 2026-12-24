### Language and semantics

- `SizedQueue`, `ConditionVariable`, `Monitor`, `MonitorMixin`, `Mutex#sleep`, and the `timeout:` argument of `Queue#pop` and `SizedQueue#push`. A call that waits for another thread is outside the semantics.
- Threads that share a container in a form whose result does not depend on the schedule: an array where each index is used by one thread, `h[k] += n` and `out << x` inside the same `Mutex#synchronize` (for `<<`, only results that do not depend on the order, such as `out.sort`, can be used), and an outer variable that only one thread uses. As before, this is checked by the reader and by tests, not proved in Lean.

### Fixed

- `Monitor#exit` without the lock now has the message of CRuby 4.0.4, `current fiber not owner`.
- Files that define a method with the name of a `Mutex` method, such as `owned?`, could get a wrong value from a `Mutex` inside a thread. They now stop as outside the semantics.
