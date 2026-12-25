### Language and semantics

- Programs that read the clock are read: `Time.now`, `Time.now(in: "+09:00")`, `Time.new` without arguments, and `Process.clock_gettime` with `CLOCK_REALTIME`, `CLOCK_MONOTONIC`, or `CLOCK_PROCESS_CPUTIME_ID`. Each reading takes the next element of a list of nanoseconds that is an input of the program (`ProgramInput.clock`). The clock is not assumed to be monotonic.
