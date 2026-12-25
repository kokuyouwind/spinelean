### Language and semantics

- `Time` values in the local time zone are read, such as `Time.new(2024, 1, 1)`, `Time.local`, and `Time.at(0).hour`. The UTC offset of the machine is an input of the program (`ProgramInput.zone`, in seconds), so a theorem can cover more than one offset. The offset is assumed to stay the same during the whole run, so theorems do not cover time zones with daylight saving time. The name of the time zone is not read.
