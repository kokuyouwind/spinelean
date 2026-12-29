### Added

- `gets`, `readlines`, and `each_line` on a file or pipe with both a separator and `chomp: true`, and paragraph mode (`gets("")`).
- `pread`, `pwrite`, `sysseek`, `set_encoding`, `external_encoding`, `binmode?`, `fileno`, `wait_readable`, and `IO.copy_stream` with a `StringIO`.
- `each_char`, `each_byte`, `each_line`, and `File.foreach` without a block.
- Programs that keep `$stdout` or `$stderr` in a variable or an array together with open files.
- Programs that add methods to `IO`, `File`, or `Dir`.
- Programs that open their own source file through `__FILE__`.
- The remaining integer and string constants of `File`, `IO`, and `File::Constants`, such as `File::LOCK_EX` and `File::PATH_SEPARATOR`.
- `File.delete(path) if File.exist?(path)` and `Dir.mkdir(path) unless Dir.exist?(path)` for a path that may exist before the program starts.
- `Process.clock_gettime` with the clock or the unit in a variable, `Process.clock_getres`, `Process.times`, `Process.pid`, `Process.ppid`, `$$`, the integer constants of `Process`, `Signal.signame`, and `Signal.list`.
