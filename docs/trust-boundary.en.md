# Trust boundary

English | [日本語](trust-boundary.md)

This page summarizes what spinelean has **proven**, what it has only **tested**, and what it **trusts** without proof (the trusted computing base, TCB).
A TCB item is different from a theorem's precondition (such as `InRange`): a precondition is part of the statement, a TCB item is something the statement silently relies on.

This English page is an overview. The full, up-to-date list is the Japanese [trust-boundary.md](trust-boundary.md), and the detailed records are under [trust-boundary/](trust-boundary/) (Japanese):

| File | Contents |
| --- | --- |
| [trust-boundary/changes/](trust-boundary/changes/) | One record per change: lemmas and theorems, statement changes, semantics scope, TCB |
| [trust-boundary/lemmas.md](trust-boundary/lemmas.md) | Older lemmas and per-file specification theorems (closed record) |
| [trust-boundary/statement-history.md](trust-boundary/statement-history.md) | How frozen statements and existing lemmas changed, or did not, as the semantics grew (closed record) |
| [trust-boundary/semantics.md](trust-boundary/semantics.md) | Scope of the semantics, out-of-model items, and test programs (closed record) |
| [trust-boundary/ast-history.md](trust-boundary/ast-history.md) | How `harness/ast.rb` reads Prism nodes (closed record) |
| [trust-boundary/source-rewrite.en.md](trust-boundary/source-rewrite.en.md) | Rewriting of source text before parsing, up to 2026-12-24 (closed record, English) |

## Proven

Every constant in every file under `lean/SpinelSem/` is checked. `scripts/AxiomAudit.lean` (the `proofs` step of `make check`) verifies that:

- each constant depends only on the axioms `propext`, `Classical.choice`, and `Quot.sound`;
- there is no `axiom`, `@[implemented_by]`, `@[extern]`, or `unsafe`, and `opaque` (including `partial def`) is used only for display code outside the proofs;
- each frozen statement in `lean/SpinelSem/Correct.lean` still has a theorem that proves it.

The main theorem families:

| Family | What it says |
| --- | --- |
| Code generation (`codegen_correct`, `gen_codegen_correct`, and their exact variants) | Ruby code generated from the internal DSL evaluates to the model's value in CRuby mode, and in Spinel mode when the values stay in 64-bit range |
| Lifting (`Lift.lean`, `LiftProof.lean`) | Lifting a Ruby AST to the internal representation and generating it again gives back exactly the same AST |
| Translation (`denote_correct`, `runDenote_correct`) | The evaluator's result for a Ruby AST equals the result of its readable Lean translation (`RubyM`) |
| Per-program output (`Specs/<Module>.lean`, generated part) | The whole Ruby file prints the expected output, generated and proved by `bin/spinelean add` |
| Method specifications (`Specs/<Module>.lean`, handwritten part) | General properties for all inputs, for example `fib_rb_cruby` and the `Integer#times`, `to_s(base)`/`to_i(base)`, and calendar round-trip specifications |

## Tested

The executable semantics is compared with real Ruby implementations. The compared values are stdout, the exit status, and the exception class.

| Target | Method |
| --- | --- |
| Semantics (CRuby mode) vs. CRuby, semantics (Spinel mode) vs. Spinel, and CRuby vs. Spinel | `harness/compare.rb` runs every program in `tests/programs/` on all of them |
| Printing an AST back to Ruby source | `harness/gen_check.rb` reparses the output with Prism and compares the AST |
| Random programs in the subset | `harness/fuzz.rb` generates typed random programs, runs them on CRuby, Spinel, and both modes of the semantics, classifies mismatches, and shrinks them |
| Float, `format`, `Integer`, `String`, `Hash`, `Array`, `Range`, and more | One randomized differential test per area (`harness/*_check.rb`, listed in the `Makefile`) |
| Rewriting of source text before parsing (`harness/source_rewrite.rb`; the forms are listed in `PASSES` at the end of that file) | `harness/source_rewrite_check.rb` runs the program before and after the rewriting on CRuby and compares stdout, the exit status, and the exception's class and message. It covers every rewritten program in `tests/programs/` and in Spinel's own tests. `make check` runs one in ten, and more checks compare random programs for each rewriting. See [trust-boundary/source-rewrite.en.md](trust-boundary/source-rewrite.en.md) and, for later changes, [trust-boundary/changes/](trust-boundary/changes/) (Japanese) |
| The reader that keeps classes in a table (`harness/world_reader.rb`; only for programs the usual reader cannot run to the end, and never for the AST of a theorem) | `harness/world_check.rb` (`world-check` in `make check`) reads some of `tests/programs/` and random programs that mix class features with this reader, runs them on the semantics, and compares the results with CRuby. If a program stops outside the semantics, the output up to that point is compared |
| Files that use `Thread` give the same result for every schedule | `harness/thread_check.rb` runs random programs that the reader accepts many times on CRuby, with random switches inserted between lines, and on Spinel, and compares every run with the semantics. It does not try every schedule |
| Hand-copied tables in `harness/ast.rb` | `harness/tables_check.rb` compares them with the semantics and with CRuby |

Known differences between CRuby and Spinel are annotated in the test programs (`# known-diff: ...`, `# lean-out-of-model: spinel`, `# lean-out-of-model: cruby`, `# spinel-refuses: ...`, `# spinel-bug: ...`).
If an expected difference disappears, the test fails as `STALE`, so stale annotations are caught.

## Trusted computing base

- The Lean 4 kernel and standard library, pinned in [`lean/lean-toolchain`](../lean/lean-toolchain), including the IEEE 754 model `Float.Model` used for Float.
- For projects that depend on a released spinelean (`spinelean init`): the prebuilt semantics (`.olean` files and `spinel-sem`) that Lake downloads from the tag's GitHub Release. GitHub Actions (`.github/workflows/release-build.yml`) builds it from the public sources when the tag is pushed. The project's kernel does not recheck the semantics and its lemmas, but it still checks the project's own theorems. Deleting `.lake/packages/spinelean/lean/.lake` and running `lake build --no-cache` builds from source and checks everything (`--no-cache` alone keeps files already downloaded).
- CRuby 4.0.4 and Spinel 2026.11.29+11034 (3e1072e301) as the reference implementations. The semantics is correct only to the extent that it agrees with them. For `Float#**` and `Math` functions, the agreement also relies on the error bounds documented for glibc's `pow`, `exp`, `log`, `log2`, `sin`, and `cos`. The order in which sorting calls `<=>` or a block depends on the C library's `qsort_r` in CRuby, so CRuby mode gives a result for three or more elements only when it does not depend on that order. Spinel mode copies the merge sort in the pinned Spinel.
- The translation from Ruby source to the semantics' AST: `harness/source_rewrite.rb` (rewrites forms the semantics has no node for, such as keyword arguments, to equivalent Ruby text, only in files that cannot be read as they are; each rewriting is described in [trust-boundary/source-rewrite.en.md](trust-boundary/source-rewrite.en.md) and [trust-boundary/changes/](trust-boundary/changes/)), Prism (bundled with CRuby 4.0.4), `harness/ast.rb` (with `harness/string_encoding.rb`, which traces how a String is built to answer `encoding`, and `harness/ast_class_body.rb`, which turns hooks and statements in class bodies into definitions and calls in the order Ruby runs them), `SpinelRun.decodeProgram`, and `spinel-sem lean-src`.
  - `ARGV` is read as an array constant created before the first statement; theorems about `program` cover runs without arguments, and only theorems about `programWith args` cover runs with command-line arguments, assuming that the arguments are valid UTF-8, that the locale is UTF-8, and that they reach `ARGV` in order; the arguments are frozen Strings only in programs that mention `frozen?` or FrozenError.
  - Standard input and `ENV` are rewritten by `harness/source_rewrite_input.rb` to reads and writes of an array of lines and a Hash, theorems about `program` cover runs with empty standard input and no environment variables, and only theorems about `programWith input` cover other runs, assuming valid UTF-8 input.
  - A local `Time` reads the UTC offset of the machine as an outside input (`zone` of `ProgramInput`, in seconds). **The offset is assumed to stay the same during the whole run**, so no theorem covers a run in a time zone with daylight saving time. Theorems about `program` cover runs with offset 0.
  - Random numbers whose value can change the result (`rand`, `Random.new(42)`, `shuffle`, `sample`) are computed from a list of integers that is an outside input (`random` of `ProgramInput`). A theorem about one list covers only runs in which the random numbers had those values. **Every value that the real generators return is assumed to come from some list**, so a theorem about every list covers every run. Two generators with the same seed are known to agree only after the same sequence of requests.
  - Each reading of the clock (`Time.now`, `Time.new` without arguments, `Process.clock_gettime`) takes the first element of an outside input (`clock` of `ProgramInput`, a list of nanoseconds). A theorem about one list covers only runs in which the clock returned those values. That the clock never goes back, and how far it advances between readings, is not assumed unless the theorem states it. `Process.clock_getres`, `Process.times`, the process number, and the descriptor number of an open file (`fileno`) come from the same list.
  - The constants that describe the running Ruby (`RUBY_ENGINE`, `RUBY_VERSION`, and others) are read from an outside input (`ruby` of `ProgramInput`, a list of strings). A theorem about one list covers only runs on a Ruby with those values.
  - `Thread` is rewritten by `harness/source_rewrite_threads.rb` to a single-threaded program, and theorems are about that program only. **That every thread schedule gives the same result is not proved in Lean.** A file is read only when its source shows that each thread is awaited right after it is created, or neither changes anything outside its block nor does I/O. The exceptions are adding non-negative Integers inside the same `Mutex#synchronize`, a `Queue` that one thread fills and one thread empties with a blocking `pop`, an array or Hash that only one thread fills, and three forms of shared arrays (`source_rewrite_thread_shared.rb`). This decision is trusted. Using a result before the threads are awaited is outside the semantics. `harness/thread_check.rb` runs random programs many times on CRuby, with random switches between lines, and on Spinel. It can miss rare schedules and forms it does not generate.
  - `File`, `Dir`, and `IO.pipe` are rewritten by `harness/source_rewrite_files.rb` to stand-in classes that keep the contents inside the program, and theorems are about the program that uses them. **Theorems do not state the assumptions that writes succeed and that no other program touches the same files.** A program whose result depends on files that existed before it started stops as outside the semantics, with two exceptions. The program's own source (`__FILE__`) is read as the text that spinelean read. `File.delete(x) if File.exist?(x)` and `Dir.mkdir(x) unless Dir.exist?(x)` assume that an existing `x` is a file that can be deleted or a usable directory. See [trust-boundary/changes/2026-12-29-file-streams.md](trust-boundary/changes/2026-12-29-file-streams.md). `harness/file_check.rb` runs random programs, each in a new empty directory. The full list of assumptions is in [trust-boundary/changes/2026-12-25-program-files.md](trust-boundary/changes/2026-12-25-program-files.md)
  - The order in which a directory lists its entries is computed from the `random` list of `ProgramInput`. A theorem about one list covers only runs in which the entries came in that order. `harness/directory_check.rb` runs random programs. See [trust-boundary/changes/2026-12-25-directories.md](trust-boundary/changes/2026-12-25-directories.md)
  - File times, inode numbers, owners, and the umask at startup are read from the `clock` list of `ProgramInput`. A theorem about one list covers only runs with those values. The startup umask is assumed not to remove the owner's permissions. `harness/file_stat_check.rb` runs random programs. See [trust-boundary/changes/2026-12-25-file-stat.md](trust-boundary/changes/2026-12-25-file-stat.md)
  - `IO::Buffer` is rewritten by `harness/source_rewrite_io_buffer.rb` to a stand-in class that keeps its bytes in a String. **Theorems do not state the assumptions that the program runs on Linux on x86-64 and that memory allocation succeeds.** `harness/io_buffer_check.rb` runs random programs. See [trust-boundary/changes/2026-12-25-io-buffer.md](trust-boundary/changes/2026-12-25-io-buffer.md)
  - Sockets are handled the same way: `harness/source_rewrite_sockets.rb` rewrites them to stand-in classes that connect only inside the same program. **Theorems do not state the assumptions that those connections and transfers succeed and that no other program connects.** A program whose result shows the number of a free port stops as outside the semantics. `harness/socket_check.rb` runs random programs. The full list of assumptions is in [trust-boundary/changes/2026-12-25-program-sockets.md](trust-boundary/changes/2026-12-25-program-sockets.md)
  Theorems about a Ruby file are theorems about the generated AST, so an error here means a proof about a different program. `make check` (`ruby-lean`) checks that the generated files match the current Ruby files.
- `harness/ast_growth.rb`: marks the computations that Spinel always types as Bignum. A wrong mark gives a value where Spinel raises `RangeError`. The programs that proofs are about do not use the marks.
- `harness/exception_identity.rb` and `harness/nested_eq.rb`: number the exceptions of programs that call `equal?`, and read `==`, `include?`, and similar calls of programs that define their own `==`. A wrong mark could report two exceptions as the same object, or change the order of calls to `==`. `make object-identity-check` tests both.
- `spinel-sem` (`lean/SpinelRun.lean`) and `spinel-sem-run` (`lean/SpinelRunOnly.lean`), compiled by the Lean compiler, with their JSON reader (`lean/SpinelJson.lean`, `lean/SpinelDecode.lean`). They run the semantics in differential tests. Proofs do not depend on the compiler.
- `bin/spinelean`, which chooses the expected output and fuel for generated theorems. A wrong choice makes `lake build` fail, so it cannot make a false theorem pass.
- The known-bug classification in random differential testing (`Fuzz::KNOWN_BUGS`).

## Outside the proofs

- Printing an AST back to Ruby source (checked by reparsing with Prism).
- The readable Lean code that `spinel-sem lean-src` emits is not trusted: each generated file proves that it equals the translation, so a wrong translation fails the build.
- The Spinel compiler and runtime.
