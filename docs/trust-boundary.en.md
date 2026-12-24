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
| Rewriting of source text before parsing (`harness/source_rewrite.rb`, for keyword arguments, operator methods, `require` of small standard libraries, classes and `include` inside modules, reopened and inherited built-in classes, splat arguments, multiple assignment to elements, `Hash.new` with a block, optional and keyword parameters of blocks and procs, keyword arguments of built-in methods, `Enumerator.new` with a block, `to_enum` and `enum_for`, statements in module bodies, `Object.new`, and similar forms) | `harness/source_rewrite_check.rb` runs the program before and after the rewriting on CRuby and compares stdout, the exit status, and the exception's class and message. It covers every rewritten program in `tests/programs/` and in Spinel's own tests. `make check` runs one in ten, and `namespace-check`, `core-class-check`, `splat-check`, `helper-check`, `builtin-keyword-check`, and `proc-check` compare random programs. `generator-check` compares the semantics on random rewritten `Enumerator.new` and `to_enum` programs with CRuby on the original. `body-check` compares random module bodies on CRuby and in the semantics, because `harness/ast.rb` runs the statements after the definition of the module |
| Hand-copied tables in `harness/ast.rb` | `harness/tables_check.rb` compares them with the semantics and with CRuby |

Known differences between CRuby and Spinel are annotated in the test programs (`# known-diff: ...`, `# lean-out-of-model: spinel`, `# lean-out-of-model: cruby`, `# spinel-refuses: ...`, `# spinel-bug: ...`).
If an expected difference disappears, the test fails as `STALE`, so stale annotations are caught.

## Trusted computing base

- The Lean 4 kernel and standard library, pinned in [`lean/lean-toolchain`](../lean/lean-toolchain), including the IEEE 754 model `Float.Model` used for Float.
- For projects that depend on a released spinelean (`spinelean init`): the prebuilt semantics (`.olean` files and `spinel-sem`) that Lake downloads from the tag's GitHub Release. GitHub Actions (`.github/workflows/release-build.yml`) builds it from the public sources when the tag is pushed. The project's kernel does not recheck the semantics and its lemmas, but it still checks the project's own theorems. Deleting `.lake/packages/spinelean/lean/.lake` and running `lake build --no-cache` builds from source and checks everything (`--no-cache` alone keeps files already downloaded).
- CRuby 4.0.4 and Spinel 2026.11.29+11034 (3e1072e301) as the reference implementations. The semantics is correct only to the extent that it agrees with them. For `Float#**` and `Math` functions, the agreement also relies on the error bounds documented for glibc's `pow`, `exp`, `log`, `log2`, `sin`, and `cos`.
- The translation from Ruby source to the semantics' AST: `harness/source_rewrite.rb` (rewrites forms the semantics has no node for, such as keyword arguments, to equivalent Ruby text, only in files that cannot be read as they are, and replaces `require` of strscan, ostruct, json, and monitor with definitions written in Ruby in `harness/library_sources/`, and moves a class `M::C` to the top level as `M__sr_C`, turns a method added to a built-in class into a function `__sr_Array_f(x)` with a dispatcher on the value's class, and represents an instance of `class S < Array` as a plain array recorded in a global table; turns statements in a module body into functions such as `__sr_1` called in order after the definition of the module, and refuses the file when a later definition might be visible to them; `ARGV` is read as an array constant created before the first statement; theorems about `program` cover runs without arguments, and only theorems about `programWith args` cover runs with command-line arguments, assuming that the arguments are valid UTF-8, that the locale is UTF-8, and that they reach `ARGV` in order; the arguments are frozen Strings only in programs that mention `frozen?` or FrozenError; standard input and `ENV` are rewritten by `harness/source_rewrite_input.rb` to reads and writes of an array of lines and a Hash, theorems about `program` cover runs with empty standard input and no environment variables, and only theorems about `programWith input` cover other runs, assuming valid UTF-8 input), Prism (bundled with CRuby 4.0.4), `harness/ast.rb` (with `harness/string_encoding.rb`, which traces how a String is built to answer `encoding`, and `harness/ast_class_body.rb`, which turns hooks and statements in class bodies into definitions and calls in the order Ruby runs them), `SpinelRun.decodeProgram`, and `spinel-sem lean-src`.
  Theorems about a Ruby file are theorems about the generated AST, so an error here means a proof about a different program. `make check` (`ruby-lean`) checks that the generated files match the current Ruby files.
- `spinel-sem` (`lean/SpinelRun.lean`) and `spinel-sem-run` (`lean/SpinelRunOnly.lean`), compiled by the Lean compiler, with their JSON reader (`lean/SpinelJson.lean`, `lean/SpinelDecode.lean`). They run the semantics in differential tests. Proofs do not depend on the compiler.
- `bin/spinelean`, which chooses the expected output and fuel for generated theorems. A wrong choice makes `lake build` fail, so it cannot make a false theorem pass.
- The known-bug classification in random differential testing (`Fuzz::KNOWN_BUGS`).

## Outside the proofs

- Printing an AST back to Ruby source (checked by reparsing with Prism).
- The readable Lean code that `spinel-sem lean-src` emits is not trusted: each generated file proves that it equals the translation, so a wrong translation fails the build.
- The Spinel compiler and runtime.
