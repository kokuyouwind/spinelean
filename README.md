# spinelean

English | [日本語](README.ja.md)

An unofficial formal verification tool for writing Lean 4 proofs about plain Ruby programs in the static subset supported by [Spinel](https://github.com/matz/spinel).

> **Note:** spinelean is an independent, unofficial project and is not affiliated with the Spinel project. The name comes from **Spinel** + **Lean** (pronounced `/spɪnəˈliːn/`).

> **Status: experimental.** spinelean is under active development. The supported Ruby subset, the Lean definitions, theorem names, and the CLI change often, and breaking changes happen without notice. Do not rely on it for anything safety-critical yet.

Coverage of syntax, classes and methods, a syntax reference, and the semantics written out in mathematical notation are on [GitHub Pages](https://kokuyouwind.github.io/spinelean/) (English and Japanese).

- **Plain Ruby, no annotations:** Write ordinary Ruby that runs unchanged on both CRuby and Spinel—no special syntax or proof comments required.
- **Readable Lean output:** `bin/spinelean add` translates a Ruby file into a Lean AST and readable monadic Lean code (`RubyM`), and automatically proves a theorem about the program's output.
- **General specifications in Lean 4:** Prove properties that hold for all inputs (including differences between CRuby's arbitrary-precision integers and Spinel's 64-bit integers) directly against the generated `RubyM` code.
- **Grounded in differential testing:** The executable Lean semantics is continuously cross-checked against both CRuby and Spinel binaries.
- **Lightweight Lean build:** The Lean package has no Mathlib dependency.

## Example: Ruby to Lean Proof

Start with an ordinary Ruby file ([`tests/programs/fib.rb`](tests/programs/fib.rb)):

```ruby
def fib(n)
  if n < 2
    n
  else
    fib(n - 1) + fib(n - 2)
  end
end

puts fib(20)
```

Compare it across CRuby, Spinel, and the Lean semantics, then register it as a proof target:

```sh
bin/spinelean run tests/programs/fib.rb        # Compare CRuby, Spinel, and Lean semantics
bin/spinelean add tests/programs/fib.rb Fib    # Generate Lean AST/RubyM and prove program output
```

`spinelean` translates `fib` into readable Lean (`RubyM`) in [`lean/SpinelSem/FromRuby/Fib.lean`](lean/SpinelSem/FromRuby/Fib.lean), along with a proof that it matches the evaluator (`Fib.Code.fib_eq`):

```lean
def «fib» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "n") (← lit 2)).truthy then
    var "n"
  else
    binop .add
      (← call "fib" [← binop .sub (← var "n") (← lit 1)])
      (← call "fib" [← binop .sub (← var "n") (← lit 2)])
```

You can then add general specifications in [`lean/SpinelSem/Specs/Fib.lean`](lean/SpinelSem/Specs/Fib.lean):

```lean
-- In CRuby mode (arbitrary-precision Integer), fib(n) prints fibSpec n for every n : Nat
theorem fib_rb_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        DSL.expected (fibSpec n : Int)

-- In Spinel mode (64-bit signed Integer), it matches for n ≤ 92...
theorem fib_rb_spinel (n : Nat) (h : n ≤ 92) : ...

-- ...and raises RangeError with no output for 93 ≤ n ≤ int64Max
theorem fib_rb_spinel_overflow (n : Nat) (h1 : 93 ≤ n) (h2 : (n : Int) ≤ int64Max) : ...
```

## Quick Start

### Use spinelean on your own Ruby code (gem)

Install the `spinelean` gem and prove properties of Ruby code in your own repository. The Ruby files stay untouched, and the proofs live next to them. [spinelean-examples](https://github.com/kokuyouwind/spinelean-examples) is a complete project built this way.

You need:

- **CRuby 4.0.x** (the gem requires Ruby >= 4.0; it uses the Prism that ships with CRuby)
- **[Spinel](https://github.com/matz/spinel)** binary
- **Lean 4 via [`elan`](https://github.com/leanprover/elan)** (the toolchain version is written to `lean-toolchain` by `spinelean init`)
- **`timeout` command** (GNU coreutils; `check` and `add` call it. Linux usually has it. On macOS run `brew install coreutils` and add its `gnubin` directory to `PATH`)

```ruby
# lib/clamp.rb
def clamp(x, lo, hi)
  if x < lo
    lo
  elsif x > hi
    hi
  else
    x
  end
end

puts clamp(5, 0, 10)
puts clamp(-3, 0, 10)
puts clamp(42, 0, 10)
```

```sh
gem install spinelean                      # or add `gem "spinelean"` to your Gemfile and run `bundle install`
export CRUBY=/path/to/ruby SPINEL=/path/to/spinel

mkdir my-proofs && cd my-proofs && git init
spinelean init                             # writes lakefile.toml, lean-toolchain, spinelean.txt, .gitignore
mkdir lib && $EDITOR lib/clamp.rb          # write ordinary Ruby (for example the file above)

spinelean check lib/clamp.rb               # is it in the supported subset?
spinelean add lib/clamp.rb Clamp           # generate Proofs/Gen/Clamp.lean and Proofs/Specs/Clamp.lean, prove the program's output
$EDITOR Proofs/Specs/Clamp.lean            # write your own theorems below the marker
spinelean verify                           # regenerate-check, lake build, axiom audit, CRuby/Spinel/Lean differential run
```

With Bundler, prefix each command with `bundle exec`. Commands must run in the directory that has `spinelean.txt`.

Things to know:

- **The first Lean build downloads a prebuilt semantics.** `spinelean add` (and `verify`) run `lake`, which fetches spinelean's Lean part. For a released version on Linux x86_64 or macOS arm64, Lake downloads the prebuilt semantics (about 400 MB) from the tag's GitHub Release, so the first build takes a few minutes. On other platforms, or when the download fails, Lake compiles the whole semantics, which takes tens of minutes. To check the semantics with your own Lean kernel instead of trusting the prebuilt files, delete `.lake/packages/spinelean/lean/.lake` and run `lake build --no-cache`. `--no-cache` alone keeps the files that were already downloaded.
- **The gem and the Lean part are one release.** `spinelean init` pins the Lean part in `lakefile.toml` to the commit of the gem's version tag (`v<version>`). The commands stop if the two differ, so upgrade both together (new version in `Gemfile`, new `rev`, then `lake update spinelean`).
- **Heavy programs.** `add` proves the whole program's output by evaluating it in Lean's kernel. For programs with many calls or loop iterations (for example `fib(20)`) this can run out of memory; `add` rolls back and suggests `--by-spec`, or you can raise `SPINELEAN_LEAN_MEMORY` and `SPINELEAN_LEAN_TIMEOUT`.
- **The gem contains only the CLI.** The Lean semantics comes from the Lake git dependency, not from the gem.

### Work in a clone of this repository

The commands below run from a checkout of this repository and operate on `tests/programs/` and `lean/SpinelSem/`.

#### Prerequisites

- **Lean 4** (pinned in [`lean/lean-toolchain`](lean/lean-toolchain), managed via `elan`; no Mathlib required)
- **CRuby** with Prism bundled (tested with CRuby 4.0.4)
- **[Spinel](https://github.com/matz/spinel)** binary

#### Setup & First Run

```sh
# 1. Point spinelean at your CRuby and Spinel binaries
export CRUBY=/path/to/ruby
export SPINEL=/path/to/spinel

# 2. Build the Lean semantics and CLI evaluator
cd lean && lake build && cd ..

# 3. Check whether a Ruby file fits the supported subset and semantics
bin/spinelean check tests/programs/sieve.rb

# 4. Run and compare output across CRuby, Spinel, and Lean semantics
bin/spinelean run tests/programs/sieve.rb

# 5. Inspect the generated Lean AST and RubyM translation
bin/spinelean lean tests/programs/sieve.rb Sieve
```

> **Note:** CLI diagnostics and many documents under `docs/` are written in Japanese. The main guides have English versions (`*.en.md`).

## What's Proven So Far

Beyond small examples like Fibonacci and Sieve, spinelean has been used to prove specifications for real Ruby standard-library and runtime building blocks:

- **`Integer#times`** ([`int_times.rb`](tests/programs/int_times.rb) / [`Specs/IntTimes.lean`](lean/SpinelSem/Specs/IntTimes.lean)) — Ruby implementation taken from CRuby 4.0.4's `numeric.rb`, proven equivalent to the built-in `times` semantics for any block (including `break`, `next`, `return`, exceptions, and stdout).
- **`Integer#to_s(base)` & `String#to_i(base)`** ([`int_base.rb`](tests/programs/int_base.rb) / [`Specs/IntBase.lean`](lean/SpinelSem/Specs/IntBase.lean)) — Pure-Ruby base conversion proven to round-trip (`str_to_i(int_to_s(n, base), base) == n`) for `2 <= base <= 36` with canonical digits and no leading zeros.
- **Gregorian Calendar ↔ Julian Day Number** ([`date_jd.rb`](tests/programs/date_jd.rb) / [`Specs/DateJd.lean`](lean/SpinelSem/Specs/DateJd.lean)) — Adapted from pure-Ruby `ruby/date` (via Spinel's `packages/date`), proven to round-trip in both directions between valid Gregorian dates and Julian Day Numbers.
- **`Integer#gcd` & `Integer#lcm`** ([`int_gcd_open.rb`](tests/programs/int_gcd_open.rb) / [`Specs/IntGcdOpen.lean`](lean/SpinelSem/Specs/IntGcdOpen.lean)) — Taken from Spinel's `builtins/integer.rb` using open-class syntax (`class Integer`), proven equal to Lean's `Int.gcd` / `Int.lcm` and proven to raise `TypeError` on non-integer arguments.
- **`Observable`** ([`observable.rb`](tests/programs/observable.rb) / [`Specs/Observable.lean`](lean/SpinelSem/Specs/Observable.lean)) — Copied from Spinel's `packages/observer`. `notify_observers` notifies nobody unless `changed`, and otherwise calls each registered observer exactly once in registration order. During notification, an observer that is removed before its turn is skipped, a rewritten method is the one called, and adding a new observer raises `RuntimeError` (as in CRuby), which stops the notification.
- **No encoding errors from byte truncation** ([`byte_truncate.rb`](tests/programs/byte_truncate.rb) / [`Specs/ByteTruncate.lean`](lean/SpinelSem/Specs/ByteTruncate.lean)) — For a valid UTF-8 String `s` and an integer `n ≥ 0` (within int64 in Spinel mode), `truncate_bytes(s, n)` built on `byteslice` and `valid_encoding?` returns valid UTF-8: the longest valid prefix of `s` that is at most `n` bytes.
- **`Comparable` & `Enumerable` libraries** ([`Specs/MoneyClamp.lean`](lean/SpinelSem/Specs/MoneyClamp.lean), [`Specs/ScoreCard.lean`](lean/SpinelSem/Specs/ScoreCard.lean), [`Specs/ChunkMap.lean`](lean/SpinelSem/Specs/ChunkMap.lean), etc.) — General higher-order specifications for `clamp`, `between?`, `find`, `any?`, `all?`, `none?`, `uniq`, `tally`, `group_by`, `chunk`, `chunk_while`, `slice_when`, and Enumerator pipelines.

## What the Results Mean

- **Proven:** Theorems hold for the Lean semantics (`lean/SpinelSem/`). `make check` audits every constant in `lean/SpinelSem/` to ensure proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and forbid `sorry`, `axiom`, `native_decide`, `@[implemented_by]`, and `unsafe`.
- **Tested:** Agreement between the Lean semantics, CRuby, and Spinel is checked via differential testing (hand-written programs plus seeded random differential fuzzing), not proven across all possible Ruby programs.
- **Trusted Computing Base (TCB):** Ruby-to-AST translation (Prism + `harness/ast.rb`) and the Lean 4 kernel. See [`docs/trust-boundary.en.md`](docs/trust-boundary.en.md) for an overview.
- **Fail-closed on out-of-model behavior:** When evaluation encounters a construct whose semantics is not defined, spinelean stops and reports the reason and location rather than approximating it.

## Scope & Coverage

The supported Ruby subset is growing toward covering the Ruby syntax that Spinel supports (see [`docs/roadmap.en.md`](docs/roadmap.en.md)). Regular expressions, StringIO, `Mutex` / `Queue`, and `Marshal` are in the semantics. Outside input (`gets`, `ARGV`, `ENV`, `File`, and `system`) and threads are not in yet, and metaprogramming beyond `respond_to?`, `__send__`, and `method(:name)` is out of scope.

Progress is tracked mechanically by `make coverage` against uncurated upstream test suites (Spinel's test suite and CRuby's `bootstraptest`), recording passing counts and top unsupported reasons in [`docs/coverage/`](docs/coverage/) (Japanese):

| Suite | Passing (Matching Semantics) | Mismatches | Total | Report |
| --- | ---: | ---: | ---: | --- |
| Spinel test suite (`2026.10.25`) | 1,688 (19.7%) | 18 | 8,588 | [`docs/coverage/spinel.md`](docs/coverage/spinel.md) (Japanese) |
| CRuby `bootstraptest` `assert_equal` (`v4.0.4`) | 534 (31.5%) | 0 | 1,694 | [`docs/coverage/bootstrap.md`](docs/coverage/bootstrap.md) (Japanese) |

*(As of 2026-12-19. The 18 mismatches are semantics bugs found in this run, mostly in Rational and Complex arithmetic and `Range#bsearch`; see the known issues in [`CHANGELOG.md`](CHANGELOG.md).)*

## CLI Overview (`bin/spinelean`)

| Command | Description |
| --- | --- |
| `bin/spinelean check FILE.rb` | Check whether `FILE.rb` is in the supported subset and well-defined in CRuby/Spinel semantics (reports unsupported lines with rewrite hints, or out-of-model call stacks). |
| `bin/spinelean run FILE.rb` | Execute `FILE.rb` on CRuby, Spinel, and the Lean semantics (both CRuby and Spinel modes) and compare stdout, exit status, and exceptions. |
| `bin/spinelean lean FILE.rb [Module]` | Print the generated Lean AST and readable `RubyM` translation without modifying files. |
| `bin/spinelean add FILE.rb Module` | Register `FILE.rb` as a proof target, generate `FromRuby/<Module>.lean` and `Specs/<Module>.lean`, and prove the program's output theorem via Lean. |
| `bin/spinelean add FILE.rb Module --by-spec` | Same as `add`, but emits only the output statement and a proof scaffold when direct kernel evaluation is too heavy (you prove it from method specs instead). |
| `bin/spinelean spec FILE.rb Module [--by-spec]` | Preview the generated `Specs/<Module>.lean` file on stdout without writing files. |
| `bin/spinelean specs [--update]` | Verify that all generated headers in `Specs/*.lean` match their Ruby sources (`--update` regenerates headers while keeping handwritten specs below the marker). |
| `bin/spinelean init`, `gen [--check]`, `audit`, `verify [--no-run]` | For a project outside spinelean (a directory with `spinelean.txt`): scaffold it with a Lake dependency on spinelean, regenerate/check generated Lean, audit axioms, and run everything CI needs in one command. |

Resource limits for `add` can be configured with `SPINELEAN_LEAN_MEMORY` (MB, default `4096`) and `SPINELEAN_LEAN_TIMEOUT` (seconds, default `300`). If `add` exceeds limits or fails, it rolls back changes and suggests `--by-spec`.

## Where to Go Next

| Goal | Starting Point |
| --- | --- |
| See what changed in each release | [`CHANGELOG.md`](CHANGELOG.md) |
| Adapt ordinary Ruby to spinelean's supported subset | [`docs/spinelean-getting-started.en.md`](docs/spinelean-getting-started.en.md) |
| Write and prove method specifications in Lean 4 | [`docs/spinelean-spec-guide.en.md`](docs/spinelean-spec-guide.en.md), [`Specs/Fib.lean`](lean/SpinelSem/Specs/Fib.lean), [`Specs/IntGcdOpen.lean`](lean/SpinelSem/Specs/IntGcdOpen.lean) |
| Prove properties of Ruby code in your own repository (outside spinelean) | [`docs/decisions/2026-12-14-external-project.md`](docs/decisions/2026-12-14-external-project.md) (Japanese), example: [spinelean-examples](https://github.com/kokuyouwind/spinelean-examples) |
| Read the Lean semantics definition and coverage details | [`lean/SpinelSem/Eval.lean`](lean/SpinelSem/Eval.lean), [`docs/trust-boundary/semantics.md`](docs/trust-boundary/semantics.md) (Japanese) |
| Check what is proven vs. tested vs. trusted | [`docs/trust-boundary.en.md`](docs/trust-boundary.en.md) |
| See roadmap and upstream test coverage | [`docs/roadmap.en.md`](docs/roadmap.en.md), [`docs/coverage/`](docs/coverage/) (Japanese) |
| Contribute (setup, pull requests, proof rules) | [`CONTRIBUTING.md`](CONTRIBUTING.md) |
| Review repository architecture and the rules for AI coding agents | [`CLAUDE.md`](CLAUDE.md) (Japanese) |

## Development & Verification

Run the full verification suite locally with:

```sh
make check
```

`make check` runs the Lean build, proof/axiom audit (`scripts/check-proofs.sh` and `scripts/AxiomAudit.lean`), parser/semantics table checks, generated-file freshness checks, differential tests against CRuby and Spinel, seeded random fuzzing, and `bin/spinelean` smoke tests.

## Related Work

- **[ruby-lean](https://github.com/sam-xif/ruby-lean)** is the closest project we know of. It mechanizes a Ruby semantics in Lean (Prism, desugaring, and an executable CESK machine), cross-checks it against CRuby's `bootstraptest`, and proves a type checker for Sorbet types sound. Work in progress on its branches explores Dafny-style verification: pre- and postcondition contracts written in the Ruby source, proved with a Hoare logic in Lean, so far without loops or blocks. spinelean differs in three ways:
  - **Where the specification lives.** spinelean leaves the Ruby untouched. Specifications are Lean theorems about the readable Lean translation (`RubyM`) of each method, linked to the Ruby file only by name.
  - **Target.** spinelean targets the Ruby subset that [Spinel](https://github.com/matz/spinel) compiles, and checks the semantics against both CRuby and Spinel, including the difference between arbitrary-precision and 64-bit integers.
  - **Loops and blocks.** spinelean already proves specifications for `while` loops, blocks, `yield`, `Enumerable` methods, and `Enumerator` pipelines.
- **[Rubernetes](https://github.com/Aqua-218/Rubernetes)** proves properties in Lean of a model rewritten from its Ruby implementation, and links the two by differential testing. It does not have a Ruby semantics.
- **The Essence of Ruby** (APLAS 2014) gives a paper semantics for a core of Ruby.

## License

spinelean is released under the [MIT License](LICENSE). Some test programs are derived from Spinel and CRuby. These stay under their original licenses. See [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
