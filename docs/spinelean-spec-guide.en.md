# How to write method specifications (spinelean's Ruby subset)

English | [日本語](spinelean-spec-guide.md)

This guide explains how to write specification proofs for a file in spinelean's Ruby subset. You write them below the heading "メソッドの仕様（ここから下は手で書き足す）" ("Method specifications (write the part below by hand)") in `lean/SpinelSem/Specs/<Module>.lean` (stages 27 and 28; docs/decisions/2026-12-01-balas-call-specs.md and docs/decisions/2026-12-01-balas-top-steps.md, both Japanese).

## 1. Overall flow

1. Run `bin/spinelean check FILE.rb`. It confirms that spinelean can read the file and that the semantics defines its behavior.
2. Run `bin/spinelean add FILE.rb Module` to register the file as a theorem target.
   - The theorem for the output of the whole file (`program_output`) is computed with the semantics evaluator and proved automatically by `run_output` (a kernel computation).
   - If the computation is too heavy, the command stops and suggests `--by-spec`.
3. For a program with a heavy computation, use `bin/spinelean add FILE.rb Module --by-spec`. This generates only the statement about the output of the whole program (`ProgramOutput`). You write the proof by hand.
   If the top level consists only of `def` and `puts f(literal, ...)`, the following two items are also generated automatically.
   - The call specification `CallSpecs`: each top-level call `f(...)` returns the result computed by the semantics and leaves the state unchanged.
   - `program_output_of_calls`: derives the output of the whole program `ProgramOutput` from `CallSpecs` (proved automatically).
   In the area you write by hand, the command also generates a scaffold of a specification for each method (`<method name>_call`), plus `call_specs` and `program_output`, with `sorry`.
   For any other structure (for example, a program with variable assignment, arrays, loops, or classes), the command generates a specification for each top-level statement (see section 4).
4. Fill in the `sorry`s. `bin/spinelean specs` shows the remaining `sorry`s and checks that all the theorems you must write by hand are present.
5. When everything is filled in, run `bin/spinelean specs` and `make check`. (The axiom check runs in the `proofs` step inside `make check`, over all constants.)

While a `sorry` remains, `make check` fails (`scripts/check-proofs.sh` and `bin/spinelean specs` detect it). Do not merge into main in that state.

## 2. What to write

`CallSpecs` has the following form (example from fib.rb).

```lean
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "fib" [.int 20] { mode := m, fuel := k } st =
      (.ok (.int 6765), st))
```

- `table methods k f args c st` is the result of calling `f(args)` in the method table `methods`. `k` is the upper bound on the nesting depth of calls (fuel).
- `(.ok v, st)` means the call returns the value `v` and leaves the state (output, heap, local variables) unchanged.
- Your task is to derive these equations from a method specification that is general in the arguments. Computing a concrete value (`fib 20 = 6765`) with the evaluator is as heavy as `decide`. So write the specification with the arguments as variables, and substitute the concrete values at the end.

The scaffold of a method specification looks like this. (The two `sorry`s are the returned value and the proof.)

```lean
theorem «fib_call» (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "fib" [.int n] c st = (.ok sorry, st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := Fib.«fib») rfl rfl ?_ rfl
  rw [Fib.Code.«fib_eq»]
  sorry
```

1. Replace the `sorry` for the returned value with a value expressed in terms of the arguments. Write the specification function in Lean (for example, `.int (fibSpec n)`, `.str (s ++ s)`, `.bool (leapSpec y)`). The scaffold gives the argument type as Int. If Nat is easier to work with, you can change it to `(n : Nat)` and `.int n`.
2. Add preconditions. Two are often needed.
   - Mode and range: in Spinel mode, an Integer that does not fit in int64 raises a RangeError. Add `(hc : c.mode = .cruby ∨ ...)` or `(h : Fits c.mode (n * 4))`.
   - Depth: for a recursive method, add a precondition that `k` is larger than the nesting depth, such as `(hk : n + 1 ≤ k)`.
3. Write the proof (next section).
4. In `call_specs`, apply the method specification to the concrete arguments and prove `CallSpecs`.

```lean
theorem call_specs (m : IntMode) : CallSpecs m := by
  refine ⟨21, fun k hk st => ?_⟩
  have := fib_call m 20 (by cases m <;> simp) k (by omega) { mode := m, fuel := k } rfl st
  rw [h20] at this   -- fibSpec 20 = 6765
  exact this
```

If there are several calls, use `refine ⟨N, fun k hk => ⟨fun st => ?_, fun st => ?_⟩⟩`.
To use a specification of the form `table methods (k + 1)`, shift `k` with `obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩`.

## 3. How to write the proof

### Compute the body

`rw [<Module>.Code.«f_eq»]` unfolds the method body into readable Lean code (`Code.«f»` in `lean/SpinelSem/FromRuby/<Module>.lean`). In most cases, the following `simp` carries the proof forward.

```lean
simp [rubym, Fib.Code.«fib», Fib.«fib», binop_int, lit_run h1, evalBinOp_sub h2]
```

- `rubym`: a set of frequently used lemmas (`SpinelSem/SimpAttr.lean`. The `*Lemmas.lean` file of each stage adds to it with `attribute [rubym]`).
- For integer literals, use `lit_run (h : Fits c.mode n)`. For arithmetic, use `evalBinOp_add`, `evalBinOp_sub`, and `evalBinOp_mul` (pass a `Fits` proof). For comparison, use `evalBinOp_lt` and `evalBinOp_eq`. For `%`, use `evalBinOp_mod_nat`.
- To prove `Fits`, use `fits_cruby` (CRuby mode), `fits_of_nonneg (0 ≤ n) (n ≤ 9223372036854775807)`, or `fits_of_or`.
- For a conditional, split the cases with `by_cases` and continue with `simp [h]`. For conversions between `Int` and `Nat`, use `omega` and `push_cast`.
- Consider a body that updates an instance variable and then returns `true` or similar (`let _ ← ivarSet ...; pure (.bool true)`). Here `simp` rewrites the body to `(fun _ => .bool true) <$> ivarSet ...` and stops. Pass `map_run` to `simp`, and it returns to the run form and continues.
- Suppose you write a state as `{ st with env := [...], heap := ... }` and put the second field on a new line. Start that line in the same column as the first field (`env`) or further right.
  If you indent it further left, the code breaks Lean's layout rule for structure syntax and you get `unexpected identifier; expected '}'`. This happens whether or not the content is a string.
  To avoid it, break the line right after `{ st with` and align the fields, or write `St.mk env out heap frames`.

If you rewrite a large expression, such as a block body, with `simp only`, `lake build` can take minutes on that one theorem. Change `simp only [...]` to `simp -implicitDefEqProofs only [...]` to make the kernel check cheaper (docs/decisions/2026-12-23-builtin-table-keys.md, in Japanese).

### Lemmas to use for each calling pattern

| Body | Lemma | Example |
|---|---|---|
| Returns a value; no output and no heap update | `table_call_pure` (use `table_call_pure'` if it updates local variables) | `Specs/Fib.lean`, `Specs/Calendar.lean` |
| Exits with `return` | `table_call_ret_pure` | `Specs/EarlyReturn.lean` |
| Stops with an exception | `table_call_error` | `fib_call_overflow` in `Specs/Fib.lean` |
| Calls another method | Prove the specification of the called method first, and pass it to `simp [..., g_call]` | `common_year_call` in `Specs/Calendar.lean` |
| Prints with `puts` or `p` | `table_call` (write the state `st2` after the body runs, and conclude with the state that has more output). For one `p` call, use `pM_int_run` and similar lemmas (`lean/SpinelSem/PLemmas.lean`) | `tri_call` in `Specs/PTrace.lean` |
| Mutates an array argument in place (updates the heap) | `table_call` (write the state after the call as `∃ st'`, and state the heap change in the form `st'.heap = st.heap.set a (.arr (ints ys))`. Take `arrGet st.heap a = some (ints xs)` as a precondition. Write the "heap after `i` iterations" in the same form in the `while` invariant) | `double_all_call` in spinelean-examples: [lib/array_mutate.rb](https://github.com/kokuyouwind/spinelean-examples/blob/main/lib/array_mutate.rb) and [Proofs/Specs/ArrayMutate.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/ArrayMutate.lean) |
| Updates an instance variable of a heap object, or a member of a Struct | `table_call` (write the state after the call as `∃ st'`, and express the object with `fieldsGet st.heap r = some fs` and the field values). Read and write `@x` with `ivarO_ref` and `ivarSetO_ref`. Use `struct_reader_call` and `struct_writer_call` for a Struct's `x` and `self.x =`. Use `dispatch_ref` to connect `obj.m(...)` to the specification of the called method | `Specs/Stack.lean`, `Specs/StructVec.lean`, and in spinelean-examples [Proofs/Specs/Account.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/Account.lean) (`transfer_call`, a transfer between two accounts) and [Proofs/Specs/Interval.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/Interval.lean) |

### Recursion

Use induction on the arguments (`Nat.strongRecOn`) and keep the depth `k` general. Examples: `fib_call` in `Specs/Fib.lean` and `gcd_call` in `Specs/Gcd.lean`.

### Loops

| Ruby | Lemma | Example |
|---|---|---|
| `while` / `until` | `whileM_inv_eq` (extract with `generalize hW : whileM _ _ c _ = W` and then apply it), `whileM_of_inv` | `Specs/Collatz.lean`, `Specs/Prime.lean` |
| `begin ... end while` | `doWhileM_of_inv` | `lean/SpinelSem/DoWhileLemmas.lean` |
| Array `each` | `each_arr_inv` | `Specs/Stats.lean` |
| Range `each` | `each_range_inv` (use `each_range_stop` if the loop stops early) | `Specs/Grades.lean` |
| Hash `each` | `each_hash_inv` | `Specs/Tally.lean` |
| `each_with_index` | `each_with_index_arr_inv` | `Specs/IndexStats.lean` |

Choose an invariant `P`, a property `Q` that holds when the loop ends, and a decreasing measure `μ`. Then compute one iteration of the body with `simp` and show that `P` is preserved.

## 4. Specifications for each top-level statement

For a program whose top level is not only `def` and `puts f(literal, ...)`, `--by-spec` writes the following into the generated area. (Example: `tests/spinelean_add/steps.rb`. A filled-in proof is in `tests/spinelean_add/SpineleanSteps.hand.lean`.)

- States `st0`, `st1`, ...: the state (local variables, output lines, heap) after executing i top-level statements. They are computed by the semantics.
- Statement specification `Step<i> m`: executing the i-th statement in state `st<i-1>` gives a value (or an exception) and the state `st<i>` (`TopStep`).
- Call specification `Call<i> m`: when the statement is `f(...)`, `x = f(...)`, or `puts f(...)` (the arguments are variables, literals, or array or hash literals), the value the call returns and the state after the call (`TopCall`).
- Three theorems are proved automatically.
  - `step<i>` for a statement that calls no method (computed by the evaluator and proved by `decide +kernel`; `topStep_of_eval`).
  - `step<i>_of_call : (∀ m, Call<i> m) → ∀ m, Step<i> m` (the evaluation of arguments, `puts`, and assignment are computed by `rfl`).
  - `program_output_of_steps`: a theorem that derives the output of the whole program `ProgramOutput` from the remaining `Step<i>` (`program_output_of_top`).

The scaffold for the part you write by hand includes the method specifications (`<method name>_call`), `call<i>` (the proof of `Call<i>`), `step<i>` (the proof of `Step<i>` for a statement that is not a call), and `program_output`, which ties them together.

```lean
/-- The call `y = big(5)` uses the method specification `big_call` in state `st2`. -/
theorem call3 (m : IntMode) : Call3 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st2
```

- If an argument of the call is an array, its value is an address such as `.ref "Array" 0`. Write the method specification with a precondition about what the heap holds at that address (for example, `st.heap[0]? = some (.arr ...)`), and apply it in state `st<i>`. (Unfolding `st<i>` with `simp [st<i>]` lets you prove the precondition.)
- Since stage 31, a statement whose calls are nested inside an expression (`puts f(x) + 1`, `s.push(2).push(3)`, and so on) is split into one specification per call (see "Nested calls" below). Some statements still cannot be split automatically (for example, a statement where a middle subexpression stops with an exception). For those, apply `refine ⟨N, fun k hk => ?_⟩`, unfold the statement with `simp only [denote_puts, denoteArgs_cons, denoteArgs_nil, denote_binop, denote_call, denote_var, ...]`, and apply the method specifications to the calls in the middle.
- You may prove a light statement with the evaluator. Use `cases m <;> exact topStep_of_eval (F := ...) (by decide +kernel) (by simp [Conv])` from the scaffold comment to prove `Step<i>`. (For a call statement, replace `step<i>_of_call call<i>` in `program_output` with this `step<i>`.) You only need to prove the heavy calls (such as `fib(30)`) from the method specifications.
- A state that contains a Proc cannot be compared directly with the evaluator's result. So even a statement that calls no method is not proved with the evaluator in that case. Since stage 31, you prove such a statement by `rfl` as a computation that does not depend on depth (`topStep_pure`).

### Object methods, `C.new`, and calls with a block

Since stage 30, the following statements are also treated as calls, and `Step<i>` is derived automatically from `Call<i>`. This also applies when they appear as `x = ...` or `puts ...`. The receiver and arguments are variables, literals, or array or hash literals. (Example: `tests/spinelean_add/objects.rb`. A filled-in proof is in `tests/spinelean_add/SpineleanObjects.hand.lean`.)

| Statement | Method called in `Call<i>` (name in the method table) | Arguments |
| --- | --- | --- |
| `obj.f(args)` (`obj` is an object of a user-defined class) | `C#f` | receiver :: arguments |
| `C.new(args)` | `C#initialize` | empty object `.obj "C" []` :: arguments |
| `f(args) { \|ps\| body }` | `f&` (`TopCallBlock`) | arguments |
| `obj.f(args) { \|ps\| body }` | `C#f&` (`TopCallBlock`) | receiver :: arguments |

- Write a class method specification in the form `table methods (k + 1) "C#f" (receiver :: arguments) c st = ...`. For a read-only method of a value object, pass `table_call_pure` a state with the receiver stored in `selfKey`, and read the instance variable with `ivar_run_of "@x" rfl` (`point_sum` in `SpineleanObjects.hand.lean`). For `attr_reader`, use `dispatch_reader`. For `C.new`, rewrite the call to `C#initialize` as `show newObj (table methods (k + 1)) "C" args c st = _` and use `newObj_of_body'` (`point_new`). For a method that calls another method inside, use depth `k + 2` (`point_add`). The receiver of a class stored on the heap (such as `Stack`) is `.ref "C" address`, and its methods update the heap. In the specification, take "what the heap holds at that address" as a precondition, and include the heap after the call in the conclusion.
- `Call<i>` for a call with a block (`TopCallBlock`) is the result of calling `f&` with the caller's local variables pushed onto `frames` and the block stored in the context's `blk`. When the call exits with `break`, write the result in its intermediate form, such as `.error (.brkOut ...)`. The computation that restores `frames` is handled by `step<i>_of_call` with `rfl`. For higher-order specifications (the form that takes a block specification as an assumption), see `each_below_run` in `Specs/SearchBreak.lean` and `Specs/Bag.lean`. For a light call, you can sometimes use depth `k + 2` and compute with `cases m <;> rfl` (`call5` in `SpineleanObjects.hand.lean`).
- For a top-level method that is only ever called with a block, the scaffold does not generate a block-less method specification (`<method name>_call`).

### Nested calls

Consider a statement whose calls are nested inside an expression. Examples are `puts Point.new(1, 2).add(Point.new(3, 4)).sum`, `y = sq(3) + 1`, `puts sq(sq(2)) - y`, `puts "#{sq(y)} and #{y}"`, `s.push(2).push(3)`, and `puts inc.call(5)`. For such a statement, spinelean lists the calls in the statement in evaluation order and generates the call specification `Call<i>_<j>` for the j-th call. (Example: `tests/spinelean_add/nested.rb`. A filled-in proof is in `tests/spinelean_add/SpineleanNested.hand.lean`.)
`Step<i>` is derived automatically by `step<i>_of_calls : (∀ m, Call<i>_1 m) → … → ∀ m, Step<i> m`. You write only `call<i>_<j>`, in the same way as `Call<i>` (apply the method specification in the state before the call, `st<i-1>_<j>a`).

- The computation between calls (`+`, `==`, `puts`, `p`, string interpolation, array literals, assignment, and built-in methods such as `sum` and `to_s`) happens after the values are fixed. So `rfl` handles it (`topStep_of_binop`, `topStep_of_puts`, `topStep_of_builtin`, and others in `SpecSupport.lean`).
- A Proc call `pr.call(args)` becomes a specification that calls `procCallName` in the method table, with the Proc as the first argument (`topStep_of_procCall`. Use the lemmas in `ProcLemmas.lean` for the proof).
- If the same method is called many times, write one lemma in the `TopCall` form and reuse it to keep the proof short (`sq_top` in `SpineleanNested.hand.lean`).
- A statement where a middle subexpression stops with an exception is not split automatically. (Write `step<i>` by hand.)

### Calls with a block to a built-in method, and calls that pass a Proc with `&`

Example: `tests/spinelean_add/blocks.rb`. A filled-in proof is in `tests/spinelean_add/SpineleanBlocks.hand.lean`.

- Consider a call that passes a block to a built-in method (`each`, `map`, `select`, `times`, and so on, on an array, Range, Hash, or integer), such as `insertion_sort(c).each { |x| puts x }` or `pair(3).each { |v| puts v * 10 }`. Only the calls contained in the receiver and arguments become `Call<i>_<j>`. The computation of the built-in method itself (the repetition of the block body) is proved inside `step<i>_of_calls`, by computing the evaluator with `decide +kernel` (`topStep_of_blockSend`). The method calls inside the block body are also computed by the evaluator (they are not split per call). So if the body calls a heavy method, move the body into a `def` and call it as `f(xs)`. A state that contains a Proc cannot be compared with the evaluator's result, so the statement is not split automatically. Write `step<i>` by hand.
- A call that passes a Proc with `&` (`apply_each([1, 2, 3], &inc)`) becomes a call specification `Call<i>_<j>` (`TopCall`) that calls `f&proc` in the method table, with the passed Proc as the first argument (`topStep_of_callProc`). Writing a block for a method that takes `&f` (`apply_each([4, 5]) { |v| ... }`) is handled the same way: spinelean builds a Proc from the block and passes it. `obj.f(args, &pr)` calls `C#f&proc` with the passed Proc, the receiver, and the arguments, in that order (`topStep_of_sendProc`). The part that builds the Proc of a block (`proc { ... }`) is handled by `rfl` as a computation that does not depend on depth. Write the call specification so that it takes the call specification of the received Proc as an assumption (`apply_each_run` in `Specs/ClosureCounter.lean`). For a light call whose body has no repetition, you can use depth `k + 2` and compute with `cases m <;> exact ⟨2, fun k hk => ...; rfl⟩` (`call4_1` in `SpineleanBlocks.hand.lean`).
- For a method that is only ever called by passing a Proc with `&`, the scaffold also does not generate a block-less specification (`<method name>_call`).

### Runs with command-line arguments (`ARGV`)

For a program that uses `ARGV`, `program_output` covers only a run without arguments. To also prove the output of runs with arguments, register the file with `--argv` (`bin/spinelean add FILE.rb Module --argv`).
The whole program becomes `<Module>.programWith args`, a function of the argument list, and the command writes the following scaffold. (Examples: `Specs/ArgvTotal.lean` and `Specs/ArgvCommand.lean`. The shortest one is `tests/spinelean_add/SpineleanArgv.hand.lean`.)

- `ArgsOk m args`: the assumption about the argument list, such as "every integer read fits in int64 in Spinel mode". Use `True` if you need none.
- `argsOutput m args`: the result of the whole program as a function of the arguments. Write it so that it can be read without looking at the Ruby code.
- `program_output_args`: the output of the whole program for any arguments. After `program_output_of_top`, step over the statement that sets `ARGV` with `denote_argvSet_seq`. Compute references to `ARGV` with `denote_argv`, and calls such as `ARGV.size` with `denote_argv_send` (`lean/SpinelSem/ArgvLemmas.lean`). If the program mentions `frozen?` or FrozenError, the arguments are placed in the heap as frozen Strings, so use `denote_argvSetF_seq` and `argvHeapF_*` instead (see `Specs/ArgvShout.lean`).
- `args_ok_examples`: a run without arguments, and the arguments on the `# argv: 3 -x` lines at the top of the Ruby file, satisfy the assumption. If you change those lines, update this statement to the one that `bin/spinelean specs` reports.

If you pass `ARGV` to a method, as in `puts total(ARGV)`, you can use the method's specification (which holds for any array of strings) as it is.

### Runs with standard input, environment variables, a UTC offset, random numbers, the clock, and the name of the Ruby

For a program that uses standard input (`gets`, `$stdin`, and others) or `ENV`, or a `Time` in the local time zone (`Time.new(2024, 1, 1)`, `Time.at(0).hour`, and others), or random numbers whose value can change the result (`rand(6)`, `xs.shuffle`, and others), or the current time (`Time.now`, `Process.clock_gettime`), or constants that describe the running Ruby (`RUBY_ENGINE`, `RUBY_VERSION`, and others), register the file with `--input` (`bin/spinelean add FILE.rb Module --input`). Use this option also when the program uses `ARGV` together with them.
The whole program becomes `<Module>.programWith input`, where `input` is a `ProgramInput` with the fields `args`, `stdin`, `env`, `zone`, `random`, `clock`, and `ruby` (`lean/SpinelSem/Input.lean`).
Examples: `Specs/StdinStripComments.lean` (standard input), `Specs/EnvGreeting.lean` (environment variables), `Specs/TimeZoneDays.lean` (the UTC offset), `Specs/RandomDeal.lean` (random numbers), `Specs/ClockMonthEnd.lean` (the clock), and `Specs/WorkerKind.lean` (the name of the Ruby). The shortest one is `tests/spinelean_add/SpineleanInput.hand.lean`.

- `InputOk m i`: the assumption about the input. `gets` reads files when there are arguments, so a program that uses `gets` needs `i.args = []`.
- `inputOutput m i`: the result of the whole program as a function of the input. Write the lines of standard input as `inputLines i.stdin`, and the value of an environment variable as `envGet i.env "NAME"`.
- `program_output_input`: the output of the whole program for any input. Step over the statement that sets the lines with `denote_strsSet_seq`, and the one that sets the environment variables with `denote_envSet_seq`. For `ENV["A"]`, `ENV.key?("A")`, and `ENV.fetch("A", v)`, use `denote_const_hash` and then `env_get_run`, `env_key_run`, or `env_fetch_run` (`lean/SpinelSem/InputLemmas.lean`).
- `input_ok_examples`: a run without input, and the inputs on the `# input: {"stdin": "a\n", "env": {"A": "1"}}` lines at the top of the Ruby file, satisfy the assumption.

In the generated code, `gets` is `shift` on `STDIN`, the array of lines not read yet. Prove the specification of `while (line = gets)` by induction on the remaining lines (`Specs/StdinStripComments.lean`). Prove the specification of `while (c = $stdin.getc)` by induction on the remaining characters (`Specs/StdinStripCr.lean`).

`i.zone` is the UTC offset of the machine in seconds (32400 for Japan). To set it in the differential tests, write `# input: {"zone": 32400}` at the top of the Ruby file.
The offset is assumed to stay the same during the whole run, so theorems do not cover a run in a time zone with daylight saving time.
If you do not need local time, use `Time.utc(…)` or give the offset, as in `Time.new(…, "+09:00")`. Then you do not need this assumption.

`i.random` is the list of non-negative integers from which random numbers are made. Each request takes integers from the front of the list. `rand(n)` is the remainder modulo n, `rand` is the remainder modulo 2^53 divided by 2^53, and `shuffle` of n elements is the permutation given by n - 1 integers. If the list is too short, the program is out of the model.
A seed, as in `Random.new(42)`, does not fix the values, because CRuby and Spinel use different generators. Two generators with the same seed return the same values after the same sequence of requests.
To cover every random number, list every combination of values in `InputOk`. For a shuffle of four cards, these are the 24 combinations of `a < 4`, `b < 3`, and `c < 2` (`Specs/RandomDeal.lean`).
In the differential tests, the list on a line such as `# input: {"random": [2, 1, 1]}` is given only to the semantics. CRuby and Spinel use their own generators, so write a program whose output does not depend on the values.

`i.clock` is a list of nanoseconds. Each reading of the clock takes the first element. For `Time.now` the element is the number of nanoseconds since 1970, and for `Process.clock_gettime` it is the reading before conversion to the unit.
The list is not assumed to be in increasing order. If a theorem needs a clock that never goes back, state that in `InputOk`. A list on a line such as `# input: {"clock": [1798761600000000000]}` is also given only to the semantics.

`i.ruby` is a list of strings in this order: `RUBY_ENGINE`, `RUBY_VERSION`, `RUBY_PLATFORM`, `RUBY_DESCRIPTION`, `RUBY_ENGINE_VERSION`, `RUBY_PATCHLEVEL`, `RUBY_RELEASE_DATE`, `RUBY_COPYRIGHT`, `RUBY_REVISION`. If the list does not reach a constant that the program uses, the program is out of the model, so state the needed length in `InputOk`. `program`, the run without input, gets `["ruby", "4.0.4"]`.
The differential tests give the real values of CRuby and Spinel to the two modes. A list on a line such as `# input: {"ruby": ["jruby", "3.4.0"]}` is used only for the examples in the proofs. The differential tests skip it, because CRuby and Spinel cannot run as another Ruby.

## 5. When the scaffold cannot be generated

If any of the following applies, the command does not generate per-statement specifications. It generates only the statement about the output of the whole program. (`bin/spinelean add` prints the reason. Write the proof by hand.)

- The output of the whole program or an intermediate state differs between CRuby mode and Spinel mode (for example, only Spinel mode stops with an exception).
- A definition (`def` or `class`) sits between top-level statements.
- A top-level statement stops for a reason other than an exception (one that was `raise`d), such as a `return` that escapes past a `proc`.

In that case, compute the top-level statements one by one with `simp [runDenote_eq, denoteTop_defn, denoteTop_expr, ...]` (for example, `fib_rb_spinel_overflow` in `Specs/Fib.lean`). Or split the proof into small parts that `decide +kernel` can handle.
