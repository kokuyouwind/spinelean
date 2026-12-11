import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntBits
import SpinelSem.IntBitLemmas

/-!
# tests/programs/int_bits.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntBits.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntBits.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntBits.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntBits

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_bits.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntBits.program =
      { stdout := "0\n0\n6\n6\n0\n0\n0\n0\n0\n1\n0\n7\n7\n8\n0\n1\n0\n0\n3\n4\n7\n3\n40\n2\n1\n1\n0\n0\n6\n-1\n-7\n-8\n-1\n1\n1\n1\n4\n4\n-10\n-14\n-96\n-6\n0\n1\n1\n8\n6\n255\n249\n2040\n127\n1\n1\n0\n8\n0\n-250\n-250\n-2048\n-128\n0\n0\n1\ntrue\nfalse\nfalse\ntrue\ntrue\nfalse\n2\n20\n0\n48\n-3\n-4\n1\n7\n13\n[-9, 6]\n10\n6\nTypeError\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- **mul_pow2 の仕様**: 0 以上の k で `mul_pow2(x, k)`（`x << k`）は `x * 2^k` を返し、状態を変えない
（Spinel モードでは結果が int64 に収まる前提 `h`）。 -/
theorem mul_pow2_call (ms : Methods) (hf : ms.find? "mul_pow2" = some IntBits.«mul_pow2») (x : Int) (k : Nat) (n : Nat)
    (c : Ctx) (st : St) (h : Fits c.mode (x * 2 ^ k)) :
    table ms (n + 1) "mul_pow2" [.int x, .int k] c st = (.ok (.int (x * 2 ^ k)), st) := by
  refine table_call_pure { st with env := [("x", .int x), ("k", .int k)] } hf rfl ?_ rfl
  rw [IntBits.Code.«mul_pow2_eq»]
  simp only [IntBits.Code.«mul_pow2», IntBits.«mul_pow2», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, show ("k" == "x") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_int_shl h]
  rfl

/-- **div_pow2 の仕様**: 0 以上の k で `div_pow2(x, k)`（`x >> k`）は x を 2^k で割った床を返し、状態を変えない
（あふれないので、どちらのモードでも前提はない）。 -/
theorem div_pow2_call (ms : Methods) (hf : ms.find? "div_pow2" = some IntBits.«div_pow2») (x : Int) (k : Nat) (n : Nat)
    (c : Ctx) (st : St) :
    table ms (n + 1) "div_pow2" [.int x, .int k] c st = (.ok (.int (x.fdiv (2 ^ k))), st) := by
  refine table_call_pure { st with env := [("x", .int x), ("k", .int k)] } hf rfl ?_ rfl
  rw [IntBits.Code.«div_pow2_eq»]
  simp only [IntBits.Code.«div_pow2», IntBits.«div_pow2», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, show ("k" == "x") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_int_shr, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt (Int.pow_pos (by decide)))]
  rfl

/-- **low_bits の仕様**: 0 以上の k で `low_bits(x, k)`（`x & ((1 << k) - 1)`）は x を 2^k で割った余り（負の x でも 0 以上）を返し、
状態を変えない（Spinel モードでは 2^k が int64 に収まる前提 `h`）。 -/
theorem low_bits_call (ms : Methods) (hf : ms.find? "low_bits" = some IntBits.«low_bits») (x : Int) (k : Nat) (n : Nat)
    (c : Ctx) (st : St) (h : Fits c.mode (2 ^ k)) :
    table ms (n + 1) "low_bits" [.int x, .int k] c st = (.ok (.int (x % 2 ^ k)), st) := by
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have h1 : Fits c.mode (1 * 2 ^ k) := by rw [Int.one_mul]; exact h
  have h2 : Fits c.mode (1 * 2 ^ k - 1) := by
    rw [Int.one_mul]
    rcases h with h | ⟨h0, h1⟩
    · exact .inl h
    · exact .inr ⟨by simp only [int64Min] at *; omega, by simp only [int64Max] at *; omega⟩
  refine table_call_pure { st with env := [("x", .int x), ("k", .int k)] } hf rfl ?_ rfl
  rw [IntBits.Code.«low_bits_eq»]
  simp only [IntBits.Code.«low_bits», IntBits.«low_bits», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, show ("k" == "x") = false by decide, beq_self_eq_true,
    lit_run (fits_of_nonneg (m := c.mode) (n := 1) (by omega) (by omega))]
  rw [dispatch_int (hb := by decide), evalSend_int_shl h1]
  simp only [liftE_ok, bindO_ok, binop_int, evalBinOp_sub h2]
  rw [dispatch_int (hb := by decide), evalSend_int_and, Int.one_mul, intAnd_pow_sub_one]
  rfl

/-- **xor_swap の仕様**: `xor_swap(a, b)`（`a ^= b; b ^= a; a ^= b; [a, b]`）は、入れ替えた `[b, a]` の新しい配列
（番地はいまのヒープの長さ）を返す。ほかの状態は変えない（どちらのモードでも。`^` はあふれない）。 -/
theorem xor_swap_call (ms : Methods) (hf : ms.find? "xor_swap" = some IntBits.«xor_swap») (a b : Int) (n : Nat)
    (c : Ctx) (st : St) :
    table ms (n + 1) "xor_swap" [.int a, .int b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [.int b, .int a]] }) := by
  have h1 : intXor b (intXor a b) = a := by rw [intXor_comm b (intXor a b), intXor_cancel_right]
  have h2 : intXor (intXor a b) a = b := by rw [intXor_comm a b, intXor_cancel_right]
  rw [table_call (st2 := { st with env := [("a", .int b), ("b", .int a)], heap := st.heap ++ [.arr [.int b, .int a]] }) hf rfl]
  rw [IntBits.Code.«xor_swap_eq»]
  simp only [IntBits.Code.«xor_swap», IntBits.«xor_swap», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, show ("b" == "a") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_int_xor]
  simp only [liftE_ok, bindO_ok, assign_run, Env.set, List.filter, List.lookup, show ("b" == "a") = false by decide,
    show ("a" == "b") = false by decide, beq_self_eq_true, show ("a" != "a") = false by decide, show ("b" != "a") = true by decide]
  rw [dispatch_int (hb := by decide), evalSend_int_xor]
  simp only [liftE_ok, bindO_ok, List.filter, List.lookup, beq_self_eq_true, show ("b" != "b") = false by decide,
    show ("a" != "b") = true by decide]
  rw [dispatch_int (hb := by decide), evalSend_int_xor]
  simp [liftE_ok, bindO_ok, List.filter, h1, h2, arrLit, allocO]

/-- **bit_width の仕様**: 0 より大きい x で `bit_width(x)`（`x.bit_length`）は `2^(L-1) ≤ x < 2^L` を満たす L を返し、
状態を変えない（どちらのモードでも）。 -/
theorem bit_width_call (ms : Methods) (hf : ms.find? "bit_width" = some IntBits.«bit_width») (x : Int) (n : Nat)
    (c : Ctx) (st : St) (hx : 0 < x) :
    ∃ L : Nat, table ms (n + 1) "bit_width" [.int x] c st = (.ok (.int L), st) ∧ 0 < L ∧ 2 ^ (L - 1) ≤ x ∧ x < 2 ^ L := by
  have ⟨hlo, hhi, hpos⟩ := intBitLength_pos hx
  refine ⟨intBitLength x, ?_, hpos, hlo, hhi⟩
  refine table_call_pure { st with env := [("x", .int x)] } hf rfl ?_ rfl
  rw [IntBits.Code.«bit_width_eq»]
  simp only [IntBits.Code.«bit_width», IntBits.«bit_width», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_int_bit_length]
  rfl

end SpinelSem.Specs.IntBits
