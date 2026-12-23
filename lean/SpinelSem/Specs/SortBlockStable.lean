import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SortBlockStable
import SpinelSem.SortBlockLemmas

/-!
# tests/programs/sort_block_stable.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SortBlockStable.Code.<メソッド名>`）と、
それが評価器と一致すること（`SortBlockStable.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SortBlockStable.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SortBlockStable

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/sort_block_stable.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SortBlockStable.program =
      { stdout := "[40, 31, 12, 23, 9]\n[4, 15, 28]\n[15, 4, 28]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 1の位（`n % 10`）の小さい順で、同じならどちらを先に置いてもよい。 -/
def digitLe (x y : Int) : Bool := decide (x.fmod 10 ≤ y.fmod 10)

/-- ブロック `{ |a, b| a % 10 <=> b % 10 }` の値。 -/
private def digitCmp : Value → Value → Int
  | .int x, .int y => intCmp (x.fmod 10) (y.fmod 10)
  | .int _, _ => -1
  | _, .int _ => 1
  | _, _ => 0

/-- **by_last_digit の仕様**（Spinel モード）: `xs` が整数 `ns` の配列なら、1の位の順に安定に並べた列（`List.mergeSort`）を持つ
新しい配列を返し、ほかの状態は変えない。CRuby では、1の位が同じ要素の順は libc の `qsort_r` で決まる（環境で変わる）。 -/
theorem by_last_digit_call (ms : Methods) (hf : ms.find? "by_last_digit" = some SortBlockStable.«by_last_digit») (a : Nat)
    (ns : List Int) (st : St) (ha : arrGet st.heap a = some (ns.map .int)) (k : Nat) (c : Ctx) (hm : c.mode = .spinel) :
    table ms (k + 1) "by_last_digit" [.ref "Array" a] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ((ns.mergeSort digitLe).map .int)] }) := by
  let S : St := { st with env := [("xs", .ref "Array" a)] }
  rw [table_call (st2 := { S with heap := st.heap ++ [.arr ((ns.mergeSort digitLe).map .int)] }) hf rfl ?_]
  rw [SortBlockStable.Code.«by_last_digit_eq»]
  have hp : SortBlockStable.«by_last_digit».params = ["xs"] := rfl
  have hmod : ∀ n : Int, 0 ≤ n.fmod 10 ∧ n.fmod 10 < 10 := fun n =>
    ⟨Int.fmod_nonneg_of_pos n (by decide), Int.fmod_lt_of_pos n (by decide)⟩
  have hfit : ∀ n : Int, Fits c.mode (n.fmod 10) := fun n =>
    fits_of_nonneg (hmod n).1 (by have := (hmod n).2; omega)
  have h10 : Fits c.mode 10 := fits_of_le (by decide) (by decide)
  have hms : (ns.map Value.int).mergeSort (cmpLe digitCmp) = (ns.mergeSort digitLe).map .int := by
    refine (List.map_mergeSort (r := digitLe) ?_).symm
    intro x _ y _
    rw [Bool.eq_iff_iff]
    simp only [digitLe, cmpLe, digitCmp, intCmp, decide_eq_true_eq]
    split
    · simp; omega
    · split <;> simp <;> omega
  have key := sendBlock_arr_sort_spinel (call := table ms k) (blk := blockM ["a", "b"] ["a", "b"] (do
      dispatch (table ms k) (← binop .mod (← var "a") (← lit 10)) "<=>" [← binop .mod (← var "b") (← lit 10)]))
    (ctx := c) (st := S) (a := a) (c := digitCmp) hm ha ?_ ?_ ?_
  · simp only [SortBlockStable.Code.«by_last_digit», hp, RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
    have hvs : var "xs" c S = (.ok (.ref "Array" a), S) := by simp [var_run, S, Env.lookup_cons]
    show bindO (var "xs" c S) _ = _
    rw [hvs, bindO_ok, key, hms]
  · intro x hx y hy
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
    simp [List.lookup, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, lit_run h10,
      evalBinOp_mod (by decide : (10 : Int) ≠ 0) (hfit n), evalBinOp_mod (by decide : (10 : Int) ≠ 0) (hfit m), dispatch_int_cmp, digitCmp]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp only [digitCmp, intCmp] <;> (repeat' split) <;> omega
  · intro x y
    cases x <;> cases y <;> simp only [digitCmp, intCmp] <;> (repeat' split) <;> omega

private theorem digitLe_trans (a b c : Int) : digitLe a b → digitLe b c → digitLe a c := by
  simp only [digitLe, decide_eq_true_eq]; omega

private theorem digitLe_total (a b : Int) : digitLe a b || digitLe b a := by
  simp only [digitLe, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- `by_last_digit` が返す列は、元の列の並べ替えで、1の位の小さい順に並ぶ。 -/
theorem digits_sorted (ns : List Int) :
    (ns.mergeSort digitLe).Perm ns ∧ (ns.mergeSort digitLe).Pairwise (fun x y => x.fmod 10 ≤ y.fmod 10) :=
  ⟨List.mergeSort_perm _ _, (List.pairwise_mergeSort digitLe_trans digitLe_total ns).imp (by simp [digitLe])⟩

/-- 1の位が `d` の要素どうしの順は、元の列のまま（安定）。 -/
theorem digits_stable (ns : List Int) (d : Int) :
    (ns.mergeSort digitLe).filter (fun n => n.fmod 10 == d) = ns.filter (fun n => n.fmod 10 == d) :=
  mergeSort_filter digitLe_trans digitLe_total _ (by simp only [digitLe, beq_iff_eq, decide_eq_true_eq]; omega) ns

example : [21, 11, 2, 1, 12].mergeSort digitLe = [21, 11, 1, 2, 12] := by
  simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, digitLe]

end SpinelSem.Specs.SortBlockStable
