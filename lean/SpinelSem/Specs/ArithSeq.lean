import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArithSeq
import SpinelSem.AseqLemmas

/-!
# tests/programs/arith_seq.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArithSeq.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArithSeq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArithSeq.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArithSeq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arith_seq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArithSeq.program =
      { stdout := "[1, 3, 5, 7, 9]\n[]\n5\n5\n1\n0\n17\n4\nnil\n12\n0\n[10, 50, 90]\n[13, 17]\n[1, 5, 9, 13, 17]\n[7, 4, 1]\n[0.0, 0.25, 0.5, 0.75, 1.0]\n3\n[1.0, 3.5, 6.0, 8.5]\n[5, 4, 3]\n[1, 5, 9, 13, 17]\n[1, 5]\n[9, 13]\n[17]\n[[1, 0], [5, 1], [9, 2], [13, 3], [17, 4]]\ntrue\n[1, 4, 7]\n22\nstep can't be 0\nstep can't be 0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階81: `odds_upto` — ブロックなしの `step` の ArithmeticSequence の `to_a`

`1.step(n, 2)` が内部の配列 `[1, 1, n, 2, false]` と ArithmeticSequence（Enumerator）を作ること（`int_step_aseq`）と、
その `to_a` が `stepVals 1 n false 2` を集めること（`enumr_aseq_to_a`）を組み合わせる。
-/

/-- arith_seq.rb のメソッド表。 -/
def asMs : Methods :=
  [ArithSeq.«odds_upto», ArithSeq.«step_count», ArithSeq.«step_last», ArithSeq.«range_step_sum», ArithSeq.«tenfold»,
   ArithSeq.«tail_of»]

theorem asMs_free : EnumrFree asMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem asMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Enumerator#to_a", "Enumerator#%each_pack&", "Array#%aseq_y&"]) :
    NoDef asMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`odds_upto` の呼び出しの仕様**: `odds_upto(n)` は新しい配列を返し、その中身は `1, 3, 5, ...` を `n` を越えないところまで
並べたもの（`stepVals 1 n false 2`）。どちらのモードでも同じ（値は `n` を越えないので、Spinel モードでもあふれない）。 -/
theorem odds_upto_call (k : Nat) (n : Int) (c : Ctx) (st : St) (hfuel : (stepVals 1 n false 2).length < c.fuel) :
    ∃ st', table asMs (k + 6) "odds_upto" [.int n] c st = (.ok (.ref "Array" (st.heap.length + 2)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 2) = some (stepVals 1 n false 2) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«odds_upto».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 2) = some (stepVals 1 n false 2) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ArithSeq.Code.«odds_upto_eq»]
    have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
    have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
    simp only [ArithSeq.Code.«odds_upto», RubyM.bind_run, var_run, bindO_ok, lit_run hc1, lit_run hc2]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("n" == "n") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_aseq (k := k + 3) (a := 1) (b := n) (s := 2) (c := c)
      (st := { st with env := ["n"].zip [Value.int n] }) asMs_free (asMs_nodef _ (by simp)) (by decide)
    simp only [List.zip, List.zipWith] at hd hes
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int 1, Value.int 1, Value.int n, Value.int 2, Value.bool false], HeapObj.fields fs]
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have hw : arrGet H st.heap.length = some [.int 1, .int 1, .int n, .int 2, .bool false] := by simp [H, arrGet]
    obtain ⟨s', hrun, -, ho, hva, hu⟩ := enumr_aseq_to_a (k := k) (h := H) (r := .int 1) (a' := 1) (b := n) (s := 2) (x := false)
      (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) (by simp [H]) (by simp [H]) hf hrecv hmeth hw
      (.inl ⟨rfl, rfl⟩) (by decide) hfuel { st with env := [("n", Value.int n)], heap := H } rfl
    rw [hHl] at hrun hva hu
    refine ⟨s', hrun, ho, hva, ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int 1, Value.int 1, Value.int n, Value.int 2, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«odds_upto») rfl rfl hb, ho, hq, hu⟩

/-- **`odds_upto` の仕様**: 返す配列の中身は、1 以上 `n` 以下の奇数（小さい順）。 -/
theorem odds_upto_spec (k : Nat) (n : Int) (c : Ctx) (st : St) (hfuel : (stepVals 1 n false 2).length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value),
      table asMs (k + 6) "odds_upto" [.int n] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ (∀ v, v ∈ vs ↔ ∃ m : Int, v = .int m ∧ 1 ≤ m ∧ m ≤ n ∧ m % 2 = 1) ∧
      ∀ i (hi : i + 1 < vs.length), ∃ m, vs[i] = .int m ∧ vs[i + 1] = .int (m + 2) := by
  obtain ⟨st', hrun, ho, hva, -⟩ := odds_upto_call k n c st hfuel
  refine ⟨_, st', _, hrun, ho, hva, fun v => ?_, fun i hi => ⟨1 + i * 2, by simp, ?_⟩⟩
  · rw [mem_stepVals_pos (by decide)]
    constructor
    · rintro ⟨i, rfl, hle⟩
      exact ⟨_, rfl, by omega, hle, by omega⟩
    · rintro ⟨m, rfl, h1, h2, h3⟩
      refine ⟨((m - 1) / 2).toNat, ?_, ?_⟩ <;> (try congr 1) <;> omega
  · simp only [stepVals_getElem]
    congr 1
    push_cast
    omega

end SpinelSem.Specs.ArithSeq
