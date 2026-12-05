import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessAseq
import SpinelSem.EndlessAseqLemmas

/-!
# tests/programs/endless_aseq.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessAseq.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessAseq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessAseq.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessAseq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_aseq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessAseq.program =
      { stdout := "[1, 4, 7]\n[10, 6, 2]\n[0, 1, 2]\n25\n-3\n18\n4\n6\n6\n[4, 6]\n8\n[1, 2, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階85: `next_next_peek` — 終わりのない ArithmeticSequence の外部イテレータ

`e = a.step(nil, s)` を作り（`int_step_inf_aseq`）、`e.next` を2回、`e.peek` を1回呼ぶ。`next` と `peek` は `%each_pack` を
最初から回し直して `@%pos` 番目で `break` するので、終わりのない列でも止まる（`enumr_aseq_inf_next`・`enumr_aseq_inf_peek`）。
値が Fixnum の範囲に収まること（CRuby が C の long で足すため。段階84）。
-/

def eaMs : Methods := [EndlessAseq.«next_next_peek», EndlessAseq.«first_sum»]

theorem eaMs_free : EnumrFree eaMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eaMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Array#%aseq_y&"]) : NoDef eaMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem arrGet_of_getElem? {h h' : Heap} {q : Nat} (he : h'[q]? = h[q]?) : arrGet h' q = arrGet h q := by
  simp [arrGet, he]

/-- **`next_next_peek` の呼び出しの仕様**（`s ≠ 0`）: `next_next_peek(a, s)` は新しい配列 `[a, a + s, a + 2 * s]` を返し、
出力を変えない。どちらのモードでも同じ。 -/
theorem next_next_peek_call (kk : Nat) (a s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hf1 : fixnumOk (a + s) = true) (hf2 : fixnumOk (a + 2 * s) = true)
    (hfuel : 2 < c.fuel) :
    ∃ q st', table eaMs (kk + 7) "next_next_peek" [.int a, .int s] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some [.int a, .int (a + s), .int (a + 2 * s)] := by
  have hfix : ∀ i j : Nat, j ≤ i → i ≤ 2 → fixnumOk (a + j * s) = true := by
    intro i j hj hi
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simpa using hfa
    · simpa using hf1
    · simpa using hf2
  have hb : ∃ q S2, denote (table eaMs (kk + 6)) EndlessAseq.«next_next_peek».body c
      { st with env := ["a", "s"].zip [Value.int a, Value.int s] } = (.ok (.ref "Array" q), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap q = some [.int a, .int (a + s), .int (a + 2 * s)] := by
    rw [EndlessAseq.Code.«next_next_peek_eq»]
    simp only [EndlessAseq.Code.«next_next_peek», RubyM.bind_run, var_run, bindO_ok, assign_run]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := kk + 4) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s)] }) eaMs_free (eaMs_nodef _ (by simp)) hs
    rw [hd]
    simp only [bindO_ok]
    let L := st.heap.length
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    have hw : arrGet H L = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, L, arrGet]
    have hwa : L ≠ L + 1 := by omega
    -- 1回目の next
    simp only [lookup_set_self]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "next") = "Enumerator#next" from rfl]
    obtain ⟨t1, st1, h1, he1, ho1, hfr1, hE1, -, hq1⟩ := enumr_aseq_inf_next (k := kk + 1) (i := 0) (c := c)
      (st := {
        env := Env.set [("a", Value.int a), ("s", Value.int s)] "e" (.ref "Enumerator" (L + 1)),
        out := st.out, heap := H, frames := st.frames })
      eaMs_free (eaMs_nodef _ (by simp)) hes hw hs hfa hfs (fun j hj => hfix 0 j hj (by omega)) (by omega) (.inr (by decide))
    rw [h1]
    simp only [bindO_ok]
    have hw1 : arrGet st1.heap L = some [.int a, .int a, .nil, .int s, .bool false] := by
      rw [arrGet_of_getElem? (hq1 L hwa)]; exact arrGet_append_list hw t1
    -- 2回目の next
    simp only [lookup_set_ne _ _ (show "e" ≠ "x" by decide), he1, lookup_set_self]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "next") = "Enumerator#next" from rfl]
    obtain ⟨t2, st2, h2, he2, ho2, hfr2, hE2, -, hq2⟩ := enumr_aseq_inf_next (k := kk + 1) (i := 1) (c := c)
      (st := {
        env := (Env.set [("a", Value.int a), ("s", Value.int s)] "e" (.ref "Enumerator" (L + 1))).set "x" (.int (a + (0 : Nat) * s)),
        out := st1.out, heap := st1.heap, frames := st1.frames })
      eaMs_free (eaMs_nodef _ (by simp)) hE1 hw1 hs hfa hfs (fun j hj => hfix 1 j hj (by omega)) (by omega) (.inr (by decide))
    rw [h2]
    simp only [bindO_ok]
    have hw2 : arrGet st2.heap L = some [.int a, .int a, .nil, .int s, .bool false] := by
      rw [arrGet_of_getElem? (hq2 L hwa)]; exact arrGet_append_list hw1 t2
    -- peek
    simp only [lookup_set_ne _ _ (show "e" ≠ "y" by decide), he2, lookup_set_ne _ _ (show "e" ≠ "x" by decide),
      lookup_set_self]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "peek") = "Enumerator#peek" from rfl]
    obtain ⟨t3, st3, h3, he3, ho3, -, -, -, -⟩ := enumr_aseq_inf_peek (k := kk + 1) (i := 2) (c := c)
      (st := {
        env := ((Env.set [("a", Value.int a), ("s", Value.int s)] "e" (.ref "Enumerator" (L + 1))).set "x"
          (.int (a + (0 : Nat) * s))).set "y" (.int (a + (1 : Nat) * s)),
        out := st2.out, heap := st2.heap, frames := st2.frames })
      eaMs_free (eaMs_nodef _ (by simp)) hE2 hw2 hs hfa hfs (fun j hj => hfix 2 j hj (by omega)) (by omega) (.inr (by decide))
    rw [h3]
    simp only [bindO_ok, he3, lookup_set_ne _ _ (show "x" ≠ "z" by decide), lookup_set_ne _ _ (show "y" ≠ "z" by decide),
      lookup_set_ne _ _ (show "x" ≠ "y" by decide), lookup_set_self]
    refine ⟨st3.heap.length, _, rfl, by rw [ho3, ho2, ho1], ?_⟩
    simp [arrGet, Int.two_mul]
  obtain ⟨q, S2, hb, ho, hq⟩ := hb
  exact ⟨q, _, table_call (m := EndlessAseq.«next_next_peek») rfl rfl hb, ho, hq⟩

end SpinelSem.Specs.EndlessAseq
