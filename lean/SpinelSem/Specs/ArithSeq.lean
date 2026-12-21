import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArithSeq
import SpinelSem.AseqLemmas
import SpinelSem.AseqSizeLemmas
import SpinelSem.AseqSumLemmas

/-!
# tests/programs/arith_seq.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArithSeq.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArithSeq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArithSeq.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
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
### `odds_upto` — ブロックなしの `step` の ArithmeticSequence の `to_a`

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
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem asMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Enumerator#to_a", "Enumerator#%each_pack&", "Array#%aseq_y&",
    "Enumerator#size", "Array#%aseq_size", "Enumerator#last", "Array#%aseq_last", "Range#step", "Enumerator#map&",
    "Enumerator#sum", "Range#%range_mod"]) :
    NoDef asMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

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

/-!
### `step_count`・`step_last`・`tail_of` — ArithmeticSequence の `size`・`last`・`last(n)`

CRuby は `size`・`last` を `each` で数えずに式で求める（`arith_seq_size`・`arith_seq_last`）。式の値が `each` の値の列
（`stepVals`）の長さ・最後の値・最後の `n` 個と一致することを `AseqSizeLemmas` で示し、ここではそれを呼び出しに当てはめる。
Spinel モードでは、始まり・終わり・幅が 2^60 以下の大きさなら式があふれない（`AseqSmall`）。
-/

theorem aseqFits_of_small {m : IntMode} {a b s : Int} (hs : s ≠ 0) (hsm : AseqSmall m a b s) : AseqFits m a b s := by
  rcases hsm with h | ⟨h1, h2, h3⟩
  · rw [h]; exact aseqFits_cruby a b s
  · exact aseqFits_of_bounds hs h1 h2 h3

/-- `a.step(b, s)` の ArithmeticSequence に Enumerator のメソッドを呼ぶ形の、共通の前半: 内部の配列と ArithmeticSequence を
ヒープの末尾に作り、Enumerator のメソッドを呼ぶ。 -/
theorem step_then {k : Nat} {a b s : Int} {c : Ctx} {st : St} (hs : s ≠ 0) (f : String) (vs : List Value)
    (hfi : (f = "initialize") = False) (hfa : (f = allocName) = False) :
    ∃ fs, bindO (dispatch (table asMs (k + 5)) (.int a) "step" [.int b, .int s] c st)
        (fun v st' => dispatch (table asMs (k + 5)) v f vs c st') =
      table asMs (k + 5) (methodKey "Enumerator" f) (.ref "Enumerator" (st.heap.length + 1) :: vs) c
        { st with heap := st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs] } ∧
      EnumSt (st.heap ++ [.arr [.int a, .int a, .int b, .int s, .bool false], .fields fs])
        (st.heap.length + 1) (.ref "Array" st.heap.length) (.sym aseqName) .nil 0 none := by
  obtain ⟨fs, hd, hes⟩ := int_step_aseq (k := k + 3) (a := a) (b := b) (s := s) (c := c) (st := st) asMs_free
    (asMs_nodef _ (by simp)) hs
  rw [hd, bindO_ok, dispatch_ref _ _ (by decide) (by decide) hfi _ (by decide) hfa]
  exact ⟨fs, rfl, hes⟩

/-- **`step_count` の仕様**: `step_count(a, b, s)`（`s ≠ 0`）は、`a.step(b, s)` が渡す値の数を返す。 -/
theorem step_count_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0) (hsm : AseqSmall c.mode a b s) :
    ∃ st', table asMs (k + 6) "step_count" [.int a, .int b, .int s] c st =
      (.ok (.int (stepVals a b false s).length), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«step_count».body c
      { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.int (stepVals a b false s).length), S2) ∧ S2.out = st.out := by
    rw [ArithSeq.Code.«step_count_eq»]
    simp only [ArithSeq.Code.«step_count», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl, show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl, show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, he, hes⟩ := step_then (k := k) (a := a) (b := b) (c := c)
      (st := { st with env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)] }) hs "size" [] (by simp)
      (by simp [allocName])
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [he]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "size") = "Enumerator#size" from rfl]
    rw [enumr_aseq_size (k := k + 3) (r := .int a) (x := false) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) hf hrecv hmeth
      (by simp [arrGet]) hs (aseqFits_of_small hs hsm), aseqIntSize_eq_length]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«step_count») rfl rfl hb, ho⟩

/-- **`step_last` の呼び出し**: `step_last(a, b, s)`（`s ≠ 0`）は CRuby の `last` の式の値（`len_1` が負なら nil）を返す。 -/
theorem step_last_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0) (hsm : AseqSmall c.mode a b s) :
    ∃ st', table asMs (k + 6) "step_last" [.int a, .int b, .int s] c st =
      (.ok (if (b - a).fdiv s < 0 then .nil else .int (aseqIntLast a b s false)), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«step_last».body c
      { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (if (b - a).fdiv s < 0 then .nil else .int (aseqIntLast a b s false)), S2) ∧ S2.out = st.out := by
    rw [ArithSeq.Code.«step_last_eq»]
    simp only [ArithSeq.Code.«step_last», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl, show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl, show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, he, hes⟩ := step_then (k := k) (a := a) (b := b) (c := c)
      (st := { st with env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)] }) hs "last" [] (by simp)
      (by simp [allocName])
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [he]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "last") = "Enumerator#last" from rfl]
    rw [enumr_aseq_last (k := k + 3) (r := .int a) (x := false) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) hf hrecv
      hmeth (by simp [arrGet]) hs (aseqFits_of_small hs hsm)]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«step_last») rfl rfl hb, ho⟩

/-- **`step_last` の仕様**: `a.step(b, s)` が値を1つ以上渡すなら、`step_last(a, b, s)` はその最後の値。 -/
theorem step_last_spec (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0) (hsm : AseqSmall c.mode a b s)
    (hne : stepVals a b false s ≠ []) :
    ∃ st' v, table asMs (k + 6) "step_last" [.int a, .int b, .int s] c st = (.ok v, st') ∧ st'.out = st.out ∧
      (stepVals a b false s).getLast? = some v := by
  obtain ⟨st', hrun, ho⟩ := step_last_call k a b s c st hs hsm
  obtain ⟨hl, hlast⟩ := aseqIntLast_eq_getLast hne
  simp only [hl, ite_false] at hrun
  exact ⟨st', _, hrun, ho, hlast⟩

/-- **`tail_of` の仕様**: `tail_of(a, b, s, n)`（`s ≠ 0`、`n ≥ 0`）は新しい配列を返し、その中身は `a.step(b, s)` が渡す値の
最後の `n` 個（`n` が値の数より大きければ全部）。 -/
theorem tail_of_call (k : Nat) (a b s n : Int) (c : Ctx) (st : St) (hs : s ≠ 0) (hsm : AseqSmall c.mode a b s) (hn : 0 ≤ n)
    (hfuel : (stepVals a b false s).length < c.fuel) :
    ∃ st', table asMs (k + 6) "tail_of" [.int a, .int b, .int s, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) =
        some ((stepVals a b false s).drop ((stepVals a b false s).length - n.toNat)) := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«tail_of».body c
      { st with env := ["a", "b", "s", "k"].zip [Value.int a, .int b, .int s, .int n] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) =
        some ((stepVals a b false s).drop ((stepVals a b false s).length - n.toNat)) := by
    rw [ArithSeq.Code.«tail_of_eq»]
    simp only [ArithSeq.Code.«tail_of», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl, show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl, show ("s" == "a") = false from rfl, show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_aseq (k := k + 3) (a := a) (b := b) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s), ("k", Value.int n)] }) asMs_free
      (asMs_nodef _ (by simp)) hs
    rw [hd, bindO_ok]
    simp only [List.lookup, show ("k" == "a") = false from rfl, show ("k" == "b") = false from rfl,
      show ("k" == "s") = false from rfl, show ("k" == "k") = true from rfl]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "last") = "Enumerator#last" from rfl]
    rw [enumr_aseq_last_n (k := k + 3) (r := .int a) (x := false) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) hf hrecv
      hmeth (by simp [arrGet]) hs hsm hn (by rw [stepVals_length] at hfuel; exact hfuel)]
    refine ⟨_, by simp only [List.length_append, List.length_cons, List.length_nil]; rfl, by rfl,
      by simp [arrGet, stepVals_length]⟩
  obtain ⟨S2, hb, ho, ha⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«tail_of») rfl rfl hb, ho, ha⟩

/-!
### `range_step_sum`・`tenfold` — ArithmeticSequence の `sum` と `map`

`(a...b).step(s)` が内部の配列と ArithmeticSequence を作ること（`range_step_aseq`）と、Enumerator の `sum` の一般の仕様
（`enumr_sum_yieldsW`）を ArithmeticSequence に当てはめた `enumr_aseq_sum` を組み合わせる。`tenfold` は引数1つのブロックの
`map`（`enumr_aseq_map_blk1`）。Spinel モードの前提は、`sum` は途中の和、`tenfold` は各値の 10 倍が int64 に収まること。
-/

/-- **`range_step_sum` の呼び出しの仕様**: `range_step_sum(a, b, s)`（`s ≠ 0`）は `(a...b).step(s)` が渡す値（`stepInts a b true s`）の和を返す。 -/
theorem range_step_sum_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b true s).length < c.fuel)
    (hfit : ∀ i, i ≤ (stepInts a b true s).length → Fits c.mode ((stepInts a b true s).take i).sum) :
    ∃ st', table asMs (k + 6) "range_step_sum" [.int a, .int b, .int s] c st =
      (.ok (.int (stepInts a b true s).sum), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«range_step_sum».body c
      { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.int (stepInts a b true s).sum), S2) ∧ S2.out = st.out := by
    rw [ArithSeq.Code.«range_step_sum_eq»]
    simp only [ArithSeq.Code.«range_step_sum», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl, show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl]
    rw [rangeM_run, bindO_ok]
    simp only [List.lookup, show ("s" == "a") = false from rfl, show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := range_step_aseq (k := k + 3) (a := a) (b := b) (s := s) (x := true) (c := c)
      (st := { st with env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)] }) asMs_free
      (asMs_nodef _ (by simp)) hs
    rw [hd, bindO_ok, dispatch_ref _ _ (by decide) (by decide) (by decide)]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "sum") = "Enumerator#sum" from rfl]
    obtain ⟨s', hrun, -, ho, -⟩ := enumr_aseq_sum (k := k) (r := .range a b true) (a' := a) (b := b) (s := s) (x := true)
      (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) hf hrecv hmeth (by simp [arrGet])
      (.inr rfl) hs hfuel hfit
      ⟨[("a", Value.int a), ("b", Value.int b), ("s", Value.int s)], st.out,
        st.heap ++ [.arr [.range a b true, .int a, .int b, .int s, .bool true], .fields fs], st.frames⟩ rfl
    exact ⟨s', hrun, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«range_step_sum») rfl rfl hb, ho⟩

/-- **`range_step_sum` の仕様**: 値の個数を `n`（`aseqIntSize a b s true`）とすると、`range_step_sum(a, b, s)` の 2 倍は
`n * (2a + (n - 1) s)`（等差数列の和の公式）。 -/
theorem range_step_sum_spec (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b true s).length < c.fuel)
    (hfit : ∀ i, i ≤ (stepInts a b true s).length → Fits c.mode ((stepInts a b true s).take i).sum) :
    ∃ st' t, table asMs (k + 6) "range_step_sum" [.int a, .int b, .int s] c st = (.ok (.int t), st') ∧ st'.out = st.out ∧
      2 * t = aseqIntSize a b s true * (2 * a + (aseqIntSize a b s true - 1) * s) := by
  obtain ⟨st', hrun, ho⟩ := range_step_sum_call k a b s c st hs hfuel hfit
  exact ⟨st', _, hrun, ho, stepInts_sum_two a b true s⟩

/-- **`tenfold` の呼び出しの仕様**: `tenfold(a, b, s)`（`s ≠ 0`）は新しい配列を返し、その中身は `(a..b).step(s)` が渡す値
（`stepInts a b false s`）をそれぞれ 10 倍したもの。 -/
theorem tenfold_call (k : Nat) (a b s : Int) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfuel : (stepVals a b false s).length < c.fuel)
    (hfit : ∀ n ∈ stepInts a b false s, Fits c.mode (n * 10)) :
    ∃ st', table asMs (k + 6) "tenfold" [.int a, .int b, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some ((stepInts a b false s).map (fun n => .int (n * 10))) := by
  have hb : ∃ S2, denote (table asMs (k + 5)) ArithSeq.«tenfold».body c
      { st with env := ["a", "b", "s"].zip [Value.int a, .int b, .int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some ((stepInts a b false s).map (fun n => .int (n * 10))) := by
    rw [ArithSeq.Code.«tenfold_eq»]
    simp only [ArithSeq.Code.«tenfold», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl, show ("b" == "a") = false from rfl, show ("b" == "b") = true from rfl]
    rw [rangeM_run, bindO_ok]
    simp only [List.lookup, show ("s" == "a") = false from rfl, show ("s" == "b") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := range_mod_aseq (k := k + 2) (a := a) (b := b) (s := s) (x := false) (c := c)
      (st := { st with env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)] }) asMs_free
      (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) hs
    rw [hd, bindO_ok, sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    let g : Value → Value := fun v => match v with | .int n => .int (n * 10) | v => v
    let H := st.heap ++ [HeapObj.arr [Value.range a b false, Value.int a, Value.int b, Value.int s, Value.bool false],
      HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)]
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have h10 : Fits c.mode 10 := fits_of_le (by decide) (by decide)
    obtain ⟨s', hrun, -, ho, ⟨E', hF', -⟩, hva, -⟩ := enumr_aseq_map_blk1 (k := k) (g := g) (r := .range a b false)
      (a' := a) (b := b) (s := s) (x := false) (c := c) (h := H) "x" ((do binop .mul (← var "x") (← lit 10) : RubyM Value) c)
      (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) (asMs_nodef _ (by simp)) (by simp [H]) (by simp [H])
      hf hrecv hmeth (by simp [H, arrGet]) (.inr rfl) hs hfuel
      (by
        intro v hv s0 hx
        rw [stepVals_eq_map] at hv
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hv
        simp [rubym, var_run, Env.lookup_of_lookup hx, lit_run h10, liftE, evalBinOp_mul (hfit n hn), g])
      { env := E0, out := st.out, heap := H, frames := E0 :: st.frames } rfl rfl (by simp [E0])
    have hcb := callBlockO_ok (st := ⟨E0, st.out, H, st.frames⟩) hrun hF'
    rw [hHl] at hcb hva
    refine ⟨_, hcb, ho, ?_⟩
    rw [hva, stepVals_eq_map, List.map_map]
    rfl
  obtain ⟨S2, hb, ho, ha⟩ := hb
  exact ⟨_, table_call (m := ArithSeq.«tenfold») rfl rfl hb, ho, ha⟩

end SpinelSem.Specs.ArithSeq
