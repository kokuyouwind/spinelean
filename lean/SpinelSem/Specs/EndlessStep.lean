import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessStep
import SpinelSem.EndlessStepLemmas
import SpinelSem.EndlessAseqLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/endless_step.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessStep.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessStep.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessStep.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessStep

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_step.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessStep.program =
      { stdout := "13\n20\n3\n22\n30\n0\n[1, 3, 5, 7, 9]\n[]\n[1, 3, 5, 7]\n[5, 2, -1]\n[]\nInfinity\nInfinity\n[1, 5, 9]\n[1, 2, 3]\n[1.0, 2.0, 3.0]\n[2.0, 2.5, 3.0]\n[3, 1, -1, -3]\n70\nstep can't be 0\nstep can't be 0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `first_over` — ブロックつきの終わりのない `step` を `break` で止める

`a.step(nil, s) { |x| break x if x > lim }`（`s > 0`）は `lim` をはじめて越える `a + i * s` を返す。添字は `overIdx`
（`a > lim` なら 0、ほかは `(lim - a) / s + 1`）。CRuby は Fixnum の範囲を越えると値が壊れる（意味論の対象外）ので、
そこまでの値が範囲に収まることを前提にする（`inf_step_breaks`）。
-/

/-- `lim` をはじめて越える `a + i * s` の添字 `i`（`s > 0`）。 -/
def overIdx (a s lim : Int) : Nat := if lim < a then 0 else ((lim - a) / s + 1).toNat

/-- `overIdx` の性質: それより前の値は `lim` を越えず、その値は越える。 -/
theorem overIdx_spec (a s lim : Int) (hs : 0 < s) : (∀ i : Nat, i < overIdx a s lim → ¬ (lim < a + i * s)) ∧ lim < a + (overIdx a s lim) * s := by
  unfold overIdx
  split
  · constructor
    · intro i hi; simp at hi
    · simp; omega
  · rename_i h
    constructor
    · intro i hi
      have : (i : Int) < (lim - a) / s + 1 := by omega
      have h2 : (i : Int) ≤ (lim - a) / s := by omega
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hs)
      have h4 := Int.ediv_mul_le (lim - a) (Int.ne_of_gt hs)
      omega
    · have h0 : 0 ≤ (lim - a) / s + 1 := by have := Int.ediv_nonneg (a := lim - a) (b := s) (by omega) (by omega); omega
      rw [Int.toNat_of_nonneg h0]
      have := Int.lt_ediv_add_one_mul_self (lim - a) hs
      have he : ((lim - a) / s + 1) * s = (lim - a) / s * s + s := by rw [Int.add_mul, Int.one_mul]
      omega

/-- **`first_over` の呼び出しの仕様**: `first_over(a, s, lim)`（`s > 0`）は、`a + i * s` のうち `lim` をはじめて越える値
`a + overIdx a s lim * s` を返し、状態を変えない。どちらのモードでも同じ（値が Fixnum の範囲に収まれば Spinel モードでもあふれない）。 -/
theorem first_over_call (ms : Methods) (hf : ms.find? "first_over" = some EndlessStep.«first_over») (a s lim : Int) (k : Nat)
    (c : Ctx) (st : St) (hs : 0 < s) (hfa : fixnumOk a = true) (hfs : fixnumOk s = true)
    (hfix : ∀ i ≤ overIdx a s lim, fixnumOk (a + i * s) = true) (hfuel : overIdx a s lim < c.fuel) :
    table ms (k + 1) "first_over" [.int a, .int s, .int lim] c st = (.ok (.int (a + overIdx a s lim * s)), st) := by
  let E : Env := [("a", .int a), ("s", .int s), ("lim", .int lim)]
  refine table_call_pure' (m := EndlessStep.«first_over») hf rfl ?_
  rw [EndlessStep.Code.«first_over_eq»]
  have hp : EndlessStep.«first_over».params = ["a", "s", "lim"] := rfl
  simp -implicitDefEqProofs only [EndlessStep.Code.«first_over», RubyM.bind_run, var_run, bindO_ok, hp, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons]
  simp -implicitDefEqProofs only [ite_true]
  let S : St := { env := E, out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["x"] ["x"] (do
            let __do_lift ← var "x"
            let __do_lift_1 ← var "lim"
            let __do_lift ← binop BinOp.gt __do_lift __do_lift_1
            if __do_lift.truthy = true then do
                let __do_lift ← var "x"
                breakM __do_lift
              else pure Value.nil)).run ws c s'
  have key := (overIdx_spec a s lim hs)
  have hstep : ∀ i s', i ≤ overIdx a s lim → s' = S →
      (i < overIdx a s lim ∧ ∃ v s'', blk [.int (a + i * s)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', blk [.int (a + i * s)] s' = (.error (.brk v), s'') ∧ (v = .int (a + overIdx a s lim * s) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hlt : i < overIdx a s lim
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := key.1 i hlt
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup, evalBinOp_gt, hng]
    · right
      have hi' : i = overIdx a s lim := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup, evalBinOp_gt, key.2, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := inf_step_breaks (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S)
    (fun _ s' => s' = S) (fun v s'' => v = .int (a + overIdx a s lim * s) ∧ s''.out = st.out ∧ s''.heap = st.heap)
    (overIdx a s lim) (by omega) hfa hfs hfix hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-!
### `kw_sum` — キーワード引数の `step` にブロックを渡す

`a.step(to: b, by: s) { |x| t += x }` は位置の引数の `a.step(b, s) { ... }` と同じ（`step_kw_to_by`）で、値は
`stepInts a b false s`（`step_inv`）。
-/

/-- `stepInts a b false s` のはじめの `i` 個の和。 -/
def kwPsum (a b s : Int) (i : Nat) : Int := ((stepInts a b false s).take i).sum

/-- **`kw_sum` の呼び出しの仕様**: `kw_sum(a, b, s)`（`s ≠ 0`）は `a.step(b, s)` が渡す値（`stepInts a b false s`）の和を返し、
状態を変えない。Spinel モードでは途中の和がどれも収まること。 -/
theorem kw_sum_call (ms : Methods) (hf : ms.find? "kw_sum" = some EndlessStep.«kw_sum») (a b s : Int) (k : Nat)
    (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfit : ∀ i ≤ (stepInts a b false s).length, Fits c.mode (kwPsum a b s i))
    (hfuel : (stepInts a b false s).length < c.fuel) :
    table ms (k + 1) "kw_sum" [.int a, .int b, .int s] c st = (.ok (.int (stepInts a b false s).sum), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let n := (stepInts a b false s).length
  let S : Nat → St := fun i =>
    { env := [("t", .int (kwPsum a b s i)), ("a", .int a), ("b", .int b), ("s", .int s)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["x"] ["x"] (do assign "t" (← binop .add (← var "t") (← var "x")))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.int a) "%step_kw" [.sym "to", .int b, .sym "by", .int s] (S 0) =
      (.ok (.int a), S n) := by
    rw [step_kw_to_by]
    have hstep : ∀ i, i < (stepVals a b false s).length → ∀ s', s' = S i → ∃ v s'',
        blk [.int (a + i * s)] s' = (.ok v, s'') ∧ s'' = S (i + 1) := by
      intro i hi s' hs'
      subst hs'
      have hi' : i < (stepInts a b false s).length := by simpa using hi
      have hsum : kwPsum a b s (i + 1) = kwPsum a b s i + (a + i * s) := by
        simp -implicitDefEqProofs only [kwPsum]
        rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi', stepInts_getElem]
        simp
      have hadd : Fits c.mode (kwPsum a b s i + (a + i * s)) := hsum ▸ hfit (i + 1) (by omega)
      refine ⟨.int (kwPsum a b s (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, hsum]
    obtain ⟨s', h, hs'⟩ := step_inv (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S 0) hs (fun i s' => s' = S i) hstep
      (by simpa using hfuel) rfl
    rw [h, hs']
    simp [n]
  refine table_call_pure (m := EndlessStep.«kw_sum») (S n) hf rfl ?_ rfl
  rw [EndlessStep.Code.«kw_sum_eq»]
  have hs0 : ({ env := Env.set [("a", Value.int a), ("b", Value.int b), ("s", Value.int s)] "t" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, kwPsum]
  have hp : EndlessStep.«kw_sum».params = ["a", "b", "s"] := rfl
  simp -implicitDefEqProofs only [EndlessStep.Code.«kw_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, Env.lookup_cons]), bindO_ok, symLit_run, bindO_ok,
    hv "b" (.int b) (by simp [S, Env.lookup_cons]), bindO_ok, symLit_run, bindO_ok,
    hv "s" (.int s) (by simp [S, Env.lookup_cons]), bindO_ok, sendBlock_int, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, kwPsum, n]
  rw [show (aseqIntSize a b s false).toNat = (stepInts a b false s).length by simp, List.take_length]


/-!
### `odds_kw` — ブロックなしのキーワード引数の `step` の `to_a`

`1.step(by: 2, to: n)` は位置の引数の `1.step(n, 2)` と同じ ArithmeticSequence を作り（`int_step_kw_by_to`）、その `to_a` は
`stepVals 1 n false 2`（`enumr_aseq_to_a`）。
-/

/-- endless_step.rb のメソッド表。 -/
def esMs : Methods :=
  [EndlessStep.«first_over», EndlessStep.«kw_sum», EndlessStep.«odds_kw», EndlessStep.«first_k»]

theorem esMs_free : EnumrFree esMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Integer#%step_kw", "Enumerator#to_a", "Enumerator#%each_pack&",
    "Array#%aseq_y&", "Enumerator#first"]) :
    NoDef esMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`odds_kw` の呼び出しの仕様**: `odds_kw(n)` は新しい配列を返し、その中身は `1, 3, 5, ...` を `n` を越えないところまで
並べたもの（`stepVals 1 n false 2`。位置の引数の `1.step(n, 2).to_a` と同じ）。 -/
theorem odds_kw_call (k : Nat) (n : Int) (c : Ctx) (st : St) (hfuel : (stepVals 1 n false 2).length < c.fuel) :
    ∃ st', table esMs (k + 6) "odds_kw" [.int n] c st = (.ok (.ref "Array" (st.heap.length + 2)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 2) = some (stepVals 1 n false 2) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table esMs (k + 5)) EndlessStep.«odds_kw».body c
      { st with env := ["n"].zip [Value.int n] } = (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 2) = some (stepVals 1 n false 2) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessStep.Code.«odds_kw_eq»]
    have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
    have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
    simp -implicitDefEqProofs only [EndlessStep.Code.«odds_kw», RubyM.bind_run, var_run, bindO_ok, lit_run hc1, lit_run hc2, symLit_run]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("n" == "n") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_kw_by_to (k := k + 2) (a := 1) (b := n) (s := 2) (c := c)
      (st := { st with env := ["n"].zip [Value.int n] }) esMs_free (esMs_nodef _ (by simp)) (esMs_nodef _ (by simp))
      (by decide)
    simp -implicitDefEqProofs only [List.zip, List.zipWith] at hd hes
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int 1, Value.int 1, Value.int n, Value.int 2, Value.bool false], HeapObj.fields fs]
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have hw : arrGet H st.heap.length = some [.int 1, .int 1, .int n, .int 2, .bool false] := by simp [H, arrGet]
    obtain ⟨s', hrun, -, ho, hva, hu⟩ := enumr_aseq_to_a (k := k) (h := H) (r := .int 1) (a' := 1) (b := n) (s := 2) (x := false)
      (esMs_nodef _ (by simp)) (esMs_nodef _ (by simp)) (esMs_nodef _ (by simp)) (by simp [H]) (by simp [H]) hf hrecv hmeth hw
      (.inl ⟨rfl, rfl⟩) (by decide) hfuel { st with env := [("n", Value.int n)], heap := H } rfl
    rw [hHl] at hrun hva hu
    refine ⟨s', hrun, ho, hva, ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int 1, Value.int 1, Value.int n, Value.int 2, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessStep.«odds_kw») rfl rfl hb, ho, hq, hu⟩

/-!
### `first_k` — 終わりのない ArithmeticSequence の `first(k)`

`a.step(nil, s).first(k)`（`k ≥ 1`）は、終わりのない列のはじめの `k` 個 `a, a + s, ..., a + (k - 1) * s` の新しい配列を返す
（`int_step_inf_aseq` で列を作り、`enumr_aseq_inf_first` で `first(k)` を開く）。`first(k)` は `k` 個目を受け取ったところで
`break` するので、終わりのない `%each_pack`（`PackUntilW`）でも止まる。値は Fixnum の範囲に収まること（CRuby が C の long で
足すため）。
-/

/-- **`first_k` の呼び出しの仕様**（`k ≥ 1`、`s ≠ 0`）: `first_k(a, s, k)` は新しい配列を返し、その中身は
`a + i * s`（`i < k`）。出力は変えず、ヒープは末尾に足すだけ。どちらのモードでも同じ。 -/
theorem first_k_call (kk : Nat) (a s : Int) (n : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i < n, fixnumOk (a + i * s) = true)
    (hn : 0 < n) (hfuel : n ≤ c.fuel) :
    ∃ st', table esMs (kk + 6) "first_k" [.int a, .int s, .int n] c st = (.ok (.ref "Array" (st.heap.length + 2)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 2) = some ((List.range n).map (fun i => .int (a + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table esMs (kk + 5)) EndlessStep.«first_k».body c
      { st with env := ["a", "s", "k"].zip [Value.int a, Value.int s, Value.int n] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 2) = some ((List.range n).map (fun i => .int (a + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessStep.Code.«first_k_eq»]
    simp -implicitDefEqProofs only [EndlessStep.Code.«first_k», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := kk + 3) (a := a) (s := s) (c := c)
      (st := { st with env := ["a", "s", "k"].zip [Value.int a, Value.int s, Value.int n] }) esMs_free
      (esMs_nodef _ (by simp)) hs
    simp -implicitDefEqProofs only [List.zip, List.zipWith] at hd hes
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [methodKey, show ("Enumerator" ++ "#" ++ "first") = "Enumerator#first" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    obtain ⟨s', hrun, -, ho, hva, hu⟩ := enumr_aseq_inf_first (k := kk) (st := { st with
        env := [("a", Value.int a), ("s", Value.int s), ("k", Value.int n)], heap := H })
      esMs_free (esMs_nodef _ (by simp)) (esMs_nodef _ (by simp)) hf hrecv hmeth hw hs hfa hfs hfix hn hfuel
    simp -implicitDefEqProofs only [hHl] at hrun hva hu
    refine ⟨s', hrun, ho, hva, ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessStep.«first_k») rfl rfl hb, ho, hq, hu⟩

end SpinelSem.Specs.EndlessStep
