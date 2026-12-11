import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeAllNoneBreak
import SpinelSem.RangeWiChunkLemmas
import SpinelSem.Specs.EnumrAllNoneBreak

/-!
# tests/programs/range_all_none_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeAllNoneBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeAllNoneBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeAllNoneBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeAllNoneBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_all_none_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeAllNoneBreak.program =
      { stdout := "true\nfalse\n3\n3\ntrue\nfalse\ntrue\nfalse\nnil\nfalse\ntrue\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrTwoApply (wiR_seq_get)
open SpinelSem.Specs.EnumrAllNoneBreak (breakPredVal firstStopVal firstStopVal_of_none firstStopVal_of_some)

/-- range_all_none_break.rb のメソッド表。 -/
def ranMs : Methods := [RangeAllNoneBreak.«range_ewi_all_ne», RangeAllNoneBreak.«range_wi_none_eq»]

theorem ranMs_free : EnumrFree ranMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ranMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Range#each_with_index", "Range#each", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#%each_pack&"]) :
    NoDef ranMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Range の `each_with_index` の Enumerator の `all?` を利用者の `break` で抜ける

`range_ewi_all_ne(lo, hi, t, u)` は `(lo..hi).each_with_index.all? { |x, i| break i if x > t; x != u }`。Range の `each_with_index` の
Enumerator の `%each_pack`（`range_ewi_pack_stopsE`）を `enumr_pred_twoTXB` に重ねる（Specs/EnumrAllNoneBreak の
`ewi_all_below_call` の Range 版）。
-/

/-- `range_ewi_all_ne` で止まる位置: 要素が `t` より大きいか、`u` と等しい。 -/
def ewiAllNeStop (lo t u : Int) (j : Nat) : Bool := decide (lo + j > t) || decide (lo + j = u)

/-- **`range_ewi_all_ne` の仕様**: `range_ewi_all_ne(lo, hi, t, u)` は、Range `lo..hi` の要素を先頭から見て、`t` より大きい要素にも
`u` と等しい要素にも出会わなければ true を、先に `t` より大きい要素に出会えばその添字を（`break i`）、先に `u` と等しい要素に
出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewi_all_ne_call (k : Nat) (lo hi t u : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ st', table ranMs (k + 8) "range_ewi_all_ne" [.int lo, .int hi, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun j => .int j)), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ranMs (k + 7)) RangeAllNoneBreak.«range_ewi_all_ne».body c
        { st with env := ["lo", "hi", "t", "u"].zip [Value.int lo, .int hi, .int t, .int u] } =
        (.ok (breakPredVal (rangeLen lo hi false) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun j => .int j)), S2) ∧ S2.out = st.out := by
    rw [RangeAllNoneBreak.Code.«range_ewi_all_ne_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeAllNoneBreak.Code.«range_ewi_all_ne», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := ranMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := { st with env := E0 }) ranMs_free (ranMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, ewiAllNeStop lo t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, (∀ j < i, ewiAllNeStop lo t u j = false) ∧ ¬ lo + i > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int i) ∧ (∀ j < i, ewiAllNeStop lo t u j = false) ∧ lo + i > t
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (p := H1.length) (c := c) (h := H1)
        ranMs_free id hA.obj hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (ranMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < L := by simpa using hi
        rw [rangeVals_getElem]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "x") E0 = E0 := by
          simp [E0, List.filter]
        simp only [hEf, show ("x" == "i") = false by decide, show ("t" == "i") = false by decide,
          show ("t" == "x") = false by decide,
          E0, List.lookup, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide,
          show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : lo + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
            show ("u" == "i") = false by decide, show ("u" == "x") = false by decide,
            show ("u" == "lo") = false by decide, show ("u" == "hi") = false by decide,
            show ("u" == "t") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_ne, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : lo + (j : Int) ≠ u := fun hc => by simp [hc] at ht
              simp [ewiAllNeStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiL, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiL, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun j => .int j) = .bool true := firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun j => .int j) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiL hpre (by simp [ewiAllNeStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (lo + j > t)) (fun j => decide (lo + j = u)) true (fun j => .int j) = .int i := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiL hpre (by simp [ewiAllNeStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeAllNoneBreak.«range_ewi_all_ne») rfl rfl hb, ho⟩

/-!
### Range の `each` の Enumerator の `with_index(1)` の Enumerator の `none?` を利用者の `break` で抜ける

`range_wi_none_eq(lo, hi, t, u)` は `(lo..hi).each.with_index(1).none? { |x, i| break nil if i > t; x == u }`。
`with_index(1)` の Enumerator の `%each_pack`（`range_wi_chunkStopsE`）を `enumr_pred_twoTXB` に重ねる（Specs/EnumrAllNoneBreak の
`wi_none_fixed_call` の Range 版）。
-/

/-- `range_wi_none_eq` で止まる位置: 1 から数えた番号が `t` より大きいか、要素が `u` と等しい。 -/
def wiNoneEqStop (lo t u : Int) (j : Nat) : Bool := decide (1 + j > t) || decide (lo + j = u)

/-- **`range_wi_none_eq` の仕様**: `range_wi_none_eq(lo, hi, t, u)` は、Range `lo..hi` の要素を 1 から数えた番号と組にして先頭から見て、
番号が `t` より大きくなる前に `u` と等しい要素に出会えば false を、出会う前に番号が `t` より大きくなれば nil を（`break nil`）、
どちらもなければ true を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、番号が整数の
モードに収まること。 -/
theorem range_wi_none_eq_call (k : Nat) (lo hi t u : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel)
    (hoff : ∀ j : Nat, j ≤ rangeLen lo hi false → Fits c.mode (1 + j)) :
    ∃ st', table ranMs (k + 8) "range_wi_none_eq" [.int lo, .int hi, .int t, .int u] c st =
      (.ok (breakPredVal (rangeLen lo hi false) (fun j => decide (1 + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil)), st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ranMs (k + 7)) RangeAllNoneBreak.«range_wi_none_eq».body c
        { st with env := ["lo", "hi", "t", "u"].zip [Value.int lo, .int hi, .int t, .int u] } =
        (.ok (breakPredVal (rangeLen lo hi false) (fun j => decide (1 + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil)), S2) ∧ S2.out = st.out := by
    rw [RangeAllNoneBreak.Code.«range_wi_none_eq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)]
    simp only [RangeAllNoneBreak.Code.«range_wi_none_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("lo", Value.int lo), ("hi", Value.int hi), ("t", Value.int t), ("u", Value.int u)] : Env) = E0
      from rfl]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    simp only [hlo, hhi, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := ranMs) (k := k + 5) (lo := lo) (up := hi) (x := false)
      (c := c) (st := { st with env := E0 }) ranMs_free (ranMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := ranMs) (k := k + 5) (b := n0) (off := 1) (c := c)
      (st := { st with env := E0, heap := H1 }) ranMs_free (ranMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [heach]
    simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L := rangeLen lo hi false
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, wiNoneEqStop lo t u j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, (∀ j < i, wiNoneEqStop lo t u j = false) ∧ ¬ 1 + (i : Int) > t ∧ lo + i = u
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, wiNoneEqStop lo t u j = false) ∧ 1 + (i : Int) > t
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_wi_chunkStopsE (W := fun _ => False) (k := k + 2) (a := w) (b := n0) (off := 1) (c := c) (h := H2)
        ranMs_free (ranMs_nodef _ (by simp)) hfuel hoff)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := k + 2) (a := w) (h := H2) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (ranMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, fsA, hfA2, hrA, hmA⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := wiR_seq_get hR hp
        have hi' : i < L := by simpa using hi
        rw [rangeVals_getElem]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        have hEf : List.filter (fun a => a.fst != "i" && a.fst != "x") E0 = E0 := by
          simp [E0, List.filter]
        simp only [hEf, show ("t" == "i") = false by decide, show ("t" == "x") = false by decide,
          E0, List.lookup, show ("t" == "lo") = false by decide, show ("t" == "hi") = false by decide,
          show ("t" == "t") = true by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', rfl, hJ, hgt⟩⟩
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
            show ("u" == "i") = false by decide, show ("u" == "x") = false by decide,
            show ("u" == "lo") = false by decide, show ("u" == "hi") = false by decide,
            show ("u" == "t") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', hJ, hgt, ?_⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ lo + (j : Int) = u := fun hc => by simp [hc] at ht
              simp [wiNoneEqStop]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hiL, hpre, hgt, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiL, he, hpre, hgt⟩, -⟩
    · have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (1 + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .bool true := firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (1 + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiL hpre (by simp [wiNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      have hval : breakPredVal (rangeLen lo hi false) (fun j => decide (1 + j > t)) (fun j => decide (lo + j = u)) true (fun _ => .nil) = .nil := by
        rw [breakPredVal]; erw [firstStopVal_of_some hiL hpre (by simp [wiNoneEqStop]; omega)]
        simp [hgt]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeAllNoneBreak.«range_wi_none_eq») rfl rfl hb, ho⟩

end SpinelSem.Specs.RangeAllNoneBreak
