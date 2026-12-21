import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEachPredUniqRaise
import SpinelSem.EnumrOnePredUniqLemmas
import SpinelSem.Specs.HashEnumrLookupSelect
import SpinelSem.Specs.HashEwoPredRaise
import SpinelSem.Specs.HashEwoSelectUniqRestore

/-!
# tests/programs/hash_each_pred_uniq_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEachPredUniqRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEachPredUniqRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEachPredUniqRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEachPredUniqRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_each_pred_uniq_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEachPredUniqRaise.program =
      { stdout := "nil\n4\ntrue\nfalse\nfalse\n[[1, 5], [4, 1]]\n4\nnil\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs)
open SpinelSem.Specs.HashEnumrLookupSelect (assocR_int)
open SpinelSem.Specs.HashEwoPredRaise (find?_of_take stopQ anyRaiseVal)
open SpinelSem.Specs.EwoUniqSelect (uniq_bool_pairs_length)

/-- hash_each_pred_uniq_raise.rb のメソッド表。 -/
def hpuMs : Methods := [HashEachPredUniqRaise.«any_raise_add», HashEachPredUniqRaise.«uniq_raise_add»]

theorem hpuMs_free : EnumrFree hpuMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hpuMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Enumerator#uniq&", "Hash#each", "Enumerator#%each_pack&"]) :
    NoDef hpuMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `any?` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`any_raise_add(h, k)` は `found = nil` のあと、`found = h.each.any? { |kv| raise IndexError if kv[1] < 0; kv[1] > k }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `found` を返す。`any?` は `enumr_pred_TX`（値を1つ渡す Enumerator）に
`hash_enum_chunkStopsETX` を重ねる（`B` と `X` を真にする）。途中で止まったときも例外で抜けたときも Hash の「動いている `each` の数」が
0 に戻っているので、`h[k] = 0` は RuntimeError にならない。
-/

/-- **`any_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`any_raise_add(h, t)` は、
組を順に見て、負か `t` より大きい組がなければ false を、最初のそのような組が負なら nil を、`t` より大きければ true を返し（`anyRaiseVal`）、
Hash は `t` に 0 を足したもの（`hashInsert`）になる。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem any_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table hpuMs (k + 8) "any_raise_add" [.ref "Hash" pa, .int t] c st = (.ok (anyRaiseVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table hpuMs (k + 7)
  have hb : ∃ S2, denote T HashEachPredUniqRaise.«any_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (anyRaiseVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEachPredUniqRaise.Code.«any_raise_add_eq»]
    let E1 : Env := [("found", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEachPredUniqRaise.Code.«any_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "found" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh]
    obtain ⟨fs1, hewo, hf1, hr1, hm1⟩ := hash_each_enumr (ms := hpuMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) hpuMs_free (hpuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ q ∈ ps.take i, stopQ t q = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ¬ ps[i].2 < 0 ∧ ps[i].2 > t
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ps[i].2 < 0
    have hpack := hash_enum_chunkStopsETX (B := True) (X := True) (W := fun _ => False) (k := k + 4) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hpuMs_nodef _ (by simp)) id id hf1 hr1 hm1
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TX (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hpuMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨q, hi, rfl, -, hq⟩ := assocR_int hR
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs_one, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, i, hi, hJ, hneg⟩⟩
          simp [restoreVars, E1, List.lookup]
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok, List.lookup]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hJ, hneg, ?_⟩
            by_cases hg : ps[i].2 > t
            · exact hg
            · simp [show ¬ (t < ps[i].2) from hg] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ?_⟩
            intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · by_cases hg : ps[i].2 > t
              · simp [show t < ps[i].2 from hg] at ht
              · simp [stopQ, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (intPairs ps, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, hgt⟩ |
      ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, i, hi, hpre, hneg⟩, hX⟩
    · have hval : anyRaiseVal ps t = .bool false := by
        have : ps.find? (stopQ t) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simpa using hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simp [anyRaiseVal, this]
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "found" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "found" (.bool false)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "found" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : anyRaiseVal ps t = .bool true := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hgt])
        simp [anyRaiseVal, this, hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, rescueO, Bool.not_false]
      have l1 : List.lookup "h" (E1.set "found" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "found" (.bool true)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "found" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hval : anyRaiseVal ps t = .nil := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hneg])
        simp [anyRaiseVal, this, hneg]
      have hg1 := hg0 _ (hX trivial)
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E1, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEachPredUniqRaise.«any_raise_add») rfl rfl hb, ho, hg⟩


/-!
### `uniq` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`uniq_raise_add(h, k)` は `r = h.each.uniq { |kv| raise IndexError if kv[1] < 0; kv[0] > k }` を `rescue IndexError` で囲み、
`h[k] = 0` を実行して `r` を返す。`uniq` は `enumr_uniq_TX` に `hash_enum_chunkStopsETX` を重ねる。
-/

/-- **`uniq_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がないとき、`uniq_raise_add(h, t)` は、
負の値の組があれば nil を、なければ「キーが `t` より大きいか」で分けて最初の組だけを残した配列（長さは `uniqByL` と同じ）を返す。
Hash は `t` に 0 を足したものになる。出力は変えない。 -/
theorem uniq_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hpuMs (k + 8) "uniq_raise_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
        else ∃ p xs, v = .ref "Array" p ∧ arrGet st'.heap p = some xs ∧
          xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hpuMs (k + 7)
  have hb : ∃ v S2, denote T HashEachPredUniqRaise.«uniq_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
          else ∃ p xs, v = .ref "Array" p ∧ arrGet S2.heap p = some xs ∧
            xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
    rw [HashEachPredUniqRaise.Code.«uniq_raise_add_eq»]
    let E0 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEachPredUniqRaise.Code.«uniq_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E0 := by
      simp [E0, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [Env.lookup, hlh]
    obtain ⟨fs1, hewo, hf1, hr1, hm1⟩ := hash_each_enumr (ms := hpuMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) hpuMs_free (hpuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 < 0) ∧ Z.map Prod.snd = (ps.take i).map (fun p => Value.bool (decide (p.1 > t)))
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 < 0
    have hpack := hash_enum_chunkStopsETX (B := True) (X := True)
      (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4) (b := n0)
      (a := pa) (L0 := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (hpuMs_nodef _ (by simp)) (by simp [H1]; omega) (by simp [H1]; omega)
      (fieldsGet_append_list hf1 _) hr1 hm1 (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_TX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hpuMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i Z s e h => h) (fun i Z s H h _ => h) (fun e s H h _ _ => h) (fun i Z s j o h _ => h)
      ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil Z s v ⟨ho, hfr, hJ, hZ⟩ _ hR
        obtain ⟨q, hi, rfl, -, hq⟩ := assocR_int hR
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs_one, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; right
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, _, List.getElem_mem hi, hneg⟩⟩
          simp [restoreVars, E0, List.lookup, List.filter]
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
          simp only [bindO_ok, List.lookup]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho,
            by simp [restoreVars, E0, List.lookup, List.filter], ?_, ?_⟩
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hneg
          · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi]
            simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, hu, ho, hfr, hJn, hZ⟩ |
      ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, q, hq, hneg⟩, hX⟩ | ⟨d', w, rfl, -, ⟨⟨_, he⟩, _⟩, _⟩
    · have hall : ps.any (fun q => decide (q.2 < 0)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd hu id (hashGet_append_left hh)
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" (H1.length + 1)), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, by rw [arrGet_set_ne (by simp [H1]; omega)]; exact hZa, ?_⟩
        rw [List.length_map, uniq_bool_pairs_length (fun p : Int × Int => decide (p.1 > t)) Z ps
          (by rw [hZ, List.take_of_length_le (by simp [hel])])]
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : ps.any (fun q => decide (q.2 < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hneg⟩
      have hcb := callBlockO_exc (st := ⟨E0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd (hX trivial) id (hashGet_append_left hh)
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E0, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEachPredUniqRaise.«uniq_raise_add») rfl rfl hb, ho, hg, hv⟩

end SpinelSem.Specs.HashEachPredUniqRaise
