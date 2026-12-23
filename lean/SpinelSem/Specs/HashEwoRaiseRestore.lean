import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoRaiseRestore
import SpinelSem.Specs.HashEwoBreakRestore
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/hash_ewo_raise_restore.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoRaiseRestore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoRaiseRestore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoRaiseRestore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoRaiseRestore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_raise_restore.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoRaiseRestore.program =
      { stdout := "nil\n4\n[5, -1]\n[]\n-1\n4\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)

/-- hash_ewo_raise_restore.rb のメソッド表。 -/
def hrrMs : Methods := [HashEwoRaiseRestore.«map_raise_add», HashEwoRaiseRestore.«count_raise_add»]

theorem hrrMs_free : EnumrFree hrrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hrrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#map&", "Hash#each_with_object", "Hash#each_with_object&",
      "Enumerator#%each_pack&"]) :
    NoDef hrrMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `map` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`map_raise_add(h, k)` は `r = nil` のあと、`r = h.each_with_object(k).map { |kv, m| raise IndexError if kv[1] > m; kv[1] }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `r` を返す。`map` は `enumr_map_stopsE_twoTX` に `hash_ewo_pack_stopsETX` を重ねる
（`B` と `X` を真にする）。利用者のブロックが例外で抜けたときも Hash の「動いている `each` の数」が呼び出しの前の 0 に戻っているので、
`h[k] = 0` は RuntimeError にならない（`hash_set`）。
-/

/-- **`map_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`map_raise_add(h, t)` は、
値が `t` より大きい組があれば nil を、なければ組の値を順に並べた新しい配列を返し、Hash は `t` に 0 を足したもの（`hashInsert`）になる。
例外で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem map_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hrrMs (k + 8) "map_raise_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 > t)) then v = .nil
        else ∃ p, v = .ref "Array" p ∧ arrGet st'.heap p = some (ps.map (fun q => .int q.2))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hrrMs (k + 7)
  have hb : ∃ v S2, denote T HashEwoRaiseRestore.«map_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 > t)) then v = .nil
          else ∃ p, v = .ref "Array" p ∧ arrGet S2.heap p = some (ps.map (fun q => .int q.2))) := by
    rw [HashEwoRaiseRestore.Code.«map_raise_add_eq»]
    let E1 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoRaiseRestore.Code.«map_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hrrMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) hrrMs_free (hrrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 > t) ∧ vs = (ps.take i).map (fun q => .int q.2)
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ q ∈ ps, q.2 > t
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun j => False ∨ j = H1.length) (k := k + 2)
      (b := n0) (a := pa) (L0 := H1.length + 1) (c := c) (h := H1 ++ [.arr []])
      (hrrMs_nodef _ (by simp)) (hrrMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_twoTX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hrrMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp)
      { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h) ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hJ, hvs⟩ _ _ hR
        obtain ⟨p, q, kv, hkv, rfl, hpL, hqL, hp, hq⟩ := hR
        have hi : i < ps.length := by
          have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
        have hkv' : kv = (.int ps[i].1, .int ps[i].2) := by
          simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
        subst hkv'
        let Ex : Env := (E1.set "kv" (.ref "Array" q)).set "m" (.int t)
        have hbind : bindParams E1 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hres : restoreVars E1 ["kv", "m"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E1, Env.set, Env.lookup]
        simp only [hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : ps[i].2 > t
        · right; right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, _, List.getElem_mem hi, hgt⟩⟩
          show restoreVars E1 ["kv", "m"] Ex :: st.frames = E1 :: st.frames
          rw [hres]
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_, ?_⟩
          · show restoreVars E1 ["kv", "m"] Ex :: st.frames = E1 :: st.frames
            rw [hres]
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hgt
          · rw [hvs, List.take_add_one, List.getElem?_eq_getElem hi]
            simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hJn, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, q, hq, hgt⟩, hX⟩ |
      ⟨d', w, rfl, -, ⟨⟨_, he⟩, _⟩, _⟩
    · have hall : ps.any (fun q => decide (q.2 > t)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "r" (.ref "Array" H1.length)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.ref "Array" H1.length)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.ref "Array" H1.length), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        rw [arrGet_set_ne (by simp [H1]; omega), hget, hvs, List.take_of_length_le (by simp [hel])]
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : ps.any (fun q => decide (q.2 > t)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hgt⟩
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd (hX trivial) (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E1, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEwoRaiseRestore.«map_raise_add») rfl rfl hb, ho, hg, hv⟩

/-!
### `count` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`count_raise_add(h, k)` は `c = -1` のあと、`c = h.each_with_object(k).count { |kv, m| raise IndexError if kv[1] > m; kv[1] > 0 }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `c` を返す。`count` は `enumr_count_twoTX` に `hash_ewo_pack_stopsETX` を重ねる。
-/

/-- **`count_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`count_raise_add(h, t)` は、値が `t` より大きい組があれば -1、なければ値が正の組の数を返し、Hash は `t` に 0 を足したもの
（`hashInsert`）になる。例外で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと
（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem count_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ps.length < 9223372036854775807) :
    ∃ st', table hrrMs (k + 8) "count_raise_add" [.ref "Hash" pa, .int t] c st =
      (.ok (.int (if ps.any (fun q => decide (q.2 > t)) then -1 else ((ps.filter (fun q => decide (q.2 > 0))).length : Int))),
        st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table hrrMs (k + 7)
  have hb : ∃ S2, denote T HashEwoRaiseRestore.«count_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (.int (if ps.any (fun q => decide (q.2 > t)) then -1
          else ((ps.filter (fun q => decide (q.2 > 0))).length : Int))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwoRaiseRestore.Code.«count_raise_add_eq»]
    let E1 : Env := [("c", Value.int (-1)), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoRaiseRestore.Code.«count_raise_add», rescueM, RubyM.bind_run, var_run, assign_run,
      lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1))]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "c" (.int (-1)) = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hrrMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) hrrMs_free (hrrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 > t) ∧ m = ((ps.take i).filter (fun q => decide (q.2 > 0))).length
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ q ∈ ps, q.2 > t
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hrrMs_nodef _ (by simp)) (hrrMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := k + 2) (a := n0) (h := H1)
      (hrrMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      (fun j hj => fits_of_or (hmode.imp id (fun h => ⟨by omega, by simp [hel] at hj; omega⟩)))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun e s H h _ _ => h)
      ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : ps[i].2 > t
        · right; right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, _, List.getElem_mem hi, hgt⟩⟩
          simp [restoreVars, E1, List.lookup, List.filter]
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_array,
            show ("kv" == "m") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, E1, List.lookup, List.filter], ?_, ?_⟩
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hgt
          · rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append, hm]
            by_cases hpos : ps[i].2 > 0
            · simp only [decide_eq_true hpos, ↓reduceIte, List.filter_cons, List.filter_nil,
                List.length_append, List.length_singleton]
            · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                List.filter_nil, List.append_nil])
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hJn, hm⟩ | ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, q, hq, hgt⟩, hX⟩ |
      ⟨d', w, rfl, -, ⟨⟨_, he⟩, _⟩, _⟩
    · have hall : ps.any (fun q => decide (q.2 > t)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      rw [List.take_of_length_le (by simp [hel])] at hm
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd hu id (hashGet_append_left hh)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "c" (.int m)) = some (.ref "Hash" pa) := by simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "c" (.int m)) = some (.int t) := by simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E1.set "c" (.int m), out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      simp only [hall, Bool.false_eq_true, ↓reduceIte, hm]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : ps.any (fun q => decide (q.2 > t)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hgt⟩
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd (hX trivial) id (hashGet_append_left hh)
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E1, List.lookup]
      simp only [hany, ↓reduceIte]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoRaiseRestore.«count_raise_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoRaiseRestore
