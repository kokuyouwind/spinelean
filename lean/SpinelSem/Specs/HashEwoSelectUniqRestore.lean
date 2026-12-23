import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoSelectUniqRestore
import SpinelSem.Specs.HashEwoRaiseRestore

/-!
# tests/programs/hash_ewo_select_uniq_restore.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoSelectUniqRestore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoSelectUniqRestore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoSelectUniqRestore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoSelectUniqRestore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_select_uniq_restore.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoSelectUniqRestore.program =
      { stdout := "[[[1, 5], 4], [[3, 7], 4]]\n4\nnil\n[[[1, 5], 4], [[3, 7], 4]]\nnil\n[[[1, 5], 2], [[4, 1], 2]]\n4\nnil\n[[[1, 5], 2], [[4, 1], 2]]\nnil\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get filter_take_succ)
open SpinelSem.Specs.EwoUniqSelect (uniq_bool_pairs_length)

/-- hash_ewo_select_uniq_restore.rb のメソッド表。 -/
def hsuMs : Methods := [HashEwoSelectUniqRestore.«select_break_add», HashEwoSelectUniqRestore.«select_raise_add»,
  HashEwoSelectUniqRestore.«uniq_break_add», HashEwoSelectUniqRestore.«uniq_raise_add»]

theorem hsuMs_free : EnumrFree hsuMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hsuMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#select&", "Enumerator#uniq&", "Hash#each_with_object", "Hash#each_with_object&",
      "Enumerator#%each_pack&"]) :
    NoDef hsuMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 選んだ組の配列の中身は、Hash の番地への書き込みで崩れない。 -/
theorem selected_set_hash {H : Heap} {pa L0 : Nat} {o : HeapObj} {qs rs : List Nat} {es1 es2 : List (Value × Value)}
    (hpa : pa < L0) (hge : ∀ x ∈ qs ++ rs, L0 ≤ x) (h1 : PairsAt H qs es1) (h2 : PairsAt H rs es2) :
    PairsAt (H.set pa o) qs es1 ∧ PairsAt (H.set pa o) rs es2 :=
  ⟨PairsAt.mono_mem (fun x hx ys hg => by
      rw [arrGet_set_ne (by have := hge x (List.mem_append_left _ hx); omega)]; exact hg) h1,
    PairsAt.mono_mem (fun x hx ys hg => by
      rw [arrGet_set_ne (by have := hge x (List.mem_append_right _ hx); omega)]; exact hg) h2⟩

/-!
### `select` のブロックを `break` で抜けたあとに新しいキーを足す

`select_break_add(h, k)` は `r = h.each_with_object(k).select { |kv, m| break nil if kv[1] < 0; kv[1] > m }` のあとに `h[k] = 0` を
実行して `r` を返す。`select` は `enumr_select_stopsETX` に `hash_ewo_pack_stopsETX` を重ねる（`B` を真にする）。利用者のブロックが
`break` で抜けたときも Hash の「動いている `each` の数」が呼び出しの前の 0 に戻っているので、`h[k] = 0` は RuntimeError にならない
（`hash_set`）。集める値の不変条件は `hash_ewo_select_call` と同じ。
-/

/-- **`select_break_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`select_break_add(h, t)` は、値が負の組があれば nil を、なければ新しい配列を返す。その中身は番地の列 `qs` で、`qs` の中身は順に
`[組の配列, t]`、組の配列の番地の列 `rs` の中身は順に、値が `t` より大きい組 `[k, v]`。Hash は `t` に 0 を足したもの（`hashInsert`）に
なる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem select_break_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hsuMs (k + 8) "select_break_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
        else ∃ p qs rs, v = .ref "Array" p ∧ arrGet st'.heap p = some (qs.map (.ref "Array")) ∧
          PairsAt st'.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
          PairsAt st'.heap rs (intPairs (ps.filter (fun q => decide (q.2 > t))))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hsuMs (k + 7)
  have hb : ∃ v S2, denote T HashEwoSelectUniqRestore.«select_break_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
          else ∃ p qs rs, v = .ref "Array" p ∧ arrGet S2.heap p = some (qs.map (.ref "Array")) ∧
            PairsAt S2.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
            PairsAt S2.heap rs (intPairs (ps.filter (fun q => decide (q.2 > t))))) := by
    rw [HashEwoSelectUniqRestore.Code.«select_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSelectUniqRestore.Code.«select_break_add», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp -implicitDefEqProofs only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hsuMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hsuMs_free (hsuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L0 := H1.length + 1
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 < 0) ∧
      ∃ qs rs : List Nat, vs = qs.map (.ref "Array") ∧ (∀ x ∈ qs ++ rs, L0 ≤ x) ∧
        PairsAt s.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
        PairsAt s.heap rs (intPairs ((ps.take i).filter (fun p => decide (p.2 > t))))
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 < 0
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun j => False ∨ j = H1.length) (k := k + 2)
      (b := n0) (a := pa) (L0 := L0) (c := c) (h := H1 ++ [.arr []])
      (hsuMs_nodef _ (by simp)) (hsuMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsETX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (f := "select") builtinEnumTarget_enumrSelect (hsuMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp [L0]) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h)
      (fun i vs s H ⟨h0, h1, h2, qs, rs, h3, h4, h5, h6⟩ hu => ⟨h0, h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_left _ hx); simp [L0, H1] at this; omega) hg) h5,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_right _ hx); simp [L0, H1] at this; omega) hg) h6⟩)
      (fun e s H h _ _ => h)
      (fun i vs s o ⟨h0, h1, h2, qs, rs, h3, h4, h5, h6⟩ => ⟨h0, h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_left _ hq); simp [L0] at this; omega)]; exact hg) h5,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_right _ hq); simp [L0] at this; omega)]; exact hg) h6⟩)
      ⟨rfl, rfl, by simp, [], [], rfl, by simp, by simp [PairsAt], by simp [PairsAt, intPairs]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hJ, qs, rs, hvs, hge, hpa1, hpa2⟩ _ _ hR
        obtain ⟨p, q, kv, hkv, rfl, hpL, hqL, hp, hq⟩ := hR
        have hi : i < ps.length := by
          have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
        have hkv' : kv = (.int ps[i].1, .int ps[i].2) := by
          simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
        subst hkv'
        let Ex : Env := (E0.set "kv" (.ref "Array" q)).set "m" (.int t)
        have hbind : bindParams E0 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hres : restoreVars E0 ["kv", "m"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        simp -implicitDefEqProofs only [hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, _, List.getElem_mem hi, hneg⟩⟩
          show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hlm]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_, ?_⟩
          · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hneg
          · rw [filter_take_succ _ _ hi]
            by_cases hgt : ps[i].2 > t
            · refine ⟨qs ++ [p], rs ++ [q], ?_, ?_, ?_, ?_⟩
              · simp [hgt, hvs]
              · intro x hx
                simp -implicitDefEqProofs only [List.mem_append, List.mem_singleton] at hx
                rcases hx with (hx | rfl) | (hx | rfl)
                · exact hge x (List.mem_append_left _ hx)
                · exact hpL
                · exact hge x (List.mem_append_right _ hx)
                · exact hqL
              · simpa using hpa1.snoc (kv := (.ref "Array" q, .int t)) hp
              · simp -implicitDefEqProofs only [hgt, decide_true, ↓reduceIte, intPairs, List.map_append] at hpa2 ⊢
                exact hpa2.snoc (kv := (.int ps[i].1, .int ps[i].2)) hq
            · refine ⟨qs, rs, ?_, hge, hpa1, ?_⟩
              · simp [hgt, hvs]
              · simp -implicitDefEqProofs only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                exact hpa2)
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hJn, qs, rs, hvs, hge, hpa1, hpa2⟩ | ⟨_, _, _, -, ⟨he, -⟩, -⟩ |
      ⟨d', w, rfl, -, ⟨he, ho, hfr, q, hq, hneg⟩, hB⟩
    · have hall : ps.any (fun q => decide (q.2 < 0)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" H1.length)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" H1.length)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" H1.length), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [List.take_of_length_le (by simp [intPairs])] at hpa2
      obtain ⟨hpa1', hpa2'⟩ := selected_set_hash (o := .hash (hashInsert (intPairs ps) (.int t) (.int 0)) d 0)
        (show pa < L0 by simp [L0, H1]; omega) hge hpa1 hpa2
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp -implicitDefEqProofs only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, qs, rs, rfl, ?_, hpa1', hpa2'⟩
        rw [arrGet_set_ne (by simp [H1]; omega), hget, hvs]
    · cases he
    · cases he
      have hany : ps.any (fun q => decide (q.2 < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hneg⟩
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd (hB trivial) (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEwoSelectUniqRestore.«select_break_add») rfl rfl hb, ho, hg, hv⟩

/-!
### `select` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`select_raise_add(h, k)` は `r = nil` のあと、`r = h.each_with_object(k).select { |kv, m| raise IndexError if kv[1] < 0; kv[1] > m }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `r` を返す。`select_raise_add` と同じ補題の重ね方で、`X` を真にする。
-/

/-- **`select_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`select_raise_add(h, t)` は、値が負の組があれば nil を、なければ新しい配列を返す。その中身は番地の列 `qs` で、`qs` の中身は順に
`[組の配列, t]`、組の配列の番地の列 `rs` の中身は順に、値が `t` より大きい組 `[k, v]`。Hash は `t` に 0 を足したもの（`hashInsert`）に
なる。例外で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem select_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hsuMs (k + 8) "select_raise_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
        else ∃ p qs rs, v = .ref "Array" p ∧ arrGet st'.heap p = some (qs.map (.ref "Array")) ∧
          PairsAt st'.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
          PairsAt st'.heap rs (intPairs (ps.filter (fun q => decide (q.2 > t))))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hsuMs (k + 7)
  have hb : ∃ v S2, denote T HashEwoSelectUniqRestore.«select_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
          else ∃ p qs rs, v = .ref "Array" p ∧ arrGet S2.heap p = some (qs.map (.ref "Array")) ∧
            PairsAt S2.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
            PairsAt S2.heap rs (intPairs (ps.filter (fun q => decide (q.2 > t))))) := by
    rw [HashEwoSelectUniqRestore.Code.«select_raise_add_eq»]
    let E0 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSelectUniqRestore.Code.«select_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E0 := by
      simp [E0, Env.set, List.filter]
    simp -implicitDefEqProofs only [hE1]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hsuMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hsuMs_free (hsuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L0 := H1.length + 1
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 < 0) ∧
      ∃ qs rs : List Nat, vs = qs.map (.ref "Array") ∧ (∀ x ∈ qs ++ rs, L0 ≤ x) ∧
        PairsAt s.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
        PairsAt s.heap rs (intPairs ((ps.take i).filter (fun p => decide (p.2 > t))))
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 < 0
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun j => False ∨ j = H1.length) (k := k + 2)
      (b := n0) (a := pa) (L0 := L0) (c := c) (h := H1 ++ [.arr []])
      (hsuMs_nodef _ (by simp)) (hsuMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsETX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (f := "select") builtinEnumTarget_enumrSelect (hsuMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp [L0]) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h)
      (fun i vs s H ⟨h0, h1, h2, qs, rs, h3, h4, h5, h6⟩ hu => ⟨h0, h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_left _ hx); simp [L0, H1] at this; omega) hg) h5,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_right _ hx); simp [L0, H1] at this; omega) hg) h6⟩)
      (fun e s H h _ _ => h)
      (fun i vs s o ⟨h0, h1, h2, qs, rs, h3, h4, h5, h6⟩ => ⟨h0, h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_left _ hq); simp [L0] at this; omega)]; exact hg) h5,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_right _ hq); simp [L0] at this; omega)]; exact hg) h6⟩)
      ⟨rfl, rfl, by simp, [], [], rfl, by simp, by simp [PairsAt], by simp [PairsAt, intPairs]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hJ, qs, rs, hvs, hge, hpa1, hpa2⟩ _ _ hR
        obtain ⟨p, q, kv, hkv, rfl, hpL, hqL, hp, hq⟩ := hR
        have hi : i < ps.length := by
          have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
        have hkv' : kv = (.int ps[i].1, .int ps[i].2) := by
          simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
        subst hkv'
        let Ex : Env := (E0.set "kv" (.ref "Array" q)).set "m" (.int t)
        have hbind : bindParams E0 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hres : restoreVars E0 ["kv", "m"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        simp -implicitDefEqProofs only [hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; right
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, _, List.getElem_mem hi, hneg⟩⟩
          show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hlm]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_, ?_⟩
          · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hneg
          · rw [filter_take_succ _ _ hi]
            by_cases hgt : ps[i].2 > t
            · refine ⟨qs ++ [p], rs ++ [q], ?_, ?_, ?_, ?_⟩
              · simp [hgt, hvs]
              · intro x hx
                simp -implicitDefEqProofs only [List.mem_append, List.mem_singleton] at hx
                rcases hx with (hx | rfl) | (hx | rfl)
                · exact hge x (List.mem_append_left _ hx)
                · exact hpL
                · exact hge x (List.mem_append_right _ hx)
                · exact hqL
              · simpa using hpa1.snoc (kv := (.ref "Array" q, .int t)) hp
              · simp -implicitDefEqProofs only [hgt, decide_true, ↓reduceIte, intPairs, List.map_append] at hpa2 ⊢
                exact hpa2.snoc (kv := (.int ps[i].1, .int ps[i].2)) hq
            · refine ⟨qs, rs, ?_, hge, hpa1, ?_⟩
              · simp [hgt, hvs]
              · simp -implicitDefEqProofs only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                exact hpa2)
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hJn, qs, rs, hvs, hge, hpa1, hpa2⟩ |
      ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, q, hq, hneg⟩, hX⟩ | ⟨d', w, rfl, -, ⟨⟨_, he⟩, _⟩, _⟩
    · have hall : ps.any (fun q => decide (q.2 < 0)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp -implicitDefEqProofs only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" H1.length)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" H1.length)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" H1.length), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      rw [List.take_of_length_le (by simp [intPairs])] at hpa2
      obtain ⟨hpa1', hpa2'⟩ := selected_set_hash (o := .hash (hashInsert (intPairs ps) (.int t) (.int 0)) d 0)
        (show pa < L0 by simp [L0, H1]; omega) hge hpa1 hpa2
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp -implicitDefEqProofs only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, qs, rs, rfl, ?_, hpa1', hpa2'⟩
        rw [arrGet_set_ne (by simp [H1]; omega), hget, hvs]
    · simp -implicitDefEqProofs only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : ps.any (fun q => decide (q.2 < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hneg⟩
      have hcb := callBlockO_exc (st := ⟨E0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
        hashGet_upd (hX trivial) (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO]
      simp -implicitDefEqProofs only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp -implicitDefEqProofs only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, E0, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEwoSelectUniqRestore.«select_raise_add») rfl rfl hb, ho, hg, hv⟩


/-!
### `uniq` のブロックを `break` で抜けたあとに新しいキーを足す

`uniq_break_add(h, k)` は `r = h.each_with_object(k).uniq { |kv, m| break nil if kv[1] < 0; kv[0] > m }` のあとに `h[k] = 0` を
実行して `r` を返す。`uniq` は `enumr_uniq_twoTX` に `hash_ewo_pack_stopsETX` を重ねる（`B` を真にする）。キーは true か false なので、
残る組の数はキーが `k` より大きいかどうかで分けた種類の数（`hash_ewo_uniq_call` と同じ）。
-/

/-- **`uniq_break_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`uniq_break_add(h, t)` は、値が負の組があれば nil を、なければ新しい配列を返す。その長さはキーが `t` より大きいかどうかで分けた種類の数
（`uniqByL (·.1 > t) ps` の長さ）。Hash は `t` に 0 を足したもの（`hashInsert`）になる。`break` で抜けても RuntimeError にならない。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem uniq_break_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hsuMs (k + 8) "uniq_break_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
        else ∃ p xs, v = .ref "Array" p ∧ arrGet st'.heap p = some xs ∧
          xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hsuMs (k + 7)
  have hb : ∃ v S2, denote T HashEwoSelectUniqRestore.«uniq_break_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
          else ∃ p xs, v = .ref "Array" p ∧ arrGet S2.heap p = some xs ∧
            xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
    rw [HashEwoSelectUniqRestore.Code.«uniq_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSelectUniqRestore.Code.«uniq_break_add», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp -implicitDefEqProofs only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hsuMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hsuMs_free (hsuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 < 0) ∧ Z.map Prod.snd = (ps.take i).map (fun p => Value.bool (decide (p.1 > t)))
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 < 0
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True)
      (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 2) (b := n0)
      (a := pa) (L0 := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (hsuMs_nodef _ (by simp)) (hsuMs_nodef _ (by simp)) (by simp [H1]; omega) (by simp [H1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_twoTX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hsuMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i Z s e h => h) (fun i Z s H h _ => h) (fun e s H h _ _ => h) (fun i Z s j o h _ => h)
      ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hJ, hZ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, _, List.getElem_mem hi, hneg⟩⟩
          simp [restoreVars, E0, List.lookup, List.filter]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_array,
            show ("kv" == "m") = false by decide, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho,
            by simp [restoreVars, E0, List.lookup, List.filter], ?_, ?_⟩
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hneg
          · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi]
            simp -implicitDefEqProofs only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, hu, ho, hfr, hJn, hZ⟩ | ⟨_, _, _, -, ⟨he, -⟩, -⟩ |
      ⟨d', w, rfl, -, ⟨he, ho, hfr, q, hq, hneg⟩, hB⟩
    · have hall : ps.any (fun q => decide (q.2 < 0)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd hu id (hashGet_append_left hh)
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" (H1.length + 1)), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp -implicitDefEqProofs only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, by rw [arrGet_set_ne (by simp [H1]; omega)]; exact hZa, ?_⟩
        rw [List.length_map, uniq_bool_pairs_length (fun p : Int × Int => decide (p.1 > t)) Z ps
          (by rw [hZ, List.take_of_length_le (by simp [hel])])]
    · cases he
    · cases he
      have hany : ps.any (fun q => decide (q.2 < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hneg⟩
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd (hB trivial) id (hashGet_append_left hh)
      simp -implicitDefEqProofs only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEwoSelectUniqRestore.«uniq_break_add») rfl rfl hb, ho, hg, hv⟩

/-!
### `uniq` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`uniq_raise_add(h, k)` は `r = nil` のあと、`r = h.each_with_object(k).uniq { |kv, m| raise IndexError if kv[1] < 0; kv[0] > m }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `r` を返す。`uniq_raise_add` と同じ補題の重ね方で、`X` を真にする。
-/

/-- **`uniq_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`uniq_raise_add(h, t)` は、値が負の組があれば nil を、なければ新しい配列を返す。その長さはキーが `t` より大きいかどうかで分けた種類の数
（`uniqByL (·.1 > t) ps` の長さ）。Hash は `t` に 0 を足したもの（`hashInsert`）になる。例外で抜けても RuntimeError にならない。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem uniq_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ v st', table hsuMs (k + 8) "uniq_raise_add" [.ref "Hash" pa, .int t] c st = (.ok v, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
      (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
        else ∃ p xs, v = .ref "Array" p ∧ arrGet st'.heap p = some xs ∧
          xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hsuMs (k + 7)
  have hb : ∃ v S2, denote T HashEwoSelectUniqRestore.«uniq_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) ∧
        (if ps.any (fun q => decide (q.2 < 0)) then v = .nil
          else ∃ p xs, v = .ref "Array" p ∧ arrGet S2.heap p = some xs ∧
            xs.length = (uniqByL (fun q : Int × Int => decide (q.1 > t)) ps).length) := by
    rw [HashEwoSelectUniqRestore.Code.«uniq_raise_add_eq»]
    let E0 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSelectUniqRestore.Code.«uniq_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E0 := by
      simp [E0, Env.set, List.filter]
    simp -implicitDefEqProofs only [hE1]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hsuMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hsuMs_free (hsuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ q ∈ ps.take i, ¬ q.2 < 0) ∧ Z.map Prod.snd = (ps.take i).map (fun p => Value.bool (decide (p.1 > t)))
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 < 0
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True)
      (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 2) (b := n0)
      (a := pa) (L0 := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (hsuMs_nodef _ (by simp)) (hsuMs_nodef _ (by simp)) (by simp [H1]; omega) (by simp [H1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_twoTX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hsuMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i Z s e h => h) (fun i Z s H h _ => h) (fun e s H h _ _ => h) (fun i Z s j o h _ => h)
      ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hJ, hZ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; right
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, _, List.getElem_mem hi, hneg⟩⟩
          simp [restoreVars, E0, List.lookup, List.filter]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, dispatch_array,
            show ("kv" == "m") = false by decide, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho,
            by simp [restoreVars, E0, List.lookup, List.filter], ?_, ?_⟩
          · intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · exact hneg
          · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi]
            simp -implicitDefEqProofs only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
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
      simp -implicitDefEqProofs only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" (H1.length + 1)), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp -implicitDefEqProofs only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, by rw [arrGet_set_ne (by simp [H1]; omega)]; exact hZa, ?_⟩
        rw [List.length_map, uniq_bool_pairs_length (fun p : Int × Int => decide (p.1 > t)) Z ps
          (by rw [hZ, List.take_of_length_le (by simp [hel])])]
    · simp -implicitDefEqProofs only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : ps.any (fun q => decide (q.2 < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨q, hq, by simpa using hneg⟩
      have hcb := callBlockO_exc (st := ⟨E0, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) := hashGet_upd (hX trivial) id (hashGet_append_left hh)
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO]
      simp -implicitDefEqProofs only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp -implicitDefEqProofs only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, E0, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashEwoSelectUniqRestore.«uniq_raise_add») rfl rfl hb, ho, hg, hv⟩

end SpinelSem.Specs.HashEwoSelectUniqRestore
