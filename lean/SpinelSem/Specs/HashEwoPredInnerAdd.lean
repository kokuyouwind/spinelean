import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoPredInnerAdd
import SpinelSem.Specs.HashEwoPredRaise
import SpinelSem.Specs.HashSliceConsInnerAdd

/-!
# tests/programs/hash_ewo_pred_inner_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoPredInnerAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoPredInnerAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoPredInnerAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoPredInnerAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_pred_inner_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoPredInnerAdd.program =
      { stdout := "nil\n{1 => 5, 2 => -1, 3 => 7, 6 => 0}\nfalse\ntrue\ntrue\nnil\n{1 => 5, 2 => -1, 3 => 7, 6 => 0}\nfalse\ntrue\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)
open SpinelSem.Specs.HashEwoPredRaise (stopQ find?_of_take)
open SpinelSem.Specs.HashSliceConsInnerAdd (runtimeError_catches hash_set_busy)

/-- hash_ewo_pred_inner_add.rb のメソッド表。 -/
def piaMs : Methods := [HashEwoPredInnerAdd.«all_inner_add», HashEwoPredInnerAdd.«none_inner_add»]

theorem piaMs_free : EnumrFree piaMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem piaMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Hash#each_with_object", "Hash#each_with_object&",
      "Enumerator#%each_pack&"]) :
    NoDef piaMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `all_inner_add`・`none_inner_add` の値: 負か `t` より大きい組がなければ true、最初のそのような組が負なら nil（RuntimeError を
`rescue` したまま）、`t` より大きければ false。 -/
def innerAddVal (ps : List (Int × Int)) (t : Int) : Value :=
  match ps.find? (stopQ t) with
  | none => .bool true
  | some q => if q.2 < 0 then .nil else .bool false

/-- キーがどれも `t` でない整数の組の列に、キー `t` はない。 -/
theorem hashLookup_intPairs_none {ps : List (Int × Int)} {t : Int} (hk : ∀ q ∈ ps, q.1 ≠ t) :
    hashLookup (intPairs ps) (.int t) = none := by
  simp -implicitDefEqProofs only [hashLookup, keyNorm, List.lookup_eq_none_iff]
  intro p hp
  simp -implicitDefEqProofs only [intPairs, List.map_map, List.mem_map, Function.comp] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hne := hk q hq
  simp [keyNorm]
  exact Ne.symm hne

/-!
### `all?`・`none?` のブロックが受け手の Hash に新しいキーを足そうとして RuntimeError になる

`all_inner_add(h, k)` は `r = nil` のあと、`r = h.each_with_object(k).all? { |kv, m| h[m] = 1 if kv[1] < 0; kv[1] <= m }` を
`rescue RuntimeError` で囲み、`h[k] = 0` を実行して `r` を返す。`all?` は `enumr_pred_twoTX` に `hash_ewo_pack_stopsETXI` を重ねる
（`B` と `X` を真にする）。`hash_ewo_pack_stopsETXI` は値を渡すときに Hash の動いている `each` の数が 0 でないこと（`HashIterAt`）を
渡すので、まだないキー `m` を足そうとすると RuntimeError になる（`hash_set_busy`）。例外で抜けたあとは数が呼び出しの前の 0 に
戻っているので、`h[k] = 0` は通る（`hash_set`）。`none_inner_add` は `all?` を `none?` に、`kv[1] <= m` を `kv[1] > m` にした形。
-/

/-- **`all_inner_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、どのキーも `t` でなく、動いている `each` がない（数が 0）
とき、`all_inner_add(h, t)` は、組を順に見て、負か `t` より大きい組がなければ true を、最初のそのような組が負なら（キー `t` を足そうと
して RuntimeError になり）nil を、`t` より大きければ false を返し（`innerAddVal`）、Hash は `t` に 0 を足したもの（`hashInsert`）になる。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem all_inner_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∀ q ∈ ps, q.1 ≠ t) (hfuel : ps.length < c.fuel) :
    ∃ st', table piaMs (k + 8) "all_inner_add" [.ref "Hash" pa, .int t] c st = (.ok (innerAddVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hnew := hashLookup_intPairs_none hkey
  let T := table piaMs (k + 7)
  have hb : ∃ S2, denote T HashEwoPredInnerAdd.«all_inner_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (innerAddVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwoPredInnerAdd.Code.«all_inner_add_eq»]
    let E1 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoPredInnerAdd.Code.«all_inner_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp -implicitDefEqProofs only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := piaMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) piaMs_free (piaMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ q ∈ ps.take i, stopQ t q = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ¬ ps[i].2 < 0 ∧ ps[i].2 > t
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ps[i].2 < 0
    have hpack := hash_ewo_pack_stopsETXI (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (piaMs_nodef _ (by simp)) (piaMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTX (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (piaMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨⟨p, _, _, _, hv, _, _, hg, _⟩, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ ⟨hR, hbusy⟩ hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        obtain ⟨mh, hgm, hmh⟩ := hbusy
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp -implicitDefEqProofs only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_busy (st := ⟨_, s.out, s.heap, st.frames⟩) hgm (hmh trivial) rfl hnew]
          simp -implicitDefEqProofs only [hashIterAddError, bindO_error, handleO_exc, excO_error, excFix_exc, retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hi, hJ, hneg⟩⟩
          simp [restoreVars, E1, List.lookup]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_le, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hJ, hneg, ?_⟩
            by_cases hg : ps[i].2 > t
            · exact hg
            · simp [show ps[i].2 ≤ t by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ?_⟩
            intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · by_cases hg : ps[i].2 > t
              · simp [show ¬ ps[i].2 ≤ t by omega] at ht
              · simp [stopQ, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (intPairs ps, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, hgt⟩ |
      ⟨cl, mm, rv, rfl, ⟨hrv, ho, hfr, i, hi, hpre, hneg⟩, hX⟩
    · have hval : innerAddVal ps t = .bool true := by
        have : ps.find? (stopQ t) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simpa using hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simp [innerAddVal, this]
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.bool true)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : innerAddVal ps t = .bool false := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hgt])
        simp [innerAddVal, this, hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO, Bool.not_true]
      have l1 : List.lookup "h" (E1.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.bool false)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · simp -implicitDefEqProofs only [hashIterAddError, Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hval : innerAddVal ps t = .nil := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hneg])
        simp [innerAddVal, this, hneg]
      have hg1 := hg0 _ (hX trivial)
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO]
      simp -implicitDefEqProofs only [List.headD_cons, List.tail_cons, bindO_error, runtimeError_catches]
      simp -implicitDefEqProofs only [show ("RuntimeError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, E1, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoPredInnerAdd.«all_inner_add») rfl rfl hb, ho, hg⟩

/-- **`none_inner_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、どのキーも `t` でなく、動いている `each` がない（数が 0）
とき、`none_inner_add(h, t)` は、組を順に見て、負か `t` より大きい組がなければ true を、最初のそのような組が負なら（キー `t` を足そうと
して RuntimeError になり）nil を、`t` より大きければ false を返し（`innerAddVal`）、Hash は `t` に 0 を足したもの（`hashInsert`）になる。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem none_inner_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∀ q ∈ ps, q.1 ≠ t) (hfuel : ps.length < c.fuel) :
    ∃ st', table piaMs (k + 8) "none_inner_add" [.ref "Hash" pa, .int t] c st = (.ok (innerAddVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hnew := hashLookup_intPairs_none hkey
  let T := table piaMs (k + 7)
  have hb : ∃ S2, denote T HashEwoPredInnerAdd.«none_inner_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (innerAddVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwoPredInnerAdd.Code.«none_inner_add_eq»]
    let E1 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoPredInnerAdd.Code.«none_inner_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp -implicitDefEqProofs only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := piaMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) piaMs_free (piaMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ q ∈ ps.take i, stopQ t q = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ¬ ps[i].2 < 0 ∧ ps[i].2 > t
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ps[i].2 < 0
    have hpack := hash_ewo_pack_stopsETXI (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (piaMs_nodef _ (by simp)) (piaMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTX (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (piaMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨⟨p, _, _, _, hv, _, _, hg, _⟩, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ ⟨hR, hbusy⟩ hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        obtain ⟨mh, hgm, hmh⟩ := hbusy
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp -implicitDefEqProofs only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_busy (st := ⟨_, s.out, s.heap, st.frames⟩) hgm (hmh trivial) rfl hnew]
          simp -implicitDefEqProofs only [hashIterAddError, bindO_error, handleO_exc, excO_error, excFix_exc, retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hi, hJ, hneg⟩⟩
          simp [restoreVars, E1, List.lookup]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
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
            simp -implicitDefEqProofs only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · by_cases hg : ps[i].2 > t
              · simp [show t < ps[i].2 from hg] at ht
              · simp [stopQ, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (intPairs ps, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, hgt⟩ |
      ⟨cl, mm, rv, rfl, ⟨hrv, ho, hfr, i, hi, hpre, hneg⟩, hX⟩
    · have hval : innerAddVal ps t = .bool true := by
        have : ps.find? (stopQ t) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simpa using hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simp [innerAddVal, this]
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.bool true)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : innerAddVal ps t = .bool false := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hgt])
        simp [innerAddVal, this, hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO, Bool.not_true]
      have l1 : List.lookup "h" (E1.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.bool false)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · simp -implicitDefEqProofs only [hashIterAddError, Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hval : innerAddVal ps t = .nil := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hneg])
        simp [innerAddVal, this, hneg]
      have hg1 := hg0 _ (hX trivial)
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO]
      simp -implicitDefEqProofs only [List.headD_cons, List.tail_cons, bindO_error, runtimeError_catches]
      simp -implicitDefEqProofs only [show ("RuntimeError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp -implicitDefEqProofs only [bindO_ok, St.setHeap, E1, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoPredInnerAdd.«none_inner_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoPredInnerAdd
