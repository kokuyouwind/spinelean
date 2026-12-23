import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwiPred
import SpinelSem.HashEwiPackLemmas
import SpinelSem.EnumrTwoCountLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.EnumrTwoFindIndexBreakLemmas
import SpinelSem.Specs.HashEwiEwoFindPairs
import SpinelSem.Specs.HashSliceConsInnerAdd

/-!
# tests/programs/hash_ewi_pred.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwiPred.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwiPred.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwiPred.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwiPred

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewi_pred.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwiPred.program =
      { stdout := "2\n1\nnil\nnil\ntrue\n{1 => 3, 2 => 1, 3 => -1, 7 => 0}\n1\n0\n1\nnil\ntrue\nfalse\n{1 => 0, 3 => 5, 2 => 9}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwiEwoFindPairs (find?_first find?_none_of)
open SpinelSem.Specs.HashSliceConsInnerAdd (runtimeError_catches hash_set_busy)

/-- hash_ewi_pred.rb のメソッド表。 -/
def epMs : Methods := [HashEwiPred.«ewi_count», HashEwiPred.«ewi_find_index», HashEwiPred.«ewi_any_add»,
  HashEwiPred.«wi_count», HashEwiPred.«wi_find_index», HashEwiPred.«wi_any»]

theorem epMs_free : EnumrFree epMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem epMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#find_index&", "Enumerator#any?&", "Enumerator#%each_pack&",
      "Hash#each_with_index", "Hash#each_with_index&", "Hash#each", "Enumerator#with_index", "Enumerator#with_index&"]) :
    NoDef epMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 渡される組と番号

`h.each_with_index` の Enumerator は `i` 回目に `[[k, v], i]`（`hashEwiR`）を、`h.each.with_index(o)` の Enumerator は
`[[k, v], o + i]`（`wiR` に `assocR`）を渡す。`count`・`find_index`・`any?` はそれを分けて、ブロックの `|kv, i|` に渡す。
-/

/-- `hashEwiR` の値を分けると、組の配列と番号 `i`。 -/
theorem hashEwiR_get {ps : List (Int × Int)} {L0 i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : hashEwiR (intEntries ps) L0 i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ q, ∃ hi : i < ps.length, x0 = .ref "Array" q ∧ x1 = .int i ∧ arrGet H q = some [.int ps[i].1, .int ps[i].2] := by
  obtain ⟨p', q, kv, hkv, hv, -, -, hg, hq⟩ := hR
  cases hv
  rw [hp] at hg
  simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hg
  have hi : i < ps.length := by
    have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intEntries] using this
  refine ⟨q, hi, hg.1, hg.2, ?_⟩
  have : kv = (.int ps[i].1, .int ps[i].2) := by
    simp [intEntries, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
  subst this
  exact hq

/-- `wiR (assocR …)` の値を分けると、組の配列と番号 `o + i`。 -/
theorem hashWiR_get {ps : List (Int × Int)} {L0 lo i : Nat} {o : Int} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : wiR (assocR (intEntries ps) L0) o lo i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ q, ∃ hi : i < ps.length, x0 = .ref "Array" q ∧ x1 = .int (o + i) ∧
      arrGet H q = some [.int ps[i].1, .int ps[i].2] := by
  obtain ⟨p', x, hv, -, hg, q, kv, hkv, rfl, -, hq⟩ := hR
  cases hv
  rw [hp] at hg
  simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hg
  obtain ⟨rfl, rfl⟩ := hg
  have hi : i < ps.length := by
    have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intEntries] using this
  refine ⟨q, hi, rfl, rfl, ?_⟩
  have : kv = (.int ps[i].1, .int ps[i].2) := by
    simp [intEntries, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
  subst this
  exact hq

theorem zipIdx_getElem? {ps : List (Int × Int)} {i : Nat} (hi : i < ps.length) : ps.zipIdx[i]? = some (ps[i], i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_zipIdx]

/-!
### `h.each_with_index.count`

`ewi_count(h)` は `h.each_with_index.count { |kv, i| kv[1] > i }`。`count` は `enumr_count_twoTX` に `hash_ewi_pack_stopsETX` を
重ねる（`B`・`X` は偽）。
-/

/-- **`ewi_count` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`ewi_count(h)` は
値が番号より大きい組の数を返す（`ps.zipIdx.countP`）。Hash は元のまま、出力は変えない。前提は、組の数が繰り返しの上限より小さく、
組の数までの整数がモードに収まること。 -/
theorem ewi_count_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ st', table epMs (k + 8) "ewi_count" [.ref "Hash" pa] c st =
      (.ok (.int (ps.zipIdx.countP (fun x => decide (x.1.2 > x.2)))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«ewi_count».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
          (.ok (.int (ps.zipIdx.countP (fun x => decide (x.1.2 > x.2)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intEntries ps, d, 0) := by
    rw [HashEwiPred.Code.«ewi_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    have hE0 : ["h"].zip [Value.ref "Hash" pa] = E0 := rfl
    simp -implicitDefEqProofs only [HashEwiPred.Code.«ewi_count», RubyM.bind_run, var_run, hE0]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (ps.zipIdx.take i).countP (fun x => decide (x.1.2 > x.2))
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_ewi_pack_stopsETX (B := False) (X := False) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (epMs_nodef _ (by simp)) (epMs_nodef _ (by simp))
      id id hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel) (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (epMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (by simpa [hel] using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun e s H h _ _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwiR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, E0, List.lookup], ?_⟩
        rw [hm, List.take_add_one, zipIdx_getElem? hi, List.countP_append]
        by_cases hx : ps[i].2 > (i : Int) <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hm⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intEntries ps, d, 0) :=
        hashGet_upd hu id (hashGet_append_left hh)
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho, hg1⟩
      rw [hm, List.take_of_length_le (by simp)]
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiPred.«ewi_count») rfl rfl hb, ho, hg⟩

/-- 位置を返すメソッドの値: 見つからなければ nil、見つけたらその位置。 -/
def idxVal : Option Nat → Value
  | none => .nil
  | some i => .int i

/-!
### `h.each_with_index.find_index`

`ewi_find_index(h)` は `h.each_with_index.find_index { |kv, i| kv[1] > i }`。`find_index` は見つけたところで中の `break` で抜けるので、
`enumr_find_index_twoTXB` に `hash_ewi_pack_stopsETX` を `B` を真にして重ねる（抜けたあとも Hash の番地が戻る）。
-/

/-- **`ewi_find_index` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`ewi_find_index(h)` は値が番号より大きい最初の組の位置を返し、なければ nil を返す（`ps.zipIdx.find?` の番号）。Hash は元のまま、
出力は変えない。前提は、組の数が繰り返しの上限より小さく、組の数までの整数がモードに収まること。 -/
theorem ewi_find_index_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ st', table epMs (k + 8) "ewi_find_index" [.ref "Hash" pa] c st =
      (.ok (idxVal ((ps.zipIdx.find? (fun x => decide (x.1.2 > x.2))).map (·.2))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«ewi_find_index».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
          (.ok (idxVal ((ps.zipIdx.find? (fun x => decide (x.1.2 > x.2))).map (·.2))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intEntries ps, d, 0) := by
    rw [HashEwiPred.Code.«ewi_find_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    have hE0 : ["h"].zip [Value.ref "Hash" pa] = E0 := rfl
    simp -implicitDefEqProofs only [HashEwiPred.Code.«ewi_find_index», RubyM.bind_run, var_run, hE0]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ (j : Int) < ps[j].2
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ hi : i < ps.length,
      (∀ j (hj : j < ps.length), j < i → ¬ (j : Int) < ps[j].2) ∧ (i : Int) < ps[i].2
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_ewi_pack_stopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (epMs_nodef _ (by simp)) (epMs_nodef _ (by simp))
      id id hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel) (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (TW := (· = pa)) (epMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (by simpa [hel] using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun e s H h _ _ => h)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hpre⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwiR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], hi, hpre, ?_⟩
          by_cases hg : (i : Int) < ps[i].2
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg, Value.truthy] at ht)
    have hgH1 : hashGet H1 pa = some (intEntries ps, d, 0) := hashGet_append_left hh
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ | ⟨i, rfl, -, -, hB, ho, hfr, hi, hpre, hgt⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hnone : ps.zipIdx.find? (fun x => decide (x.1.2 > x.2)) = none :=
        find?_none_of fun j hj => by
          have hj' : j < ps.length := by simpa using hj
          simpa [List.getElem_zipIdx] using hpre j hj' (by simpa [hel] using hj')
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hnone, idxVal], ho,
        hashGet_upd hu id hgH1⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.zipIdx.find? (fun x => decide (x.1.2 > x.2)) = some (ps[i], i) := by
        have := find?_first (xs := ps.zipIdx) (p := fun x => decide (x.1.2 > x.2)) (i := i) (by simpa using hi)
          (by simpa [List.getElem_zipIdx] using hgt)
          (fun j hj hji => by simpa [List.getElem_zipIdx] using hpre j (by simpa using hj) hji)
        simpa [List.getElem_zipIdx] using this
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hfind, idxVal], ho,
        hashGet_upd (hB trivial) id hgH1⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiPred.«ewi_find_index») rfl rfl hb, ho, hg⟩

/-!
### `h.each_with_index.any?` のブロックが受け手の Hash に新しいキーを足そうとして RuntimeError になる

`ewi_any_add(h, k)` は `r = nil` のあと、`r = h.each_with_index.any? { |kv, i| h[k] = 1 if kv[1] < 0; kv[1] == i }` を
`rescue RuntimeError` で囲み、`h[k] = 0` を実行して `r` を返す。`any?` は `enumr_pred_twoTX` に `hash_ewi_pack_stopsETXI` を重ねる
（`B` と `X` を真にする）。`hash_ewi_pack_stopsETXI` は値を渡すときに Hash の動いている `each` の数が 0 でないこと（`HashIterAt`）を
渡すので、まだないキー `k` を足そうとすると RuntimeError になる（`hash_set_busy`）。例外で抜けたあとは数が呼び出しの前の 0 に
戻っているので、`h[k] = 0` は通る（`hash_set`）。
-/

/-- `ewi_any_add` が止まる組: 値が負か、番号と等しい。 -/
def anyAddStop (x : (Int × Int) × Nat) : Bool := decide (x.1.2 < 0) || decide (x.1.2 = x.2)

/-- `ewi_any_add` の値: 止まる組がなければ false、最初のそれが負なら nil（RuntimeError を `rescue` したまま）、番号と等しければ true。 -/
def anyAddVal (ps : List (Int × Int)) : Value :=
  match ps.zipIdx.find? anyAddStop with
  | none => .bool false
  | some x => if x.1.2 < 0 then .nil else .bool true

/-- キーがどれも `t` でない整数の組の列に、キー `t` はない。 -/
theorem hashLookup_intEntries_none {ps : List (Int × Int)} {t : Int} (hk : ∀ q ∈ ps, q.1 ≠ t) :
    hashLookup (intEntries ps) (.int t) = none := by
  simp -implicitDefEqProofs only [hashLookup, keyNorm, List.lookup_eq_none_iff]
  intro p hp
  simp -implicitDefEqProofs only [intEntries, List.map_map, List.mem_map, Function.comp] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hne := hk q hq
  simp [keyNorm]
  exact Ne.symm hne

/-- **`ewi_any_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、どのキーも `t` でなく、動いている `each` がない（数が 0）
とき、`ewi_any_add(h, t)` は、組を順に見て、値が負か番号と等しい組がなければ false を、最初のそのような組が負なら（キー `t` を
足そうとして RuntimeError になり）nil を、番号と等しければ true を返し（`anyAddVal`）、Hash は `t` に 0 を足したもの（`hashInsert`）
になる。出力は変えない。前提は、組の数が繰り返しの上限より小さく、組の数までの整数がモードに収まること。 -/
theorem ewi_any_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hkey : ∀ q ∈ ps, q.1 ≠ t) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ st', table epMs (k + 8) "ewi_any_add" [.ref "Hash" pa, .int t] c st = (.ok (anyAddVal ps), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intEntries ps) (.int t) (.int 0), d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hnew := hashLookup_intEntries_none hkey
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«ewi_any_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (anyAddVal ps), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intEntries ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwiPred.Code.«ewi_any_add_eq»]
    let E1 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [HashEwiPred.Code.«ewi_any_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "r" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp -implicitDefEqProofs only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < 0 ∧ ¬ ps[j].2 = j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, ∃ hi : i < ps.length, (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < 0 ∧ ¬ ps[j].2 = j) ∧
        ¬ ps[i].2 < 0 ∧ ps[i].2 = i
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length,
        (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < 0 ∧ ¬ ps[j].2 = j) ∧ ps[i].2 < 0
    have hpack := hash_ewi_pack_stopsETXI (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (epMs_nodef _ (by simp)) (epMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel) (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTX (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (epMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨⟨p, _, _, _, hv, _, _, hg, _⟩, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ ⟨hR, hbusy⟩ hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwiR_get hR hp
        obtain ⟨mh, hgm, hmh⟩ := hbusy
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "i" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          have hlf2 : List.lookup "k" (List.filter (fun a => a.fst != "i" && a.fst != "kv") E1) = some (.int t) := rfl
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, show ("h" == "i") = false by decide, show ("h" == "kv") = false by decide,
            show ("k" == "i") = false by decide, show ("k" == "kv") = false by decide, hlf, hlf2,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_hash]
          rw [hash_set_busy (st := ⟨_, s.out, s.heap, st.frames⟩) hgm (hmh trivial) rfl hnew]
          simp -implicitDefEqProofs only [hashIterAddError, bindO_error, handleO_exc, excO_error, excFix_exc, retToO, handleO]
          refine ⟨_, _, _, _, rfl, HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hi, hJ, hneg⟩⟩
          simp [restoreVars, E1, List.lookup]
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hJ, hneg, ?_⟩
            by_cases hg : ps[i].2 = i
            · exact hg
            · simp [hg, Value.truthy] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], fun j hj hji => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
            · exact hJ j hj hji
            · refine ⟨hneg, fun hg => ?_⟩
              simp [hg, Value.truthy] at ht)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (intEntries ps, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    have hfirst : ∀ i (hi : i < ps.length), (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < 0 ∧ ¬ ps[j].2 = j) →
        (ps[i].2 < 0 ∨ ps[i].2 = i) → ps.zipIdx.find? anyAddStop = some (ps[i], i) := by
      intro i hi hpre hs
      have := find?_first (xs := ps.zipIdx) (p := anyAddStop) (i := i) (by simpa using hi)
        (by rcases hs with hs | hs <;> simp [anyAddStop, List.getElem_zipIdx, hs])
        (fun j hj hji => by
          have := hpre j (by simpa using hj) hji
          simp [anyAddStop, List.getElem_zipIdx, this.1, this.2])
      simpa [List.getElem_zipIdx] using this
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, heq⟩ |
      ⟨cl, mm, rv, rfl, ⟨hrv, ho, hfr, i, hi, hpre, hneg⟩, hX⟩
    · have hval : anyAddVal ps = .bool false := by
        have : ps.zipIdx.find? anyAddStop = none :=
          find?_none_of fun j hj => by
            have := hJn j (by simpa using hj) (by simpa [hel] using hj)
            simp [anyAddStop, List.getElem_zipIdx, this.1, this.2]
        simp [anyAddVal, this]
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO]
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
    · have hval : anyAddVal ps = .bool true := by
        simp [anyAddVal, hfirst i hi hpre (.inr heq), hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok, rescueO, Bool.not_false]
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
    · simp -implicitDefEqProofs only [hashIterAddError, Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hval : anyAddVal ps = .nil := by
        simp [anyAddVal, hfirst i hi hpre (.inl hneg), hneg]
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
  exact ⟨_, table_call (m := HashEwiPred.«ewi_any_add») rfl rfl hb, ho, hg⟩

/-!
### `h.each.with_index(o)` の `count`・`find_index`・`any?`

`wi_count(h, o)`・`wi_find_index(h, o)`・`wi_any(h, o)` は `h.each.with_index(o)` の Enumerator の `count`・`find_index`・`any?`。
`%each_pack` は `hash_wi_chunkStopsETX`（`[[k, v], o + i]` を渡す）で、`count`・`find_index` は上の `each_with_index` と同じ受け側に
重ねる。番号は `o` から数えるので、番号が整数のモードに収まること（`hfit`）と、数・位置が収まること（`hfitN`）の両方を前提にする。
-/

/-- **`wi_count` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`wi_count(h, o)` は
値が番号（`o` から数える）と等しい組の数を返す（`ps.zipIdx.countP`）。Hash は元のまま、出力は変えない。前提は、組の数が繰り返しの
上限より小さく、組の数までの番号と数が整数のモードに収まること。 -/
theorem wi_count_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (o : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (o + j)) (hfitN : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ st', table epMs (k + 8) "wi_count" [.ref "Hash" pa, .int o] c st =
      (.ok (.int (ps.zipIdx.countP (fun x => decide (x.1.2 = o + x.2)))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«wi_count».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } =
          (.ok (.int (ps.zipIdx.countP (fun x => decide (x.1.2 = o + x.2)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intEntries ps, d, 0) := by
    rw [HashEwiPred.Code.«wi_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    have hE0 : ["h", "o"].zip [Value.ref "Hash" pa, .int o] = E0 := rfl
    simp -implicitDefEqProofs only [HashEwiPred.Code.«wi_count», RubyM.bind_run, var_run, hE0]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlo : List.lookup "o" E0 = some (.int o) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, heach, hf1, hr1, hm1⟩ := hash_each_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := epMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) epMs_free (epMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (ps.zipIdx.take i).countP (fun x => decide (x.1.2 = o + x.2))
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_wi_chunkStopsETX (B := False) (X := False) (W := fun _ => False) (k := k + 2) (a := w) (b := n0)
      (ha := pa) (L0 := H2.length) (off := o) (c := c) (h := H2) epMs_free (epMs_nodef _ (by simp)) id id
      (fieldsGet_append_list hf1 _) hr1 hm1 (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
      (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := k + 2) (a := w) (h := H2) (W0 := fun _ => False)
      (T := (· = pa)) (epMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (by simpa [hel] using hfitN)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun e s H h _ _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashWiR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, by simp [restoreVars, E0, List.lookup], ?_⟩
        rw [hm, List.take_add_one, zipIdx_getElem? hi, List.countP_append]
        by_cases hx : ps[i].2 = o + i <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hm⟩ | ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (intEntries ps, d, 0) :=
        hashGet_upd hu id (hashGet_append_left (hashGet_append_left hh))
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho, hg1⟩
      rw [hm, List.take_of_length_le (by simp)]
    · exact hQ.elim
    · exact hQ.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiPred.«wi_count») rfl rfl hb, ho, hg⟩

/-- **`wi_find_index` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`wi_find_index(h, o)` は値が番号（`o` から数える）より小さい最初の組の位置を返し、なければ nil を返す（`ps.zipIdx.find?` の
番号）。Hash は元のまま、出力は変えない。前提は、組の数が繰り返しの上限より小さく、組の数までの番号と位置が整数のモードに収まること。 -/
theorem wi_find_index_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (o : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (o + j)) (hfitN : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ st', table epMs (k + 8) "wi_find_index" [.ref "Hash" pa, .int o] c st =
      (.ok (idxVal ((ps.zipIdx.find? (fun x => decide (x.1.2 < o + x.2))).map (·.2))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«wi_find_index».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } =
          (.ok (idxVal ((ps.zipIdx.find? (fun x => decide (x.1.2 < o + x.2))).map (·.2))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intEntries ps, d, 0) := by
    rw [HashEwiPred.Code.«wi_find_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    have hE0 : ["h", "o"].zip [Value.ref "Hash" pa, .int o] = E0 := rfl
    simp -implicitDefEqProofs only [HashEwiPred.Code.«wi_find_index», RubyM.bind_run, var_run, hE0]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlo : List.lookup "o" E0 = some (.int o) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, heach, hf1, hr1, hm1⟩ := hash_each_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := epMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) epMs_free (epMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < o + j
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ hi : i < ps.length,
      (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 < o + j) ∧ ps[i].2 < o + i
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_wi_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (a := w) (b := n0)
      (ha := pa) (L0 := H2.length) (off := o) (c := c) (h := H2) epMs_free (epMs_nodef _ (by simp)) id id
      (fieldsGet_append_list hf1 _) hr1 hm1 (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
      (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := k + 2) (a := w) (h := H2) (W0 := fun _ => False)
      (TW := (· = pa)) (epMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩) (by simpa [hel] using hfitN)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h) (fun i s H h _ _ => h) (fun e s H h _ _ => h)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hpre⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashWiR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], hi, hpre, ?_⟩
          by_cases hg : ps[i].2 < o + i
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg, Value.truthy] at ht)
    have hgH1 : hashGet H2 pa = some (intEntries ps, d, 0) := hashGet_append_left (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ | ⟨i, rfl, -, -, hB, ho, hfr, hi, hpre, hgt⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hnone : ps.zipIdx.find? (fun x => decide (x.1.2 < o + x.2)) = none :=
        find?_none_of fun j hj => by
          have hj' : j < ps.length := by simpa using hj
          simpa [List.getElem_zipIdx] using hpre j hj' (by simpa [hel] using hj')
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hnone, idxVal], ho,
        hashGet_upd hu id hgH1⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.zipIdx.find? (fun x => decide (x.1.2 < o + x.2)) = some (ps[i], i) := by
        have := find?_first (xs := ps.zipIdx) (p := fun x => decide (x.1.2 < o + x.2)) (i := i) (by simpa using hi)
          (by simpa [List.getElem_zipIdx] using hgt)
          (fun j hj hji => by simpa [List.getElem_zipIdx] using hpre j (by simpa using hj) hji)
        simpa [List.getElem_zipIdx] using this
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hfind, idxVal], ho,
        hashGet_upd (hB trivial) id hgH1⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiPred.«wi_find_index») rfl rfl hb, ho, hg⟩


/-- **`wi_any` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`wi_any(h, o)` は値が番号（`o` から数える）と等しい組があるかを返す（`ps.zipIdx.any`）。Hash は元のまま、出力は変えない。前提は、組の数が繰り返しの上限より小さく、組の数までの番号が整数のモードに収まること。 -/
theorem wi_any_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (o : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (o + j)) :
    ∃ st', table epMs (k + 8) "wi_any" [.ref "Hash" pa, .int o] c st =
      (.ok (.bool (ps.zipIdx.any (fun x => decide (x.1.2 = o + x.2)))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hb : ∃ S2, denote (table epMs (k + 7)) HashEwiPred.«wi_any».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } =
          (.ok (.bool (ps.zipIdx.any (fun x => decide (x.1.2 = o + x.2)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intEntries ps, d, 0) := by
    rw [HashEwiPred.Code.«wi_any_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    have hE0 : ["h", "o"].zip [Value.ref "Hash" pa, .int o] = E0 := rfl
    simp -implicitDefEqProofs only [HashEwiPred.Code.«wi_any», RubyM.bind_run, var_run, hE0]
    have hlh : List.lookup "h" E0 = some (.ref "Hash" pa) := rfl
    have hlo : List.lookup "o" E0 = some (.int o) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, heach, hf1, hr1, hm1⟩ := hash_each_enumr (ms := epMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) epMs_free (epMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := epMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) epMs_free (epMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 = o + j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length,
      (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 = o + j) ∧ ps[i].2 = o + i
    let Q : Error → St → Prop := fun _ _ => False
    have hpack := hash_wi_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (a := w) (b := n0)
      (ha := pa) (L0 := H2.length) (off := o) (c := c) (h := H2) epMs_free (epMs_nodef _ (by simp)) id id
      (fieldsGet_append_list hf1 _) hr1 hm1 (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
      (by simpa [hel] using hfit)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTX (k := k + 2) (a := w) (h := H2) (W0 := fun _ => False)
      (TW := (· = pa)) (g := blockName "Enumerator#any?") (f := "any?") (b0 := false) (stopT := true)
      builtinEnumTarget_enumrAny (by decide) (epMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun e s H h _ _ => h)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hpre⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashWiR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi, hpre, ?_⟩
          by_cases hg : ps[i].2 = o + i
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg, Value.truthy] at ht)
    have hgH1 : hashGet H2 pa = some (intEntries ps, d, 0) := hashGet_append_left (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ | ⟨rfl, -, -, hB, ho, hfr, i, hi, hpre, hgt⟩ |
      ⟨_, _, _, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hn : ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2)) = none :=
        find?_none_of fun j hj => by
          have hj' : j < ps.length := by simpa using hj
          simpa [List.getElem_zipIdx] using hpre j hj' (by simpa [hel] using hj')
      have hnone : ps.zipIdx.any (fun x => decide (x.1.2 = o + x.2)) = false :=
        List.any_eq_false.2 fun x hx => by simpa using List.find?_eq_none.1 hn x hx
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hnone], ho,
        hashGet_upd hu id hgH1⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2)) = some (ps[i], i) := by
        have := find?_first (xs := ps.zipIdx) (p := fun x => decide (x.1.2 = o + x.2)) (i := i) (by simpa using hi)
          (by simpa [List.getElem_zipIdx] using hgt)
          (fun j hj hji => by simpa [List.getElem_zipIdx] using hpre j (by simpa using hj) hji)
        simpa [List.getElem_zipIdx] using this
      have hany : ps.zipIdx.any (fun x => decide (x.1.2 = o + x.2)) = true :=
        List.any_eq_true.2 ⟨_, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by simp [hany], ho,
        hashGet_upd (hB trivial) id hgH1⟩
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiPred.«wi_any») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwiPred
