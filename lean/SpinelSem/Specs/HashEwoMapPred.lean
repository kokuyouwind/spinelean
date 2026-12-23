import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoMapPred
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.Specs.HashEwoTwo

/-!
# tests/programs/hash_ewo_map_pred.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoMapPred.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoMapPred.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoMapPred.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoMapPred

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_map_pred.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoMapPred.program =
      { stdout := "[8, 4, 10]\n[]\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)

/-- hash_ewo_map_pred.rb のメソッド表。 -/
def hmpMs : Methods :=
  [HashEwoMapPred.«hash_ewo_map», HashEwoMapPred.«hash_ewo_any», HashEwoMapPred.«hash_ewo_all», HashEwoMapPred.«hash_ewo_none»]

theorem hmpMs_free : EnumrFree hmpMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hmpMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#any?&", "Hash#each_with_object", "Hash#each_with_object&",
      "Enumerator#%each_pack&"]) : NoDef hmpMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の `each_with_object(k)` の Enumerator の `map`

`hash_ewo_map(h, k)` は `h.each_with_object(k).map { |kv, m| kv[1] + m }`。`%each_pack` は `i` 回目に組 `[[k, v], memo]` を渡し
（`hash_ewo_pack_stopsET`。回しているあいだだけ Hash の番地を書き換える）、`enumr_map_stopsE_twoT` が組を分けてブロックに渡す。
-/

/-- **`hash_ewo_map` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、`t` が整数のとき、`hash_ewo_map(h, t)` は組ごとの値と `t` の
和を順に並べた新しい配列を返す。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと、和が整数のモードに収まること。 -/
theorem hash_ewo_map_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (m0 : Nat) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, m0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ q ∈ ps, Fits c.mode (q.2 + t)) :
    ∃ p st', table hmpMs (k + 8) "hash_ewo_map" [.ref "Hash" pa, .int t] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some (ps.map (fun q => .int (q.2 + t))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hmpMs (k + 7)
  have hb : ∃ p S2, denote T HashEwoMapPred.«hash_ewo_map».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (.ref "Array" p), S2) ∧
        S2.out = st.out ∧ arrGet S2.heap p = some (ps.map (fun q => .int (q.2 + t))) := by
    rw [HashEwoMapPred.Code.«hash_ewo_map_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoMapPred.Code.«hash_ewo_map», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmpMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hmpMs_free (hmpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      vs = (ps.take i).map (fun q => .int (q.2 + t))
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsET (W := fun j => False ∨ j = H1.length) (k := k + 2) (b := n0)
      (a := pa) (L0 := H1.length + 1) (c := c) (h := H1 ++ [.arr []])
      (hmpMs_nodef _ (by simp)) (hmpMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_twoT (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hmpMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp)
      { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun _ _ _ h => h.elim) (fun i vs s o h => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hvs⟩ _ _ hR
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
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        simp only [hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add (hfit _ (List.getElem_mem hi))]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [hvs, List.take_add_one, List.getElem?_eq_getElem hi]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨vs, rfl, -, -, hget, -, ho, hfr, hvs⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, ?_⟩
      rw [hget, hvs, List.take_of_length_le (by simp [hel])]
    · exact hF.elim
  obtain ⟨p, S2, hb, ho, h1⟩ := hb
  exact ⟨p, _, table_call (m := HashEwoMapPred.«hash_ewo_map») rfl rfl hb, ho, h1⟩

/-!
### Hash の `each_with_object(k)` の Enumerator の `any?`

`hash_ewo_any(h, k)` は `h.each_with_object(k).any? { |kv, m| kv[1] > m }`。`enumr_pred_twoT`（`b0 = false`・`stopT = true`）に
`hash_ewo_pack_stopsET` を重ねる。不変条件は「ここまでの組はどれも値が `k` 以下」、止まったときの性質は「値が `k` より大きい組がある」。
-/

/-- **`hash_ewo_any` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、`t` が整数のとき、`hash_ewo_any(h, t)` は値が `t` より
大きい組があるかどうかを返す。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_any_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (m0 : Nat) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, m0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table hmpMs (k + 8) "hash_ewo_any" [.ref "Hash" pa, .int t] c st =
      (.ok (.bool (ps.any (fun q => decide (q.2 > t)))), st') ∧ st'.out = st.out := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table hmpMs (k + 7)
  have hb : ∃ S2, denote T HashEwoMapPred.«hash_ewo_any».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (.bool (ps.any (fun q => decide (q.2 > t)))), S2) ∧ S2.out = st.out := by
    rw [HashEwoMapPred.Code.«hash_ewo_any_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoMapPred.Code.«hash_ewo_any», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmpMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hmpMs_free (hmpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ q ∈ ps.take i, ¬ q.2 > t
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ q ∈ ps, q.2 > t
    have hpack := hash_ewo_pack_stopsET (W := fun _ => False) (k := k + 2) (b := n0) (a := pa) (L0 := H1.length) (c := c)
      (h := H1) (hmpMs_nodef _ (by simp)) (hmpMs_nodef _ (by simp)) id id hA.obj (hashGet_append_left hh)
      (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoT (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hmpMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h => h.elim)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool, decide_eq_true_eq] at ht
          exact ⟨_, List.getElem_mem hi, ht⟩
        · intro ht
          refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
          simp only [truthy_bool] at ht
          intro q' hq'
          rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
          rcases hq' with hq' | rfl
          · exact hJ q' hq'
          · simpa using ht)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, ho, hfr, q, hq, hgt⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hany : ps.any (fun q => decide (q.2 > t)) = false := by
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      simp [hany]
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hany : ps.any (fun q => decide (q.2 > t)) = true := by
        rw [List.any_eq_true]
        exact ⟨q, hq, by simpa using hgt⟩
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      simp [hany]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashEwoMapPred.«hash_ewo_any») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashEwoMapPred
