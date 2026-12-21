import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoAnyRestore
import SpinelSem.Specs.HashEwoMapPred

/-!
# tests/programs/hash_ewo_any_restore.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoAnyRestore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoAnyRestore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoAnyRestore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoAnyRestore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_any_restore.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoAnyRestore.program =
      { stdout := "true\n4\nfalse\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)

/-- hash_ewo_any_restore.rb のメソッド表。 -/
def harMs : Methods := [HashEwoAnyRestore.«any_then_add»]

theorem harMs_free : EnumrFree harMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem harMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef harMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `any?` が途中で止まったあとに新しいキーを足す

`any_then_add(h, k)` は `found = h.each_with_object(k).any? { |kv, m| kv[1] > m }` のあとに `h[k] = 0` を実行して `found` を返す。
`any?` の部分は `hash_ewo_any_call`（`Specs/HashEwoMapPred.lean`）と同じく `enumr_pred_twoTB` に `hash_ewo_pack_stopsETB` を重ねる。
`B` を真にすると、途中で止まったときも Hash の「動いている `each` の数」が呼び出しの前の 0 に戻っているので、`h[k] = 0` は
RuntimeError にならない（`hash_set`）。
-/

/-- **`any_then_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`any_then_add(h, t)` は
値が `t` より大きい組があるかどうかを返し、Hash は `t` に 0 を足したもの（`hashInsert`）になる。`any?` が途中で止まっても RuntimeError に
ならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem any_then_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table harMs (k + 8) "any_then_add" [.ref "Hash" pa, .int t] c st =
      (.ok (.bool (ps.any (fun q => decide (q.2 > t)))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table harMs (k + 7)
  have hb : ∃ S2, denote T HashEwoAnyRestore.«any_then_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (.bool (ps.any (fun q => decide (q.2 > t)))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwoAnyRestore.Code.«any_then_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoAnyRestore.Code.«any_then_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := harMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) harMs_free (harMs_nodef _ (by simp))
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
    have hpack := hash_ewo_pack_stopsETB (B := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa) (L0 := H1.length)
      (c := c) (h := H1) (harMs_nodef _ (by simp)) (harMs_nodef _ (by simp)) id id hA.obj (hashGet_append_left hh)
      (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (harMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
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
    -- `any?` の値 `b` と、呼び出しのあとのヒープで Hash が元のまま（数が 0）であることにまとめる
    have hres : ∃ b : Bool, r = .ok (.bool b) ∧ b = ps.any (fun q => decide (q.2 > t)) ∧ s'.out = st.out ∧
        s'.frames = E0 :: st.frames ∧ HeapUpd (fun _ => False) H1 s'.heap := by
      rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, q, hq, hgt⟩ | ⟨_, _, _, _, hF⟩
      · refine ⟨false, rfl, ?_, ho, hfr, hu⟩
        symm
        rw [List.any_eq_false]
        intro q hq
        have := hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simpa using this
      · refine ⟨true, rfl, ?_, ho, hfr, hu trivial⟩
        symm
        rw [List.any_eq_true]
        exact ⟨q, hq, by simpa using hgt⟩
      · exact hF.elim
    obtain ⟨b, rfl, hbv, ho, hfr, hu⟩ := hres
    have hg1 : hashGet s'.heap pa = some (intPairs ps, d, 0) :=
      hashGet_upd hu id (hashGet_append_left hh)
    have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    simp only [bindO_ok, assign_run]
    have l1 : List.lookup "h" (E0.set "found" (.bool b)) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
    have l2 : List.lookup "k" (E0.set "found" (.bool b)) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
    simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, l1, l2]
    simp only [dispatch_hash]
    rw [hash_set (st := { env := E0.set "found" (.bool b), out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
      (Value.int 0)]
    simp only [bindO_ok, St.setHeap, hbv]
    refine ⟨_, rfl, ho, ?_⟩
    exact hashGet_of_eq (by
      have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoAnyRestore.«any_then_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoAnyRestore
