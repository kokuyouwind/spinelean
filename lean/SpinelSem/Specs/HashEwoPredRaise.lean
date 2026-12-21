import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoPredRaise
import SpinelSem.Specs.HashEwoAnyRestore
import SpinelSem.Specs.WiEachStops

/-!
# tests/programs/hash_ewo_pred_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoPredRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoPredRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoPredRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoPredRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_pred_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoPredRaise.program =
      { stdout := "nil\n4\ntrue\nfalse\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)

/-- hash_ewo_pred_raise.rb のメソッド表。 -/
def hprMs : Methods := [HashEwoPredRaise.«any_raise_add»]

theorem hprMs_free : EnumrFree hprMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hprMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef hprMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 列の `i` 番目より前がどれも `p` を満たさず、`i` 番目が満たすなら、`find? p` は `i` 番目。 -/
theorem find?_of_take {α} {p : α → Bool} : ∀ {l : List α} {i : Nat} (hi : i < l.length),
    (∀ q ∈ l.take i, p q = false) → p l[i] = true → l.find? p = some l[i]
  | [], _, hi, _, _ => by simp at hi
  | a :: l, 0, _, _, hp => by simp_all
  | a :: l, i + 1, hi, hpre, hp => by
    have ha : p a = false := hpre a (by simp)
    simp only [List.find?_cons, ha]
    exact find?_of_take (l := l) (by simpa using hi) (fun q hq => hpre q (by simp [hq])) hp

/-- 組が負か `t` より大きいか（`any_raise_add` のブロックが止まる組）。 -/
def stopQ (t : Int) (q : Int × Int) : Bool := decide (q.2 < 0) || decide (q.2 > t)

/-- `any_raise_add` の値: 止まる組がなければ false、最初に止まる組が負なら nil、`t` より大きければ true。 -/
def anyRaiseVal (ps : List (Int × Int)) (t : Int) : Value :=
  match ps.find? (stopQ t) with
  | none => .bool false
  | some q => if q.2 < 0 then .nil else .bool true

/-!
### `any?` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`any_raise_add(h, k)` は `found = nil` のあと、`found = h.each_with_object(k).any? { |kv, m| raise IndexError if kv[1] < 0; kv[1] > m }`
を `rescue IndexError` で囲み、`h[k] = 0` を実行して `found` を返す。`any?` は `enumr_pred_twoTX` に `hash_ewo_pack_stopsETX` を重ねる
（`B` と `X` を真にする）。`any?` が途中で止まったときも、利用者のブロックが例外で抜けたときも、Hash の「動いている `each` の数」が
呼び出しの前の 0 に戻っているので、`h[k] = 0` は RuntimeError にならない（`hash_set`）。
-/

/-- **`any_raise_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`any_raise_add(h, t)` は、
組を順に見て、負か `t` より大きい組がなければ false を、最初のそのような組が負なら nil を、`t` より大きければ true を返し（`anyRaiseVal`）、
Hash は `t` に 0 を足したもの（`hashInsert`）になる。途中で止まっても例外で抜けても RuntimeError にならない。出力は変えない。
前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem any_raise_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table hprMs (k + 8) "any_raise_add" [.ref "Hash" pa, .int t] c st = (.ok (anyRaiseVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table hprMs (k + 7)
  have hb : ∃ S2, denote T HashEwoPredRaise.«any_raise_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (anyRaiseVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [HashEwoPredRaise.Code.«any_raise_add_eq»]
    let E1 : Env := [("found", Value.nil), ("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoPredRaise.Code.«any_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("k", Value.int t)] "found" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hprMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) hprMs_free (hprMs_nodef _ (by simp))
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
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hprMs_nodef _ (by simp)) (hprMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTX (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hprMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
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
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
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
  exact ⟨_, table_call (m := HashEwoPredRaise.«any_raise_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoPredRaise
