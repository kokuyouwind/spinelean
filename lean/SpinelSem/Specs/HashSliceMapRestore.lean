import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceMapRestore
import SpinelSem.Specs.HashEwoRaiseRestore
import SpinelSem.HashSliceConsContentsLemmas

/-!
# tests/programs/hash_slice_map_restore.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceMapRestore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceMapRestore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceMapRestore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceMapRestore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_map_restore.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceMapRestore.program =
      { stdout := "nil\n4\n[5, -1]\n[]\nnil\n5\n[1, 2]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_map_restore.rb のメソッド表。 -/
def hsmMs : Methods := [HashSliceMapRestore.«slice_map_raise_add», HashSliceMapRestore.«cons_map_break_add»]

theorem hsmMs_free : EnumrFree hsmMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hsmMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&",
      "Enumerator#%each_pack&"]) :
    NoDef hsmMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `j` 番目の区切り・窓の最初の組の位置を `f j` とした、`S` 個の最初の組の値の配列。 -/
def headVals (vf : Nat → Int) (f : Nat → Nat) (S : Nat) : List Value := (List.range S).map (fun j => .int (vf (f j)))

/-- `S` 個の区切り・窓のどれかの最初の組の値が `t` より大きい。 -/
def headOver (vf : Nat → Int) (f : Nat → Nat) (S : Nat) (t : Int) : Bool := (List.range S).any (fun j => decide (vf (f j) > t))

theorem headVals_succ (vf : Nat → Int) (f : Nat → Nat) (i : Nat) :
    headVals vf f (i + 1) = headVals vf f i ++ [.int (vf (f i))] := by
  simp [headVals, List.range_succ]

theorem headOver_false_iff (vf : Nat → Int) (f : Nat → Nat) (S : Nat) (t : Int) :
    headOver vf f S t = false ↔ ∀ j < S, ¬ vf (f j) > t := by
  simp [headOver, List.any_eq_false]

theorem headOver_true_iff (vf : Nat → Int) (f : Nat → Nat) (S : Nat) (t : Int) :
    headOver vf f S t = true ↔ ∃ j < S, vf (f j) > t := by
  simp [headOver, List.any_eq_true]

/-!
### 区切りの `map` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`slice_map_raise_add(h, n, k)` は `r = nil` のあと、`r = h.each_slice(n).map { |s| raise IndexError if s[0][1] > k; s[0][1] }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `r` を返す。`each_slice(n)` の Enumerator は値を1つ（区切りの配列）渡すので、`map` は
`enumr_map_stopsE_TX` に `hash_slice_enumr_chunkStopsETX` を重ねる（`B` と `X` を真にする）。利用者のブロックが例外で抜けたときも Hash の
「動いている `each` の数」が呼び出しの前の 0 に戻っているので、`h[k] = 0` は RuntimeError にならない（`hash_set`）。
-/

/-- **`slice_map_raise_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない（数が 0）
とき、`slice_map_raise_add(h, n, t)`（`0 < n < 2^62`）は、区切り（`S` 個）の最初の組の値に `t` より大きいものがあれば nil を、なければ
区切りの最初の組の値を順に並べた新しい配列を返し、Hash は `t` に 0 を足したもの（`hashInsert`）になる。例外で抜けても RuntimeError に
ならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem slice_map_raise_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ v st', table hsmMs (kk + 8) "slice_map_raise_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok v, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      (if headOver vf (· * n.toNat) (sliceLen es.length n.toNat) t then v = .nil
        else ∃ p, v = .ref "Array" p ∧ arrGet st'.heap p = some (headVals vf (· * n.toNat) (sliceLen es.length n.toNat))) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen es.length K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd]
  let f : Nat → Nat := (· * K)
  have hb : ∃ v S2, denote (table hsmMs (kk + 7)) HashSliceMapRestore.«slice_map_raise_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
        (if headOver vf f S t then v = .nil
          else ∃ p, v = .ref "Array" p ∧ arrGet S2.heap p = some (headVals vf f S)) := by
    rw [HashSliceMapRestore.Code.«slice_map_raise_add_eq»]
    let E1 : Env := [("r", Value.nil), ("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [HashSliceMapRestore.Code.«slice_map_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] "r" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hln : List.lookup "n" E1 = some (.int K) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hsmMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) (n := K) hsmMs_free (hsmMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, ¬ vf (f j) > t) ∧ vs = headVals vf f i
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ j < S, vf (f j) > t
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
    have hpack := hash_slice_enumr_chunkStopsETX (B := True) (X := True) (W := fun j => False ∨ j = H1.length)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1 ++ [.arr []])
      (hsmMs_nodef _ (by simp)) (hsmMs_nodef _ (by simp)) (by simp [hH1, n0]) (by simp [hH1, n0]; omega)
      (fun j hj => by simp at hj ⊢; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1
      (hashGet_append_left (hashGet_append_left hh)) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hsmMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h)
      ⟨rfl, rfl, by simp, by simp [headVals]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hJ, hvs⟩ _ _ hR
        have hjL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (Nat.lt_min.2 ⟨hK, by omega⟩)
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (f i)) := hv _ hjt
        let Ex : Env := E1.set "s" (.ref "Array" q)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E1, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf (f i) > t
        · right; right
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, i, hil, hgt⟩⟩
          show restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames
          rw [hres]
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_, ?_⟩
          · show restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames
            rw [hres]
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · exact hgt
          · rw [hvs, headVals_succ])
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hJn, hvs⟩ | ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, j, hj, hgt⟩, hX⟩ |
      ⟨d', w, rfl, -, ⟨⟨_, he⟩, _⟩, _⟩
    · have hall : headOver vf f S t = false := (headOver_false_iff _ _ _ _).2 hJn
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "r" (.ref "Array" H1.length)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "r" (.ref "Array" H1.length)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "r" (.ref "Array" H1.length), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        rw [arrGet_set_ne (by simp [H1]; omega), hget, hvs]
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hany : headOver vf f S t = true := (headOver_true_iff _ _ _ _).2 ⟨j, hj, hgt⟩
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd (hX trivial) (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E1, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashSliceMapRestore.«slice_map_raise_add») rfl rfl hb, ho, hg, hv⟩

/-!
### 窓の `map` のブロックを `break` で抜けたあとに新しいキーを足す

`cons_map_break_add(h, n, k)` は `r = h.each_cons(n).map { |w| break nil if w[0][1] > k; w[0][0] }` のあとに `h[k] = 0` を実行して
`r` を返す。`map` は `enumr_map_stopsE_TX` に `hash_cons_enumr_chunkStopsETX` を重ねる（`B` を真にする）。外の `break` は
`callBlockO_brkOut` が受け止める。
-/

/-- **`cons_map_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目のキーは整数 `kf j`、値は整数 `vf j`）で、動いている
`each` がない（数が 0）とき、`cons_map_break_add(h, n, t)`（`0 < n < 2^62`）は、窓（`es.length + 1 - n` 個）の最初の組の値に `t` より
大きいものがあれば nil を、なければ窓の最初の組のキーを順に並べた新しい配列を返し、Hash は `t` に 0 を足したもの（`hashInsert`）に
なる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem cons_map_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (n t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ v st', table hsmMs (kk + 8) "cons_map_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok v, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      (if headOver vf id (es.length + 1 - n.toNat) t then v = .nil
        else ∃ p, v = .ref "Array" p ∧ arrGet st'.heap p = some (headVals kf id (es.length + 1 - n.toNat))) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨S, hSd⟩ : ∃ S, es.length + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hb : ∃ v S2, denote (table hsmMs (kk + 7)) HashSliceMapRestore.«cons_map_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
        (if headOver vf id S t then v = .nil
          else ∃ p, v = .ref "Array" p ∧ arrGet S2.heap p = some (headVals kf id S)) := by
    rw [HashSliceMapRestore.Code.«cons_map_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [HashSliceMapRestore.Code.«cons_map_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hln]
    obtain ⟨fs1, hcs, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hsmMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) hsmMs_free (hsmMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcs]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, ¬ vf (id j) > t) ∧ vs = headVals kf id i
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ j < S, vf (id j) > t
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
    have hpack := hash_cons_enumr_chunkStopsETX (B := True) (X := False) (W := fun j => False ∨ j = H1.length)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1 ++ [.arr []])
      (hsmMs_nodef _ (by simp)) (hsmMs_nodef _ (by simp)) (by simp [hH1, n0]) (by simp [hH1, n0]; omega)
      (fun j hj => by simp at hj ⊢; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1
      (hashGet_append_left (hashGet_append_left hh)) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hsmMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i vs s e h => h) (fun i vs s H h _ => h) (fun e s H h _ _ => h) (fun i vs s o h => h)
      ⟨rfl, rfl, by simp, by simp [headVals]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, hJ, hvs⟩ _ _ hR
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocConsR_at hR (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i].2 = .int (vf (id i)) := hv _ hjt
        have hkey : es[i].1 = .int (kf (id i)) := hk _ hjt
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlw, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hgt : vf (id i) > t
        · right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hil, hgt⟩⟩
          show restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · left
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlw, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hkey]
          simp only [retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_, ?_⟩
          · show restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · exact hgt
          · rw [hvs, headVals_succ])
    rcases hcase with ⟨vs, rfl, -, -, hget, hu, ho, hfr, hJn, hvs⟩ | ⟨_, _, _, _, ⟨he, _⟩, _⟩ |
      ⟨d', w, rfl, -, ⟨he, ho, hfr, j, hj, hgt⟩, hB⟩
    · have hall : headOver vf id S t = false := (headOver_false_iff _ _ _ _).2 hJn
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" H1.length)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" H1.length)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" H1.length), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        rw [arrGet_set_ne (by simp [H1]; omega), hget, hvs]
    · cases he
    · cases he
      have hany : headOver vf id S t = true := (headOver_true_iff _ _ _ _).2 ⟨j, hj, hgt⟩
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd (hB trivial) (fun h => by simp [H1] at h; omega) (hashGet_append_left hh)
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, by simp [hany]⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨v, S2, hb, ho, hg, hv⟩ := hb
  exact ⟨v, _, table_call (m := HashSliceMapRestore.«cons_map_break_add») rfl rfl hb, ho, hg, hv⟩

end SpinelSem.Specs.HashSliceMapRestore
