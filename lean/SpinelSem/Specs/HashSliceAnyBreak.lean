import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceAnyBreak
import SpinelSem.Specs.HashSliceConsPredUniq

/-!
# tests/programs/hash_slice_any_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceAnyBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceAnyBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceAnyBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceAnyBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_any_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceAnyBreak.program =
      { stdout := "true\n4\nnil\nfalse\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashSliceConsPredUniq (headStop headAnyVal headAnyVal_of_none headAnyVal_of_some)

/-- hash_slice_any_break.rb のメソッド表。 -/
def hsabMs : Methods := [HashSliceAnyBreak.«slice_any_break_add»]

theorem hsabMs_free : EnumrFree hsabMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hsabMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Hash#each_slice", "Hash#each_slice&", "Enumerator#%each_pack&"]) :
    NoDef hsabMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 区切りの `any?` のブロックを利用者の `break` で抜けたあとに新しいキーを足す

`slice_any_break_add(h, n, k)` は `r = h.each_slice(n).any? { |s| break nil if s[0][1] < 0; s[0][1] > k }` のあと `h[k] = 0` を実行して
`r` を返す。`any?` は `enumr_pred_TXB`（利用者のブロックの `break` を通す形）に `hash_slice_enumr_chunkStopsETX` を重ねる（`B` を真にする）。
外の `break` は `any?` をそのまま抜けて、メソッドの中の `callBlockO_brkOut` が受け止める。値は例外で抜ける `slice_any_raise_add` と同じ
`headAnyVal` になる。
-/

/-- **`slice_any_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない（数が 0）
とき、`slice_any_break_add(h, n, t)`（`0 < n < 2^62`）は、区切り（`S` 個）を順に見て、最初の組の値が負か `t` より大きい区切りがなければ
false を、最初のそのような区切りの値が負なら（`break nil` で）nil を、`t` より大きければ true を返し（`headAnyVal`）、Hash は `t` に 0 を
足したもの（`hashInsert`）になる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem slice_any_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table hsabMs (kk + 8) "slice_any_break_add" [.ref "Hash" pa, .int n, .int t] c st =
        (.ok (headAnyVal vf (· * n.toNat) (sliceLen es.length n.toNat) t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen es.length K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd]
  let f : Nat → Nat := (· * K)
  have hb : ∃ S2, denote (table hsabMs (kk + 7)) HashSliceAnyBreak.«slice_any_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok (headAnyVal vf f S t), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) := by
    rw [HashSliceAnyBreak.Code.«slice_any_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [HashSliceAnyBreak.Code.«slice_any_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hsabMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) hsabMs_free (hsabMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, headStop vf f t j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, headStop vf f t j = false) ∧ ¬ vf (f i) < 0 ∧ vf (f i) > t
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, headStop vf f t j = false) ∧ vf (f i) < 0
    have hpack := hash_slice_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (hsabMs_nodef _ (by simp)) (hsabMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hsabMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hjL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocSliceR_at hR (t := 0) (Nat.lt_min.2 ⟨hK, by omega⟩)
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i * K].2 = .int (vf (f i)) := hv _ hjt
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (f i) < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [bindO_ok, hlk']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_⟩
            by_cases hg : vf (f i) > t
            · exact hg
            · simp [show ¬ (t < vf (f i)) from hg] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hg : vf (f j) > t
              · simp [show t < vf (f j) from hg] at ht
              · simp [headStop, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, hgt⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hi, hpre, hneg⟩, hB⟩
    · have hval : headAnyVal vf f S t = .bool false := headAnyVal_of_none hJn
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool false)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : headAnyVal vf f S t = .bool true := by
        rw [headAnyVal_of_some hi hpre (by simp [headStop, hgt])]
        simp [hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run, Bool.not_false]
      have l1 : List.lookup "h" (E0.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool true)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hval : headAnyVal vf f S t = .nil := by
        rw [headAnyVal_of_some hi hpre (by simp [headStop, hneg])]
        simp [hneg]
      have hg1 := hg0 _ (hB trivial)
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashSliceAnyBreak.«slice_any_break_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashSliceAnyBreak
