import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsPredUniq
import SpinelSem.Specs.HashEwoRaiseRestore
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.EnumrOnePredUniqLemmas
import SpinelSem.Specs.EwoUniqSelect

/-!
# tests/programs/hash_slice_cons_pred_uniq.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsPredUniq.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsPredUniq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsPredUniq.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsPredUniq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_pred_uniq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsPredUniq.program =
      { stdout := "true\n4\nnil\nfalse\nfalse\n[[[1, 5], [2, 1]], [[2, 1], [3, 7]]]\n4\nnil\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EwoUniqSelect (uniq_bool_pairs_length)

/-- hash_slice_cons_pred_uniq.rb のメソッド表。 -/
def hcpMs : Methods := [HashSliceConsPredUniq.«slice_any_raise_add», HashSliceConsPredUniq.«cons_uniq_break_add»]

theorem hcpMs_free : EnumrFree hcpMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hcpMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Enumerator#uniq&", "Hash#each_slice", "Hash#each_slice&", "Hash#each_cons",
      "Hash#each_cons&", "Enumerator#%each_pack&"]) :
    NoDef hcpMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `j` 番目の区切りの最初の組の位置を `f j` としたとき、`j` 番目の区切りで `any?` が止まるか（最初の組の値が負か `t` より大きい）。 -/
def headStop (vf : Nat → Int) (f : Nat → Nat) (t : Int) (j : Nat) : Bool := decide (vf (f j) < 0) || decide (vf (f j) > t)

/-- `slice_any_raise_add` の値: `S` 個の区切りのどれでも止まらなければ false、最初に止まる区切りの最初の組の値が負なら nil
（例外で抜ける）、`t` より大きければ true。 -/
def headAnyVal (vf : Nat → Int) (f : Nat → Nat) (S : Nat) (t : Int) : Value :=
  match (List.range S).find? (headStop vf f t) with
  | none => .bool false
  | some j => if vf (f j) < 0 then .nil else .bool true

theorem headAnyVal_of_none {vf : Nat → Int} {f : Nat → Nat} {S : Nat} {t : Int}
    (h : ∀ j < S, headStop vf f t j = false) : headAnyVal vf f S t = .bool false := by
  have : (List.range S).find? (headStop vf f t) = none :=
    List.find?_range_eq_none.2 (fun j hj => by simp [h j hj])
  simp [headAnyVal, this]

theorem headAnyVal_of_some {vf : Nat → Int} {f : Nat → Nat} {S : Nat} {t : Int} {i : Nat} (hi : i < S)
    (hpre : ∀ j < i, headStop vf f t j = false) (hs : headStop vf f t i = true) :
    headAnyVal vf f S t = if vf (f i) < 0 then .nil else .bool true := by
  have : (List.range S).find? (headStop vf f t) = some i :=
    List.find?_range_eq_some.2 ⟨hs, List.mem_range.2 hi, fun j hj => by simp [hpre j hj]⟩
  simp [headAnyVal, this]

/-!
### 区切りの `any?` のブロックを例外で抜け、`rescue` したあとに新しいキーを足す

`slice_any_raise_add(h, n, k)` は `found = nil` のあと、`found = h.each_slice(n).any? { |s| raise IndexError if s[0][1] < 0; s[0][1] > k }` を
`rescue IndexError` で囲み、`h[k] = 0` を実行して `found` を返す。`each_slice(n)` の Enumerator は値を1つ（区切りの配列）渡すので、`any?` は
`enumr_pred_TX` に `hash_slice_enumr_chunkStopsETX` を重ねる（`B` と `X` を真にする）。`true` で止まったときも例外で抜けたときも Hash の
「動いている `each` の数」が呼び出しの前の 0 に戻っているので、`h[k] = 0` は RuntimeError にならない（`hash_set`）。
-/

/-- **`slice_any_raise_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない（数が 0）
とき、`slice_any_raise_add(h, n, t)`（`0 < n < 2^62`）は、区切り（`S` 個）を順に見て、最初の組の値が負か `t` より大きい区切りがなければ
false を、最初のそのような区切りの値が負なら nil を、`t` より大きければ true を返し（`headAnyVal`）、Hash は `t` に 0 を足したもの
（`hashInsert`）になる。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem slice_any_raise_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table hcpMs (kk + 8) "slice_any_raise_add" [.ref "Hash" pa, .int n, .int t] c st =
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
  have hb : ∃ S2, denote (table hcpMs (kk + 7)) HashSliceConsPredUniq.«slice_any_raise_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok (headAnyVal vf f S t), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) := by
    rw [HashSliceConsPredUniq.Code.«slice_any_raise_add_eq»]
    let E1 : Env := [("found", Value.nil), ("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [HashSliceConsPredUniq.Code.«slice_any_raise_add», rescueM, RubyM.bind_run, var_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    have hE1 : Env.set [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] "found" .nil = E1 := by
      simp [E1, Env.set, List.filter]
    simp only [hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hln : List.lookup "n" E1 = some (.int K) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hln]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hcpMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) (n := K) hcpMs_free (hcpMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ j < i, headStop vf f t j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, headStop vf f t j = false) ∧ ¬ vf (f i) < 0 ∧ vf (f i) > t
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ s.out = st.out ∧
      s.frames = E1 :: st.frames ∧ ∃ i < S, (∀ j < i, headStop vf f t j = false) ∧ vf (f i) < 0
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
    have hpack := hash_slice_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (hcpMs_nodef _ (by simp)) (hcpMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TX (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hcpMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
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
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (f i) < 0
        · right
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨⟨_, rfl⟩, ho, ?_, i, hil, hJ, hneg⟩⟩
          show restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames
          rw [hres]
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [bindO_ok, hlk']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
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
      ⟨cl, mm, rv, rfl, ⟨⟨rv', hrv⟩, ho, hfr, i, hi, hpre, hneg⟩, hX⟩
    · have hval : headAnyVal vf f S t = .bool false := headAnyVal_of_none hJn
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, rescueO]
      have l1 : List.lookup "h" (E1.set "found" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "found" (.bool false)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "found" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : headAnyVal vf f S t = .bool true := by
        rw [headAnyVal_of_some hi hpre (by simp [headStop, hgt])]
        simp [hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, rescueO, Bool.not_false]
      have l1 : List.lookup "h" (E1.set "found" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E1, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E1.set "found" (.bool true)) = some (.int t) := by
        simp [E1, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E1.set "found" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · simp only [Error.exc.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have hval : headAnyVal vf f S t = .nil := by
        rw [headAnyVal_of_some hi hpre (by simp [headStop, hneg])]
        simp [hneg]
      have hg1 := hg0 _ (hX trivial)
      have hcb := callBlockO_exc (st := ⟨E1, st.out, H1, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, bindO_error, WiEachStops.indexError_catches]
      simp only [show ("IndexError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        RubyM.pure_run, bindO_ok]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, hlh, hlk, dispatch_hash]
      rw [hash_set (st := { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, E1, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsPredUniq.«slice_any_raise_add») rfl rfl hb, ho, hg⟩

/-!
### 窓の `uniq` のブロックを `break` で抜けたあとに新しいキーを足す

`cons_uniq_break_add(h, n, k)` は `r = h.each_cons(n).uniq { |w| break nil if w[0][1] < 0; w[0][0] > k }` のあとに `h[k] = 0` を実行して
`r` を返す。`uniq` は `enumr_uniq_TX` に `hash_cons_enumr_chunkStopsETX` を重ねる（`B` を真にする）。外の `break` は `callBlockO_brkOut` が
受け止める。
-/

/-- **`cons_uniq_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目のキーは整数 `kf j`、値は整数 `vf j`）で、動いている
`each` がない（数が 0）とき、`cons_uniq_break_add(h, n, t)`（`0 < n < 2^62`）は、窓（`S = es.length + 1 - n` 個）の最初の組の値に負の
ものがあれば nil を、なければ「最初の組のキーが `t` より大きいか」で分けて最初の窓だけを残した配列（長さは `uniqByL` と同じ）を返す。
Hash は `t` に 0 を足したもの（`hashInsert`）になる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem cons_uniq_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (n t : Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ v st', table hcpMs (kk + 8) "cons_uniq_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok v, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      (if (List.range (es.length + 1 - n.toNat)).any (fun j => decide (vf j < 0)) then v = .nil
        else ∃ p xs, v = .ref "Array" p ∧ arrGet st'.heap p = some xs ∧
          xs.length = (uniqByL (fun j => decide (kf j > t)) (List.range (es.length + 1 - n.toNat))).length) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨S, hSd⟩ : ∃ S, es.length + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hb : ∃ v S2, denote (table hcpMs (kk + 7)) HashSliceConsPredUniq.«cons_uniq_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok v, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
        (if (List.range S).any (fun j => decide (vf j < 0)) then v = .nil
          else ∃ p xs, v = .ref "Array" p ∧ arrGet S2.heap p = some xs ∧
            xs.length = (uniqByL (fun j => decide (kf j > t)) (List.range S)).length) := by
    rw [HashSliceConsPredUniq.Code.«cons_uniq_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [HashSliceConsPredUniq.Code.«cons_uniq_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hln]
    obtain ⟨fs1, hcs, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hcpMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) hcpMs_free (hcpMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcs]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, ¬ vf j < 0) ∧ Z.map Prod.snd = (List.range i).map (fun j => Value.bool (decide (kf j > t)))
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ j < S, vf j < 0
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
    have hpack := hash_cons_enumr_chunkStopsETX (B := True) (X := False)
      (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (hcpMs_nodef _ (by simp)) (hcpMs_nodef _ (by simp)) (by simp [hH1, n0]; omega) (by simp [hH1, n0]; omega)
      (fun j hj => by simp at hj ⊢; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1
      (hashGet_append_left (hashGet_append_left hh)) hK hK' hfuel
    rw [hSd] at hpack
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_TX (k := kk + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hcpMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J Q rfl
      (fun i Z s e h => h) (fun i Z s H h _ => h) (fun e s H h _ _ => h) (fun i Z s j o h _ => h)
      ⟨rfl, rfl, by simp, by simp⟩
      (by
        intro i hil Z s v ⟨ho, hfr, hJ, hZ⟩ _ hR
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocConsR_at hR (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hkey : es[i].1 = .int (kf i) := hk _ hjt
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hlw, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlw, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hkey]
          simp only [bindO_ok, hlk']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, hfr', ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · exact hneg
          · rw [List.map_append, hZ, List.range_succ]
            simp only [List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, hu, ho, hfr, hJn, hZ⟩ | ⟨_, _, _, _, ⟨he, _⟩, _⟩ |
      ⟨d', w, rfl, -, ⟨he, ho, hfr, j, hj, hneg⟩, hB⟩
    · have hall : (List.range S).any (fun j => decide (vf j < 0)) = false := by
        rw [List.any_eq_false]
        intro j hj
        simpa using hJn j (List.mem_range.1 hj)
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd hu (fun h => by simp at h) (hashGet_append_left hh)
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.ref "Array" (H1.length + 1))) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.ref "Array" (H1.length + 1)), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, ?_⟩
      · exact hashGet_of_eq (by
          have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          simp [hlt])
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, by rw [arrGet_set_ne (by simp [H1]; omega)]; exact hZa, ?_⟩
        rw [List.length_map, uniq_bool_pairs_length (fun j => decide (kf j > t)) Z (List.range S) hZ]
    · cases he
    · cases he
      have hany : (List.range S).any (fun j => decide (vf j < 0)) = true := by
        rw [List.any_eq_true]; exact ⟨j, List.mem_range.2 hj, by simpa using hneg⟩
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap pa = some (es, d, 0) :=
        hashGet_upd (hB trivial) (fun h => by simp at h) (hashGet_append_left hh)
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
  exact ⟨v, _, table_call (m := HashSliceConsPredUniq.«cons_uniq_break_add») rfl rfl hb, ho, hg, hv⟩

end SpinelSem.Specs.HashSliceConsPredUniq
