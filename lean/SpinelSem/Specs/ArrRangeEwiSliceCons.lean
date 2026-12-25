import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrRangeEwiSliceCons
import SpinelSem.ArrEwiSliceConsLemmas
import SpinelSem.EnumrChainLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak

/-!
# tests/programs/arr_range_ewi_slice_cons.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrRangeEwiSliceCons.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrRangeEwiSliceCons.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrRangeEwiSliceCons.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrRangeEwiSliceCons

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_range_ewi_slice_cons.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrRangeEwiSliceCons.program =
      { stdout := "true\nfalse\nnil\n[[4, 2], [1, 3]]\nnil\n2\n-1\n1\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)

/-- arr_range_ewi_slice_cons.rb のメソッド表。 -/
def aeMs : Methods := [ArrRangeEwiSliceCons.«arr_ewi_slice_any», ArrRangeEwiSliceCons.«arr_ewi_slice_find»,
  ArrRangeEwiSliceCons.«arr_ewi_cons_count_up», ArrRangeEwiSliceCons.«range_ewi_cons_index»]

theorem aeMs_free : EnumrFree aeMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem aeMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Enumerator#each_slice", "Enumerator#each_slice&",
      "Enumerator#each_cons", "Enumerator#each_cons&", "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&",
      "Enumerator#find&", "Enumerator#%each_pack&", "Array#[]"]) :
    NoDef aeMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 配列の `each_with_index` の Enumerator に重ねた `each_slice(k)` の `any?` で、区切りの最初の値と番号を比べる

`arr_ewi_slice_any(xs, k, t)` は
`xs.each_with_index.each_slice(k).any? { |s| break nil if s[0][0] < t; s[0][0] > s[0][1] }`。区切りの値は `[x, 番号]` で、
`j` 番目の区切りの `t` 番目は `xs` の `j * k + t` 番目の値と番号 `j * k + t`（`heldArrEwi_at`）。ブロックは何も書き換えない。
-/

/-- **`arr_ewi_slice_any` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_slice_any(xs, k, t)`
（`0 < k < 2^62`）は、`k` 個ずつの区切りを先頭から見て、最初の値が `t` より小さい区切りに先に出会えば nil を（`break nil`）、
最初の値がその番号より大きい区切りに先に出会えば true を、どちらにも出会わなければ false を返す（`breakPredVal`）。
出力は変えず、配列は元のまま。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_ewi_slice_any_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table aeMs (kk + 8) "arr_ewi_slice_any" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (breakPredVal (sliceLen ys.length n.toNat) (fun j => decide (vf (j * n.toNat) < t))
        (fun j => decide ((j : Int) * (n.toNat : Int) < vf (j * n.toNat))) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table aeMs (kk + 7)) ArrRangeEwiSliceCons.«arr_ewi_slice_any».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf (j * K) < t)) (fun j => decide ((j : Int) * (K : Int) < vf (j * K)))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ arrGet S2.heap pa = some ys := by
    rw [ArrRangeEwiSliceCons.Code.«arr_ewi_slice_any_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeEwiSliceCons.Code.«arr_ewi_slice_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := aeMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) aeMs_free (aeMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := aeMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) aeMs_free (aeMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf (j * K) < t)
    let hit : Nat → Bool := fun j => decide ((j : Int) * (K : Int) < vf (j * K))
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpack := arr_ewi_slice_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2)
      aeMs_free (aeMs_nodef _ (by simp)) id id id hO hya2 hf2 hr2 hm2 ha2 hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (aeMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun s e h => h)
      (fun _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, -, hqg, hidx, -, hjt, hpg⟩ := heldArrEwi_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : ys[i * K] = .int (vf (i * K)) := hv _ hjt
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hval]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (i * K) < t
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hval]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, hneg], ?_⟩
            by_cases hk : (i : Int) * (K : Int) < vf (i * K)
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : (j : Int) * (K : Int) < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → arrGet H pa = some ys := fun H hu => hu.arrGet id hya2
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwiSliceCons.«arr_ewi_slice_any») rfl rfl hb, ho, hg⟩
/-!
### 同じ形の `find` で、見つけた区切りを返す

`arr_ewi_slice_find(xs, k, t)` は
`xs.each_with_index.each_slice(k).find { |s| break nil if s[0][0] < 0; s[0][0] > t }`。見つけたときに返す区切りは
`[x, 番号]` の配列（`ArrEwiWinAt`）。
-/

/-- `find` が返す区切り・窓: 値 `r` は番地 `L` 以上の配列で、長さ `len`。その `j` 番目は番地 `L` 以上の配列 `[ys[b + j], b + j]`。 -/
def ArrEwiWinAt (H : Heap) (r : Value) (ys : List Value) (b len L : Nat) : Prop :=
  ∃ w xs, r = .ref "Array" w ∧ L ≤ w ∧ arrGet H w = some xs ∧ xs.length = len ∧
    ∀ j < len, ∃ p, arrIndex xs j = .ref "Array" p ∧ L ≤ p ∧
      ∃ hj : b + j < ys.length, arrGet H p = some [ys[b + j], .int ((b + j : Nat) : Int)]

/-- 番地 `L` より前だけを書き換えても `ArrEwiWinAt` は崩れない。 -/
theorem ArrEwiWinAt.stab {X : Nat → Prop} {H H' : Heap} {r : Value} {ys : List Value} {b len L : Nat}
    (h : ArrEwiWinAt H r ys b len L) (hX : ∀ x, X x → x < L) (hu : HeapUpd X H H') :
    ArrEwiWinAt H' r ys b len L := by
  have hn : ∀ y, L ≤ y → ¬ X y := fun y hy hx => by have := hX _ hx; omega
  obtain ⟨w, xs, hr, hLw, hw, hl, hall⟩ := h
  refine ⟨w, xs, hr, hLw, hu.arrGet (hn _ hLw) hw, hl, fun j hj => ?_⟩
  obtain ⟨p, hi, hLp, hjt, hp⟩ := hall j hj
  exact ⟨p, hi, hLp, hjt, hu.arrGet (hn _ hLp) hp⟩

/-- **`arr_ewi_slice_find` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_slice_find(xs, k, t)`
（`0 < k < 2^62`）は、`k` 個ずつの区切りを先頭から見て、最初の値が負の区切りにも `t` より大きい区切りにも出会わないか、先に負の
区切りに出会えば（`break nil`）nil を返す。先に `t` より大きい `i` 番目の区切りに出会えば、その区切りを返す。区切りの `j` 番目は
`[xs[i * k + j], i * k + j]`（`ArrEwiWinAt`）。出力は変えず、配列は元のまま。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_ewi_slice_find_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ r st', table aeMs (kk + 8) "arr_ewi_slice_find" [.ref "Array" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys ∧
      ((r = .nil ∧ ((∀ j < sliceLen ys.length n.toNat,
            (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∨
          ∃ i < sliceLen ys.length n.toNat,
            (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧ vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen ys.length n.toNat,
          (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) > t ∧
          ArrEwiWinAt st'.heap r ys (i * n.toNat) (min n.toNat (ys.length - i * n.toNat)) st.heap.length) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  let stop : Nat → Bool := fun j => decide (g j < 0) || decide (g j > t)
  let Spec : Value → Heap → Prop := fun r H => arrGet H pa = some ys ∧
    ((r = .nil ∧ ((∀ j < S, stop j = false) ∨ ∃ i < S, (∀ j < i, stop j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, stop j = false) ∧ ¬ g i < 0 ∧ g i > t ∧
        ArrEwiWinAt H r ys (i * K) (min K (ys.length - i * K)) st.heap.length)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ r S2, denote (table aeMs (kk + 7)) ArrRangeEwiSliceCons.«arr_ewi_slice_find».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrRangeEwiSliceCons.Code.«arr_ewi_slice_find_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeEwiSliceCons.Code.«arr_ewi_slice_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := aeMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) aeMs_free (aeMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := aeMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) aeMs_free (aeMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧
        ArrEwiWinAt s.heap v ys (i * K) (min K (ys.length - i * K)) st.heap.length
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpack := arr_ewi_slice_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2)
      aeMs_free (aeMs_nodef _ (by simp)) id id id hO hya2 hf2 hr2 hm2 ha2 hfuel hK hK'
    have hH2 : st.heap.length ≤ H2.length := by simp [H2, H1]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (aeMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun v s e h => h)
      (fun v s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6,
        a7.stab (fun x hx => hx.elim) hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, -, hjt, hpg⟩ := heldArrEwi_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : ys[i * K] = .int (vf (i * K)) := hv _ hjt
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hval]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (i * K) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hval]
          simp -implicitDefEqProofs only [bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            have hk : t < vf (i * K) := by
              by_cases hk : t < vf (i * K)
              · exact hk
              · simp [hk] at ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, g, hneg], by simp [hit, g, hk], q0, ps, rfl, by omega, hqg, ?_,
              fun j hj => ?_⟩
            · obtain ⟨q1, ps1, he1, -, hg1, hl1, -⟩ := hR
              cases he1
              obtain rfl := Option.some.inj (hqg.symm.trans hg1)
              exact hl1
            · obtain ⟨q1, ps1, p, he1, -, hg1, hidx1, hpl, hjtj, hpgj⟩ := heldArrEwi_at hR (t := j) hj
              cases he1
              obtain rfl := Option.some.inj (hqg.symm.trans hg1)
              exact ⟨p, hidx1, by omega, hjtj, hpgj⟩
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → arrGet H pa = some ys := fun H hu => hu.arrGet id hya2
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hsm⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hit, decide_eq_true_eq] at hh'
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inr ⟨i, hi, hpre, hb, hh', hsm⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hi, hpre, hb⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrRangeEwiSliceCons.«arr_ewi_slice_find») rfl rfl hb, ho, hg, hspec⟩

/-!
### 配列の `each_with_index` の Enumerator に重ねた `each_cons(k)` の `count` で、窓の2番目の値を読む

`arr_ewi_cons_count_up(xs, k)` は
`xs.each_with_index.each_cons(k).count { |s| break -1 if s[1][0] < 0; s[0][0] < s[1][0] }`。窓の値は `[x, 番号]` で、
`j` 番目の窓の `t` 番目は `xs` の `j + t` 番目の値と番号 `j + t`（`heldArrEwiC_at`）。
-/

/-- **`arr_ewi_cons_count_up` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_cons_count_up(xs, k)`
（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、2番目の値が負の窓がなければ、2番目の値が最初の値より大きい窓の数を、
あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えず、配列は元のまま。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem arr_ewi_cons_count_up_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ys.length → Fits c.mode (j : Int)) :
    ∃ st', table aeMs (kk + 8) "arr_ewi_cons_count_up" [.ref "Array" pa, .int n] c st =
      (.ok (breakCntVal ((ys.length + 1 - n.toNat)) (fun j => decide (vf (j + 1) < 0))
        (fun j => decide (vf j < vf (j + 1))) (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧
      arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK2 : 1 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (ys.length + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table aeMs (kk + 7)) ArrRangeEwiSliceCons.«arr_ewi_cons_count_up».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int K] } =
        (.ok (breakCntVal S (fun j => decide (vf (j + 1) < 0)) (fun j => decide (vf j < vf (j + 1)))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ arrGet S2.heap pa = some ys := by
    rw [ArrRangeEwiSliceCons.Code.«arr_ewi_cons_count_up_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K)]
    simp -implicitDefEqProofs only [ArrRangeEwiSliceCons.Code.«arr_ewi_cons_count_up», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := aeMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) aeMs_free (aeMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := aeMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) aeMs_free (aeMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf (j + 1) < 0)
    let hit : Nat → Bool := fun j => decide (vf j < vf (j + 1))
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpack := arr_ewi_cons_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2)
      aeMs_free (aeMs_nodef _ (by simp)) (fun _ hj => hj.elim) id id id hO hya2 hf2 hr2 hm2 ha2 hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TX (k := kk + 2) (a := n1) (h := H2)
      (aeMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun _ _ _ _ h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hJ, hm⟩ _ hR
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := heldArrEwiC_at hR (t := 0) (by omega)
        obtain ⟨q0', ps', r0, hq0e, -, hqg', hidx1, -, hjt1, hrg⟩ := heldArrEwiC_at hR (t := 1) hK2
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hidx1' : arrIndex ps 1 = .ref "Array" r0 := hidx1
        have hval : ys[i] = .int (vf i) := hv _ hjt
        have hval1 : ys[i + 1] = .int (vf (i + 1)) := hv _ hjt1
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1', lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero, hval1]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf (i + 1) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero, hval]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1', dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero, hval1]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_lt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, by simp, HeapUpd.refl _ _, ho, hfr', ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk : vf i < vf (i + 1) <;> simp [hk, hit])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → arrGet H pa = some ys := fun H hu => hu.arrGet id hya2
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hpre, hm⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j hj), hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwiSliceCons.«arr_ewi_cons_count_up») rfl rfl hb, ho, hg⟩

/-!
### Range の `each_with_index` の Enumerator に重ねた `each_cons(k)` の `find_index` で、窓の2番目の番号と値を読む

`range_ewi_cons_index(lo, up, k, u, t)` は
`(lo..up).each_with_index.each_cons(k).find_index { |s| break nil if s[1][1] > t; s[1][0] == u }`。`j` 番目の窓の `s[1]` は
`[lo + j + 1, j + 1]`。
-/

/-- **`range_ewi_cons_index` の仕様**: `range_ewi_cons_index(lo, up, k, u, t)`（`2 ≤ k < 2^62`）は、Range `lo..up` の値と番号の組の
長さ `k` の窓を先頭から見て、2番目の番号が `t` より大きい窓に先に出会えば nil を（`break nil`）、2番目の値が `u` の窓に先に
出会えばその位置を、どちらにも出会わなければ nil を返す（`breakIdxVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より
小さいこと、要素の数までの整数がモードに収まること。 -/
theorem range_ewi_cons_index_call (kk : Nat) (lo up n u t : Int) (c : Ctx) (st : St)
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table aeMs (kk + 8) "range_ewi_cons_index" [.int lo, .int up, .int n, .int u, .int t] c st =
      (.ok (breakIdxVal (rangeLen lo up false + 1 - n.toNat) (fun j => decide (t < ((j + 1 : Nat) : Int)))
        (fun j => decide (lo + ((j + 1 : Nat) : Int) = u))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK2 : 1 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let ys := rangeVals lo up false
  have hyl : ys.length = rangeLen lo up false := rangeVals_length _ _ _
  let S := (rangeLen lo up false + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by rw [hyl]; show j < rangeLen lo up false + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table aeMs (kk + 7)) ArrRangeEwiSliceCons.«range_ewi_cons_index».body c
        { st with env := ["lo", "up", "k", "u", "t"].zip [Value.int lo, .int up, .int K, .int u, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (t < ((j + 1 : Nat) : Int)))
          (fun j => decide (lo + ((j + 1 : Nat) : Int) = u))), S2) ∧ S2.out = st.out := by
    rw [ArrRangeEwiSliceCons.Code.«range_ewi_cons_index_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [ArrRangeEwiSliceCons.Code.«range_ewi_cons_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := aeMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) aeMs_free (aeMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := aeMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) aeMs_free (aeMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (t < ((j + 1 : Nat) : Int))
    let hit : Nat → Bool := fun j => decide (lo + ((j + 1 : Nat) : Int) = u)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.range lo up false) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := range_ewi_cons_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk + 2)
      (a := n1) (b := n0) (c := c) (h := H2)
      aeMs_free (aeMs_nodef _ (by simp)) (fun _ hj => hj.elim) id id hO hf2 hr2 hm2 ha2 hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := kk + 2) (a := n1) (h := H2)
      (aeMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      (fun j hj => hfit j (by simp at hj; omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hil' : i < S := by simpa using hil
        obtain ⟨q0, ps, r0, rfl, -, hqg, hidx1, -, hjt1, hrg⟩ := heldArrEwiC_at hR (t := 1) hK2
        rw [rangeVals_getElem] at hrg
        have hidx1' : arrIndex ps 1 = .ref "Array" r0 := hidx1
        let Ex : Env := E0.set "s" (.ref "Array" q0)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx1', dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < ((i + 1 : Nat) : Int)
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil', rfl, hJ,
            by simp -implicitDefEqProofs only [brk, decide_eq_true_eq]; exact hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1', dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil', hJ, by simp [brk]; omega, ?_⟩
            by_cases hk : lo + ((i : Int) + 1) = u
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : lo + ((j : Int) + 1) = u
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j (by simpa using hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hi hpre hb]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrRangeEwiSliceCons.«range_ewi_cons_index») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrRangeEwiSliceCons
