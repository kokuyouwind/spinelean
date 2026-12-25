import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwiSliceCons
import SpinelSem.ElemsEachSetLemmas
import SpinelSem.EnumrChainLemmas
import SpinelSem.HashEwiSliceConsLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak

/-!
# tests/programs/hash_ewi_slice_cons.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwiSliceCons.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwiSliceCons.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwiSliceCons.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwiSliceCons

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewi_slice_cons.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwiSliceCons.program =
      { stdout := "true\nfalse\nnil\n[[[3, 4], 2], [[4, 1], 3]]\nnil\n2\n-1\n1\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)

/-- hash_ewi_slice_cons.rb のメソッド表。 -/
def heMs : Methods := [HashEwiSliceCons.«hash_ewi_slice_any», HashEwiSliceCons.«hash_ewi_slice_find»,
  HashEwiSliceCons.«hash_ewi_cons_count_up», HashEwiSliceCons.«hash_ewi_cons_index»]

theorem heMs_free : EnumrFree heMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem heMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_index", "Hash#each_with_index&", "Enumerator#each_slice", "Enumerator#each_slice&",
      "Enumerator#each_cons", "Enumerator#each_cons&", "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&",
      "Enumerator#find&", "Enumerator#%each_pack&", "Array#[]"]) :
    NoDef heMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の `each_with_index` の Enumerator に重ねた `each_slice(k)` の `any?` で、区切りの最初の組の値と番号を比べる

`hash_ewi_slice_any(h, k, t)` は
`h.each_with_index.each_slice(k).any? { |s| break nil if s[0][0][1] < t; s[0][0][1] > s[0][1] }`。区切りの値は `[組の配列, 番号]` で、
`j` 番目の区切りの `t` 番目は `h` の `j * k + t` 番目の組と番号 `j * k + t`（`heldEwi_at`）。ブロックは何も書き換えない。
-/

/-- **`hash_ewi_slice_any` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewi_slice_any(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りを先頭から見て、最初の値が `t` より小さい区切りに先に出会えば
nil を（`break nil`）、最初の値がその番号より大きい区切りに先に出会えば true を、どちらにも出会わなければ false を返す
（`breakPredVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに
収まること。 -/
theorem hash_ewi_slice_any_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table heMs (kk + 8) "hash_ewi_slice_any" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (breakPredVal (sliceLen es.length n.toNat) (fun j => decide (vf (j * n.toNat) < t))
        (fun j => decide ((j : Int) * (n.toNat : Int) < vf (j * n.toNat))) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwiSliceCons.«hash_ewi_slice_any».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf (j * K) < t)) (fun j => decide ((j : Int) * (K : Int) < vf (j * K)))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwiSliceCons.Code.«hash_ewi_slice_any_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwiSliceCons.Code.«hash_ewi_slice_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := heMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_slice_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp))
      id id id hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (heMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun s e h => h)
      (fun _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, -, hqg, hidx, -, -, hpg, hjt, hpg1⟩ := heldEwi_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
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
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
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
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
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
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not id (hashGet_append_left (hashGet_append_left hh))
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
  exact ⟨_, table_call (m := HashEwiSliceCons.«hash_ewi_slice_any») rfl rfl hb, ho, hg⟩

/-!
### 同じ形の `find` で、見つけた区切りを返す

`hash_ewi_slice_find(h, k, t)` は
`h.each_with_index.each_slice(k).find { |s| break nil if s[0][0][1] < 0; s[0][0][1] > t }`。見つけたときに返す区切りは
`[組の配列, 番号]` の配列（`HashEwiWinAt`）。
-/

/-- `find` が返す区切り・窓: 値 `r` は番地 `L` 以上の配列で、長さ `len`。その `j` 番目は番地 `L` 以上の配列 `[組の配列, b + j]` で、
組の配列（番地 `L` 以上）の中身は `es` の `b + j` 番目の組 `[k, v]`。 -/
def HashEwiWinAt (H : Heap) (r : Value) (es : List (Value × Value)) (b len L : Nat) : Prop :=
  ∃ w xs, r = .ref "Array" w ∧ L ≤ w ∧ arrGet H w = some xs ∧ xs.length = len ∧
    ∀ j < len, ∃ p qq, arrIndex xs j = .ref "Array" p ∧ L ≤ p ∧ L ≤ qq ∧
      arrGet H p = some [.ref "Array" qq, .int ((b + j : Nat) : Int)] ∧
      ∃ hj : b + j < es.length, arrGet H qq = some [es[b + j].1, es[b + j].2]

/-- 番地 `L` より前だけを書き換えても `HashEwiWinAt` は崩れない。 -/
theorem HashEwiWinAt.stab {X : Nat → Prop} {H H' : Heap} {r : Value} {es : List (Value × Value)} {b len L : Nat}
    (h : HashEwiWinAt H r es b len L) (hX : ∀ x, X x → x < L) (hu : HeapUpd X H H') :
    HashEwiWinAt H' r es b len L := by
  have hn : ∀ y, L ≤ y → ¬ X y := fun y hy hx => by have := hX _ hx; omega
  obtain ⟨w, xs, hr, hLw, hw, hl, hall⟩ := h
  refine ⟨w, xs, hr, hLw, hu.arrGet (hn _ hLw) hw, hl, fun j hj => ?_⟩
  obtain ⟨p, qq, hi, hLp, hLq, hp, hjt, hg⟩ := hall j hj
  exact ⟨p, qq, hi, hLp, hLq, hu.arrGet (hn _ hLp) hp, hjt, hu.arrGet (hn _ hLq) hg⟩

/-- **`hash_ewi_slice_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewi_slice_find(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りを先頭から見て、最初の値が負の区切りにも `t` より大きい
区切りにも出会わないか、先に負の区切りに出会えば（`break nil`）nil を返す。先に `t` より大きい `i` 番目の区切りに出会えば、
その区切りを返す。区切りの `j` 番目は `[h の i * k + j 番目の組, i * k + j]`（`HashEwiWinAt`）。出力は変えず、Hash は元のまま。
前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem hash_ewi_slice_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ r st', table heMs (kk + 8) "hash_ewi_slice_find" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < sliceLen es.length n.toNat,
            (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∨
          ∃ i < sliceLen es.length n.toNat,
            (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧ vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen es.length n.toNat,
          (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) > t ∧
          HashEwiWinAt st'.heap r es (i * n.toNat) (min n.toNat (es.length - i * n.toNat)) st.heap.length) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  let stop : Nat → Bool := fun j => decide (g j < 0) || decide (g j > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < S, stop j = false) ∨ ∃ i < S, (∀ j < i, stop j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, stop j = false) ∧ ¬ g i < 0 ∧ g i > t ∧
        HashEwiWinAt H r es (i * K) (min K (es.length - i * K)) st.heap.length)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ r S2, denote (table heMs (kk + 7)) HashEwiSliceCons.«hash_ewi_slice_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwiSliceCons.Code.«hash_ewi_slice_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwiSliceCons.Code.«hash_ewi_slice_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < st.heap.length := hashGet_lt_length hh
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := heMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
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
        HashEwiWinAt s.heap v es (i * K) (min K (es.length - i * K)) st.heap.length
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_slice_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp))
      id id id hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    have hH2 : st.heap.length ≤ H2.length := by simp [H2, H1]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun v s e h => h)
      (fun v s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6,
        a7.stab (fun x hx => by subst hx; omega) hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, -, -, hpg, hjt, hpg1⟩ := heldEwi_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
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
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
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
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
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
            · obtain ⟨q1, ps1, p, qq, he1, -, hg1, hidx1, hpl, hqql, hpgj, hjtj, hqqg⟩ := heldEwi_at hR (t := j) hj
              cases he1
              obtain rfl := Option.some.inj (hqg.symm.trans hg1)
              exact ⟨p, qq, hidx1, by omega, by omega, hpgj, hjtj, hqqg⟩
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not id (hashGet_append_left (hashGet_append_left hh))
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
  exact ⟨r, _, table_call (m := HashEwiSliceCons.«hash_ewi_slice_find») rfl rfl hb, ho, hg, hspec⟩

/-!
### Hash の `each_with_index` の Enumerator に重ねた `each_cons(k)` の `count` で、窓の2番目の組を読む

`hash_ewi_cons_count_up(h, k)` は
`h.each_with_index.each_cons(k).count { |s| break -1 if s[1][0][1] < 0; s[0][0][1] < s[1][0][1] }`。窓の値は `[組の配列, 番号]` で、
`j` 番目の窓の `t` 番目は `h` の `j + t` 番目の組と番号 `j + t`（`heldEwiC_at`）。ブロックは何も書き換えないので、
`hash_ewi_cons_chunkStopsETX` の書き換えてよい番地 `W` は空にする。
-/

/-- **`hash_ewi_cons_count_up` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewi_cons_count_up(h, k)`（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、2番目の値が負の窓がなければ、2番目の値が最初の
値より大きい窓の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの
上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem hash_ewi_cons_count_up_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table heMs (kk + 8) "hash_ewi_cons_count_up" [.ref "Hash" pa, .int n] c st =
      (.ok (breakCntVal ((es.length + 1 - n.toNat)) (fun j => decide (vf (j + 1) < 0))
        (fun j => decide (vf j < vf (j + 1))) (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK2 : 1 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwiSliceCons.«hash_ewi_cons_count_up».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int K] } =
        (.ok (breakCntVal S (fun j => decide (vf (j + 1) < 0)) (fun j => decide (vf j < vf (j + 1)))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwiSliceCons.Code.«hash_ewi_cons_count_up_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K)]
    simp -implicitDefEqProofs only [HashEwiSliceCons.Code.«hash_ewi_cons_count_up», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := heMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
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
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_cons_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun _ hj => hj.elim)
      id id id hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TX (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun _ _ _ _ h _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hJ, hm⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwiC_at hR (t := 0) (by omega)
        obtain ⟨q0', ps', r0, r1, hq0e, -, hqg', hidx1, -, -, hrg, hjt1, hrg1⟩ := heldEwiC_at hR (t := 1) hK2
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hidx1' : arrIndex ps 1 = .ref "Array" r0 := hidx1
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hval1 : es[i + 1].2 = .int (vf (i + 1)) := hv _ hjt1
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
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one, hval1]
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
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1', dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one, hval1]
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
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not id (hashGet_append_left (hashGet_append_left hh))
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
  exact ⟨_, table_call (m := HashEwiSliceCons.«hash_ewi_cons_count_up») rfl rfl hb, ho, hg⟩

/-!
### 同じ形の `find_index` で、窓の2番目の番号と値を読む

`hash_ewi_cons_index(h, k, u, t)` は
`h.each_with_index.each_cons(k).find_index { |s| break nil if s[1][1] > t; s[1][0][1] == u }`。`j` 番目の窓の `s[1][1]` は番号 `j + 1`。
-/

/-- **`hash_ewi_cons_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewi_cons_index(h, k, u, t)`（`2 ≤ k < 2^62`）は、長さ `k` の窓を先頭から見て、2番目の組の番号が `t` より大きい窓に先に
出会えば nil を（`break nil`）、2番目の値が `u` の窓に先に出会えばその位置を、どちらにも出会わなければ nil を返す（`breakIdxVal`）。
出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem hash_ewi_cons_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n u t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 2 ≤ n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table heMs (kk + 8) "hash_ewi_cons_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
      (.ok (breakIdxVal ((es.length + 1 - n.toNat)) (fun j => decide (t < ((j + 1 : Nat) : Int)))
        (fun j => decide (vf (j + 1) = u))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK2 : 1 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashEwiSliceCons.«hash_ewi_cons_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (t < ((j + 1 : Nat) : Int))) (fun j => decide (vf (j + 1) = u))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwiSliceCons.Code.«hash_ewi_cons_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwiSliceCons.Code.«hash_ewi_cons_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := heMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) heMs_free (heMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := heMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (t < ((j + 1 : Nat) : Int))
    let hit : Nat → Bool := fun j => decide (vf (j + 1) = u)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_cons_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp)) (fun _ hj => hj.elim)
      id id id hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := kk + 2) (a := n1) (h := H2)
      (heMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, r0, r1, rfl, -, hqg, hidx1, -, -, hrg, hjt1, hrg1⟩ := heldEwiC_at hR (t := 1) hK2
        have hidx1' : arrIndex ps 1 = .ref "Array" r0 := hidx1
        have hval1 : es[i + 1].2 = .int (vf (i + 1)) := hv _ hjt1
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
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp -implicitDefEqProofs only [brk, decide_eq_true_eq]; exact hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx1', dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hrg1, arrIndex_pair_one, hval1]
          simp -implicitDefEqProofs only [bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil, hJ, by simp [brk]; omega, ?_⟩
            by_cases hk : vf (i + 1) = u
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : vf (j + 1) = u
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun _ => False) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not id (hashGet_append_left (hashGet_append_left hh))
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwiSliceCons.«hash_ewi_cons_index») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwiSliceCons
