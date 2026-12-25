import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwiConsHeadMutate
import SpinelSem.HashEwiConsMutateLemmas
import SpinelSem.HashEwiSliceConsLemmas
import SpinelSem.Specs.ArrRangeEwiMutate

/-!
# tests/programs/ewi_cons_head_mutate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwiConsHeadMutate.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwiConsHeadMutate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwiConsHeadMutate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwiConsHeadMutate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewi_cons_head_mutate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwiConsHeadMutate.program =
      { stdout := "true\nfalse\nnil\n3\n3\n2\nnil\n2\n1\n[3, 1, 4, 1, 5]\n{1 => 5, 2 => 8, 3 => 2, 4 => 9}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.ArrRangeEwiMutate (heldArrEwiC_not_pair)

/-- ewi_cons_head_mutate.rb のメソッド表。 -/
def ecMs : Methods := [EwiConsHeadMutate.«arr_ewi_cons_head_any», EwiConsHeadMutate.«range_ewi_cons_head_count»,
  EwiConsHeadMutate.«hash_ewi_cons_head_index», EwiConsHeadMutate.«hash_ewi_cons_head_count»]

theorem ecMs_free : EnumrFree ecMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ecMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_index", "Range#each_with_index", "Hash#each_with_index", "Hash#each_with_index&",
      "Enumerator#each_cons", "Enumerator#each_cons&", "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&",
      "Enumerator#%each_pack&", "Array#last", "Array#[]", "Array#[]="]) :
    NoDef ecMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 長さ `n` の配列の先頭は `arrIndex ps 0`。 -/
theorem head?_of_arrIndex {ps : List Value} {v : Value} (hpos : 0 < ps.length) (h : arrIndex ps 0 = v) :
    ps.head? = some v := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, ← arrIndex_of_lt ps hpos]; exact congrArg some h

/-!
### 窓の先頭の値の配列を書き換える `any?`

`arr_ewi_cons_head_any(xs, k, t)` は
`xs.each_with_index.each_cons(k).any? { |s| break nil if s[0][0] < 0; s[0][0] = s.last[0]; s[0][0] > t }`。窓の先頭の
`[値, 番号]` の配列は次の窓に入らないので、ブロックがその値を書き換えても、次の窓にも元の配列にも届かない
（`arr_ewi_cons_chunkStopsETXSG` の `consSR` は窓の先頭の値の配列の書き換えを許す）。
-/

/-- **`arr_ewi_cons_head_any` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_ewi_cons_head_any(xs, k, t)`
（`0 < k < 2^62`）は、長さ `k` の窓を先頭から見て、最初の値が負の窓に先に出会えば nil を（`break nil`）、最後の値が `t` より
大きい窓に先に出会えば true を、どちらにも出会わなければ false を返す（`breakPredVal`）。出力は変えず、配列は元のまま。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_ewi_cons_head_any_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hya : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ st', table ecMs (kk + 8) "arr_ewi_cons_head_any" [.ref "Array" pa, .int n, .int t] c st =
      (.ok (breakPredVal (ys.length + 1 - n.toNat) (fun j => decide (vf j < 0))
        (fun j => decide (vf (j + (n.toNat - 1)) > t)) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap pa = some ys := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by show j < ys.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecMs (kk + 7)) EwiConsHeadMutate.«arr_ewi_cons_head_any».body c
        { st with env := ["xs", "k", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf j < 0)) (fun j => decide (vf (j + (K - 1)) > t))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ arrGet S2.heap pa = some ys := by
    rw [EwiConsHeadMutate.Code.«arr_ewi_cons_head_any_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsHeadMutate.Code.«arr_ewi_cons_head_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := arr_each_with_index_enumr (ms := ecMs) (k := kk + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) ecMs_free (ecMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecMs_free (ecMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf (j + (K - 1)) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Array" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hya2 : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list hya _) _
    have hpal : pa < st.heap.length := arrGet_lt hya
    have hpack := arr_ewi_cons_chunkStopsETXSG (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk + 2)
      (a := n1) (b := n0) (ba := pa) (c := c) (h := H2)
      ecMs_free (ecMs_nodef _ (by simp)) (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) (by simp [H2, H1]; omega)
      hO hya2 hf2 hr2 hm2 ha2 hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (ecMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun s e h => h)
      (fun _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ ys.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := heldArrEwiC_at hR (t := 0) (by omega)
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pl, hq0e, -, hqg', hidxl, -, hjtl, hplg⟩ := heldArrEwiC_at hR (t := K - 1) (by omega)
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; exact hK
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : ys[i] = .int (vf i) := hv _ hjt
        have hvall : ys[i + (K - 1)] = .int (vf (i + (K - 1))) := hv _ hjtl
        rw [hvall] at hplg
        rw [hval] at hpg
        have hq0p0 : q0 ≠ p0 := fun he => heldArrEwiC_not_pair hR (he ▸ hpg)
        have hlastv : ps.getLast?.getD .nil = .ref "Array" pl := by
          rw [List.getLast?_eq_getElem?, hpsl, List.getElem?_eq_getElem (by omega), Option.getD_some,
            ← arrIndex_of_lt ps (by omega)]
          exact hidxl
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
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨HeapUpd.refl _ _, consSR_refl _ _⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, hls]
          rw [arr_last_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hlastv, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hplg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .int (vf (i + (K - 1)))) rfl hpg (zs := [.int (vf (i + (K - 1))), .int (i : Int)]) (by simp [arrSet, normIndex])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set p0 (.arr [.int (vf (i + (K - 1))), .int (i : Int)])
          have hp0l' : p0 < s.heap.length := arrGet_lt hpg
          have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p0)]; exact hqg
          have hpg2 : arrGet Hs p0 = some [.int (vf (i + (K - 1))), .int (i : Int)] := arrGet_set_self hp0l' _
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hp0l _,
            consSR_set_head hq0last hqg (head?_of_arrIndex hpos hidx0) _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, hneg], ?_⟩
            by_cases hk : t < vf (i + (K - 1))
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (j + (K - 1))
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → arrGet H pa = some ys :=
      fun H hu => hu.arrGet (fun hx => by simp [H2, H1] at hx; omega) hya2
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsHeadMutate.«arr_ewi_cons_head_any») rfl rfl hb, ho, hg⟩

/-!
### Range の窓の先頭の値を書き換える `count`

`range_ewi_cons_head_count(lo, up, k, t)` は
`(lo..up).each_with_index.each_cons(k).count { |s| s[0][0] = s.last[0]; s[0][0] > t }`。
-/

/-- **`range_ewi_cons_head_count` の仕様**: `range_ewi_cons_head_count(lo, up, k, t)`（`0 < k < 2^62`）は、Range `lo..up` の値と番号の
組の長さ `k` の窓のうち、最後の値が `t` より大きい窓の数を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、
要素の数までの整数がモードに収まること。 -/
theorem range_ewi_cons_head_count_call (kk : Nat) (lo up n t : Int) (c : Ctx) (st : St)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : rangeLen lo up false < c.fuel)
    (hfit : ∀ j : Nat, j ≤ rangeLen lo up false → Fits c.mode (j : Int)) :
    ∃ st', table ecMs (kk + 8) "range_ewi_cons_head_count" [.int lo, .int up, .int n, .int t] c st =
      (.ok (.int (cntPos (rangeLen lo up false + 1 - n.toNat)
        (fun j => decide (lo + ((j + (n.toNat - 1) : Nat) : Int) > t)))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let ys := rangeVals lo up false
  have hyl : ys.length = rangeLen lo up false := rangeVals_length _ _ _
  let S := (rangeLen lo up false + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ ys.length := fun j => by rw [hyl]; show j < rangeLen lo up false + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecMs (kk + 7)) EwiConsHeadMutate.«range_ewi_cons_head_count».body c
        { st with env := ["lo", "up", "k", "t"].zip [Value.int lo, .int up, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (lo + ((j + (K - 1) : Nat) : Int) > t)))), S2) ∧ S2.out = st.out := by
    rw [EwiConsHeadMutate.Code.«range_ewi_cons_head_count_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsHeadMutate.Code.«range_ewi_cons_head_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewi, hA⟩ := range_each_with_index_enumr (ms := ecMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) ecMs_free (ecMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecMs_free (ecMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (lo + ((j + (K - 1) : Nat) : Int) > t)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.range lo up false) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := range_ewi_cons_chunkStopsETXSG (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk + 2)
      (a := n1) (b := n0) (c := c) (h := H2)
      ecMs_free (ecMs_nodef _ (by simp)) (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) hO hf2 hr2 hm2 ha2 hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n1) (h := H2)
      (ecMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack
      (fun j hj => hfit j (by simp at hj; omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ ys.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, rfl, hq0l, hqg, hidx, hp0l, hjt, hpg⟩ := heldArrEwiC_at hR (t := 0) (by omega)
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pl, hq0e, -, hqg', hidxl, -, hjtl, hplg⟩ := heldArrEwiC_at hR (t := K - 1) (by omega)
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; exact hK
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        rw [rangeVals_getElem] at hpg hplg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hq0p0 : q0 ≠ p0 := fun he => heldArrEwiC_not_pair hR (he ▸ hpg)
        have hlastv : ps.getLast?.getD .nil = .ref "Array" pl := by
          rw [List.getLast?_eq_getElem?, hpsl, List.getElem?_eq_getElem (by omega), Option.getD_some,
            ← arrIndex_of_lt ps (by omega)]
          exact hidxl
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
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, hls]
        rw [arr_last_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hlastv, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hplg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .int (lo + ((i + (K - 1) : Nat) : Int))) rfl hpg
          (zs := [.int (lo + ((i + (K - 1) : Nat) : Int)), .int (i : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set p0 (.arr [.int (lo + ((i + (K - 1) : Nat) : Int)), .int (i : Int)])
        have hp0l' : p0 < s.heap.length := arrGet_lt hpg
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p0)]; exact hqg
        have hpg2 : arrGet Hs p0 = some [.int (lo + ((i + (K - 1) : Nat) : Int)), .int (i : Int)] := arrGet_set_self hp0l' _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hp0l _,
          consSR_set_head hq0last hqg (head?_of_arrIndex hpos hidx0) _, ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk : t < lo + ((i : Int) + ((K - 1 : Nat) : Int)) <;> simp [hk, hit])
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm, rangeVals_length]
      exact ⟨_, rfl, ho⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwiConsHeadMutate.«range_ewi_cons_head_count») rfl rfl hb, ho⟩

/-- 窓の中の値はどれも番地を指す配列なので、窓の配列の中身が、2つ目が整数の `[a, b]` になることはない（Hash の `each_with_index` 版）。 -/
theorem heldEwiC_not_pairI {es : List (Value × Value)} {n L j : Nat} {H : Heap} {q : Nat} {a : Value} {z : Int}
    (hr : heldConsR (fun i M H v => hashEwiR es M i H v ∧ L ≤ M) n L j H (.ref "Array" q))
    (hg : arrGet H q = some [a, .int z]) : False := by
  obtain ⟨q', ps, hv, -, hg', -, hp⟩ := hr
  cases hv
  rw [hg] at hg'
  cases hg'
  obtain ⟨M, -, ⟨p, qq, kv, -, hv1, -⟩, -⟩ := hp 1 (by simp)
  cases hv1

/-!
### Hash の窓の先頭の組を書き換える `find_index`

`hash_ewi_cons_head_index(h, k, u, t)` は
`h.each_with_index.each_cons(k).find_index { |s| break nil if s[0][1] > t; s[0][0] = s.last[0]; s[0][0][1] == u }`。
`j` 番目の窓の `s[0][1]` は番号 `j`、書き換えたあとの `s[0][0]` は窓の最後の組の配列。
-/

/-- **`hash_ewi_cons_head_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目のキーは整数 `kf j`、値は整数 `vf j`、回している
`each` はない）について、`hash_ewi_cons_head_index(h, k, u, t)`（`0 < k < 2^62`）は、長さ `k` の窓を先頭から見て、先頭の番号が `t`
より大きい窓に先に出会えば nil を（`break nil`）、最後の組の値が `u` の窓に先に出会えばその位置を、どちらにも出会わなければ nil を
返す（`breakIdxVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに
収まること。 -/
theorem hash_ewi_cons_head_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int)
    (n u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table ecMs (kk + 8) "hash_ewi_cons_head_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
      (.ok (breakIdxVal ((es.length + 1 - n.toNat)) (fun j => decide (t < (j : Int)))
        (fun j => decide (vf (j + (n.toNat - 1)) = u))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecMs (kk + 7)) EwiConsHeadMutate.«hash_ewi_cons_head_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (t < (j : Int))) (fun j => decide (vf (j + (K - 1)) = u))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [EwiConsHeadMutate.Code.«hash_ewi_cons_head_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsHeadMutate.Code.«hash_ewi_cons_head_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := ecMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) ecMs_free (ecMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecMs_free (ecMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (t < (j : Int))
    let hit : Nat → Bool := fun j => decide (vf (j + (K - 1)) = u)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_cons_chunkStopsETXSG (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (ecMs_nodef _ (by simp)) (ecMs_nodef _ (by simp)) (ecMs_nodef _ (by simp))
      (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) (by have := hashGet_lt_length hh; simp [H2, H1]; omega)
      hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n1) (h := H2)
      (ecMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack
      (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, qq0, rfl, -, hqg, hidx, hp0l, -, hpg, hjt, -⟩ := heldEwiC_at hR (t := 0) hK
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pl, qql, hq0e, -, hqg', hidxl, -, -, hplg, hjtl, hqlg⟩ := heldEwiC_at hR (t := K - 1) (by omega)
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; exact hK
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hvall : es[i + (K - 1)].2 = .int (vf (i + (K - 1))) := hv _ hjtl
        rw [hvall] at hqlg
        have hq0p0 : q0 ≠ p0 := fun he => heldEwiC_not_pairI hR (he ▸ hpg)
        have hp0ql : p0 ≠ qql := fun he => by
          rw [← he, hpg, hk _ hjtl] at hqlg
          simp at hqlg
        have hlastv : ps.getLast?.getD .nil = .ref "Array" pl := by
          rw [List.getLast?_eq_getElem?, hpsl, List.getElem?_eq_getElem (by omega), Option.getD_some,
            ← arrIndex_of_lt ps (by omega)]
          exact hidxl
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
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < (i : Int)
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨HeapUpd.refl _ _, consSR_refl _ _⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp -implicitDefEqProofs only [brk, decide_eq_true_eq]; exact hneg⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, hls]
          rw [arr_last_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hlastv, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hplg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .ref "Array" qql) rfl hpg (zs := [.ref "Array" qql, .int (i : Int)]) (by simp [arrSet, normIndex])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set p0 (.arr [.ref "Array" qql, .int (i : Int)])
          have hp0l' : p0 < s.heap.length := arrGet_lt hpg
          have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p0)]; exact hqg
          have hpg2 : arrGet Hs p0 = some [.ref "Array" qql, .int (i : Int)] := arrGet_set_self hp0l' _
          have hqlg2 : arrGet Hs qql = some [es[i + (K - 1)].1, .int (vf (i + (K - 1)))] := by
            rw [arrGet_set_ne hp0ql]; exact hqlg
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqlg2]
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hp0l _,
            consSR_set_head hq0last hqg (head?_of_arrIndex hpos hidx0) _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil, hJ, by simp [brk]; omega, ?_⟩
            by_cases hk' : vf (i + (K - 1)) = u
            · simp [hit, hk']
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : vf (j + (K - 1)) = u
              · simp [hk'] at ht
              · simp [brk, hit, hk']; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by have := hashGet_lt_length hh; simp [H2, H1]; omega)
        (hashGet_append_left (hashGet_append_left hh))
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsHeadMutate.«hash_ewi_cons_head_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の窓の先頭の組を書き換える `count`

`hash_ewi_cons_head_count(h, k, t)` は
`h.each_with_index.each_cons(k).count { |s| s[0][0] = s.last[0]; s[0][0][1] > t }`。
-/

/-- **`hash_ewi_cons_head_count` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目のキーは整数 `kf j`、値は整数 `vf j`、回している
`each` はない）について、`hash_ewi_cons_head_count(h, k, t)`（`0 < k < 2^62`）は、長さ `k` の窓のうち、最後の組の値が `t` より
大きい窓の数を返す。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに
収まること。 -/
theorem hash_ewi_cons_head_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int)
    (n t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table ecMs (kk + 8) "hash_ewi_cons_head_count" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (.int (cntPos (es.length + 1 - n.toNat) (fun j => decide (vf (j + (n.toNat - 1)) > t)))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := (es.length + 1 - K)
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table ecMs (kk + 7)) EwiConsHeadMutate.«hash_ewi_cons_head_count».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (vf (j + (K - 1)) > t)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [EwiConsHeadMutate.Code.«hash_ewi_cons_head_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [EwiConsHeadMutate.Code.«hash_ewi_cons_head_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E0
      from rfl, bindO_ok]
    have hlx : E0.lookup "h" = .ref "Hash" pa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    obtain ⟨fs1, hewi, hA⟩ := hash_each_with_index_enumr (ms := ecMs) (k := kk + 5) (a := pa)
      (c := c) (st := { st with env := E0 }) ecMs_free (ecMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewi]
    simp -implicitDefEqProofs only [bindO_ok, hlk]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ecMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) (n := K) ecMs_free (ecMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (vf (j + (K - 1)) > t)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_index") .nil := hA.obj.append _
    have hpack := hash_ewi_cons_chunkStopsETXSG (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (ecMs_nodef _ (by simp)) (ecMs_nodef _ (by simp)) (ecMs_nodef _ (by simp))
      (by simp [n1, H2, H1]) (by simp [n0, H2, H1]) (by have := hashGet_lt_length hh; simp [H2, H1]; omega)
      hO hf2 hr2 hm2 ha2 (hashGet_append_left (hashGet_append_left hh)) hfuel hfit hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n1) (h := H2)
      (ecMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack
      (fun j hj => hfit j (by omega))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 (by simpa using hil)
        obtain ⟨q0, ps, p0, qq0, rfl, -, hqg, hidx, hp0l, -, hpg, hjt, -⟩ := heldEwiC_at hR (t := 0) hK
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pl, qql, hq0e, -, hqg', hidxl, -, -, hplg, hjtl, hqlg⟩ := heldEwiC_at hR (t := K - 1) (by omega)
        simp -implicitDefEqProofs only [Value.ref.injEq, true_and] at hq0e
        subst hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; exact hK
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hvall : es[i + (K - 1)].2 = .int (vf (i + (K - 1))) := hv _ hjtl
        rw [hvall] at hqlg
        have hq0p0 : q0 ≠ p0 := fun he => heldEwiC_not_pairI hR (he ▸ hpg)
        have hp0ql : p0 ≠ qql := fun he => by
          rw [← he, hpg, hk _ hjtl] at hqlg
          simp at hqlg
        have hlastv : ps.getLast?.getD .nil = .ref "Array" pl := by
          rw [List.getLast?_eq_getElem?, hpsl, List.getElem?_eq_getElem (by omega), Option.getD_some,
            ← arrIndex_of_lt ps (by omega)]
          exact hidxl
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
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array,
          lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array, hls]
        rw [arr_last_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hlastv, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hplg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
          (v := .ref "Array" qql) rfl hpg (zs := [.ref "Array" qql, .int (i : Int)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set p0 (.arr [.ref "Array" qql, .int (i : Int)])
        have hp0l' : p0 < s.heap.length := arrGet_lt hpg
        have hqg2 : arrGet Hs q0 = some ps := by rw [arrGet_set_ne (Ne.symm hq0p0)]; exact hqg
        have hpg2 : arrGet Hs p0 = some [.ref "Array" qql, .int (i : Int)] := arrGet_set_self hp0l' _
        have hqlg2 : arrGet Hs qql = some [es[i + (K - 1)].1, .int (vf (i + (K - 1)))] := by
          rw [arrGet_set_ne hp0ql]; exact hqlg
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg2]
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqlg2]
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hp0l _,
          consSR_set_head hq0last hqg (head?_of_arrIndex hpos hidx0) _, ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk' : t < vf (i + (K - 1)) <;> simp [hk', hit])
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by have := hashGet_lt_length hh; simp [H2, H1]; omega)
        (hashGet_append_left (hashGet_append_left hh))
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EwiConsHeadMutate.«hash_ewi_cons_head_count») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.EwiConsHeadMutate
