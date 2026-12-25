import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoConsMutate
import SpinelSem.EnumrChainLemmas
import SpinelSem.EnumrConsMutateLemmas
import SpinelSem.Specs.HashSliceConsEwoMemo

/-!
# tests/programs/hash_ewo_cons_mutate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoConsMutate.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoConsMutate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoConsMutate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoConsMutate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_cons_mutate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoConsMutate.program =
      { stdout := "true\nfalse\nnil\n2\n1\n1\nnil\n[[[3, 4], []], [[4, 1], []], [[3, 4], []]]\nnil\n{1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.HashSliceConsEwoMemo (hashGet_append3)

/-- hash_ewo_cons_mutate.rb のメソッド表。 -/
def hcMs : Methods := [HashEwoConsMutate.«hash_ewo_cons_last_any», HashEwoConsMutate.«hash_ewo_cons_dup_count»,
  HashEwoConsMutate.«hash_ewo_cons_second_index», HashEwoConsMutate.«hash_ewo_cons_dup_find»]

theorem hcMs_free : EnumrFree hcMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hcMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#each_cons", "Enumerator#each_cons&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#last", "Array#[]", "Array#[]="]) :
    NoDef hcMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 窓の中の値はどれも番地 `L` 以上の `[組の配列, memo]` の配列を指すので、窓の配列の中身が、2つ目が `L` 以上の配列でない
`[a, b]` になることはない（`HashEwoSliceMutate.heldEwo_not_pair` の `each_cons` 版。窓の長さは 2 以上）。窓の配列と、その中の組の配列や
`[組の配列, memo]` の配列が同じ番地でないことを言うのに使う。 -/
theorem heldEwoC_not_pair {es : List (Value × Value)} {g : Value} {n L j : Nat} {H : Heap} {q : Nat} {a b : Value}
    (hr : heldConsR (fun i M H v => hashEwoR es g M i H v ∧ L ≤ M) n L j H (.ref "Array" q))
    (hg : arrGet H q = some [a, b]) (hb : ∀ p, b = .ref "Array" p → p < L) : False := by
  obtain ⟨q', ps, hv, -, hg', -, hp⟩ := hr
  cases hv
  rw [hg] at hg'
  cases hg'
  obtain ⟨M, -, ⟨p, qq, kv, -, hv1, hpM, -⟩, hLM⟩ := hp 1 (by simp)
  have := hb p (by simpa using hv1)
  omega

/-!
### 窓の配列の先頭を書き換える `any?`

`hash_ewo_cons_last_any(h, k, t)` は
`h.each_with_object([]).each_cons(k).any? { |s| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }`。窓の配列は
回すたびに作る写しで、その回のヒープの最後の番地にあるので、ブロックがその先頭を書き換えても、次の窓にも Hash にも届かない
（`hash_ewo_cons_chunkStopsETXSG` の `consSR`）。
-/

/-- **`hash_ewo_cons_last_any` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_last_any(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの窓を先頭から見て、最初の組の値が負の窓に先に出会えば
nil を（`break nil`）、最後の組の値が `t` より大きい窓に先に出会えば true を、どちらにも出会わなければ false を返す
（`breakPredVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_cons_last_any_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_last_any" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (breakPredVal (es.length + 1 - n.toNat) (fun j => decide (vf j < 0))
        (fun j => decide (vf (j + (n.toNat - 1)) > t)) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsMutate.«hash_ewo_cons_last_any».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf j < 0)) (fun j => decide (vf (j + (K - 1)) > t))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMutate.Code.«hash_ewo_cons_last_any_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMutate.Code.«hash_ewo_cons_last_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf (j + (K - 1)) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_cons_chunkStopsETXSG (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hcMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun s e h => h)
      (fun _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        let len := K
        have hlen : 0 < len := by omega
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, -, -, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pl, ql, hq0e, -, hqg', hidxl, -, -, hplg, hjtl, hqlg⟩ := heldEwoC_at hR (t := len - 1) (by omega)
        cases hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = len := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; exact hlen
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        have hvall : es[i + (K - 1)].2 = .int (vf (i + (K - 1))) := hv _ hjtl
        rw [hvall] at hqlg
        have hq0pl : q0 ≠ pl := fun he => heldEwoC_not_pair hR (he ▸ hplg) (fun p hp => by cases hp; exact hqL)
        have hq0ql : q0 ≠ ql := fun he => heldEwoC_not_pair hR (he ▸ hqlg) (fun p hp => by cases hp)
        have hlastv : ps.getLast?.getD .nil = .ref "Array" pl := by
          rw [List.getLast?_eq_getElem?, hpsl, List.getElem?_eq_getElem (by omega), Option.getD_some,
            ← arrIndex_of_lt ps (by omega)]
          exact hidxl
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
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
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨HeapUpd.refl _ _, consSR_refl _ _⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_last_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hlastv]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .ref "Array" pl) rfl hqg (zs := ps.set 0 (.ref "Array" pl)) (by simp [arrSet, normIndex, hpos])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set q0 (.arr (ps.set 0 (.ref "Array" pl)))
          have hq0l' : q0 < s.heap.length := arrGet_lt hqg
          have hqg2 : arrGet Hs q0 = some (ps.set 0 (.ref "Array" pl)) := arrGet_set_self hq0l' _
          have hix : arrIndex (ps.set 0 (.ref "Array" pl)) 0 = .ref "Array" pl := by
            have := arrIndex_of_lt (ps.set 0 (.ref "Array" pl)) (i := 0) (by simp [hpos])
            simpa using this
          have hplg' : arrGet Hs pl = some [.ref "Array" ql, .ref "Array" q] := by rw [arrGet_set_ne hq0pl]; exact hplg
          have hqlg' : arrGet Hs ql = some [es[i + (K - 1)].1, .int (vf (i + (K - 1)))] := by
            rw [arrGet_set_ne hq0ql]; exact hqlg
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hix, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hplg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqlg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _,
            consSR_set hq0last _, ?_, ?_⟩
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
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsMutate.«hash_ewo_cons_last_any») rfl rfl hb, ho, hg⟩

/-!
### 窓の配列の最後に先頭を足す `count`

`hash_ewo_cons_dup_count(h, k, t)` は
`h.each_with_object([]).each_cons(k).count { |s| s << s[0]; s.last[0][1] > t }`。窓の配列は回すたびに作る写しなので、ブロックが
その最後に値を足しても次の窓は長さ `k` のまま。
-/

/-- **`hash_ewo_cons_dup_count` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_dup_count(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの窓のうち、最初の組の値が `t` より大きい窓の数を返す。
出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、窓の数までの整数がモードに収まること。 -/
theorem hash_ewo_cons_dup_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length + 1 - n.toNat → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_dup_count" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (.int (cntPos (es.length + 1 - n.toNat) (fun j => decide (vf j > t)))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsMutate.«hash_ewo_cons_dup_count».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (vf j > t)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMutate.Code.«hash_ewo_cons_dup_count_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMutate.Code.«hash_ewo_cons_dup_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (vf j > t)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_cons_chunkStopsETXSG (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ _ => trivial)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; omega
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        rw [hval] at hpg1
        have hq0p0 : q0 ≠ p0 := fun he => heldEwoC_not_pair hR (he ▸ hpg) (fun p hp => by cases hp; exact hqL)
        have hq0p1 : q0 ≠ p1 := fun he => heldEwoC_not_pair hR (he ▸ hpg1) (fun p hp => by cases hp)
        have hql0 : q0 < s.heap.length := arrGet_lt hqg
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0]
        have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg (.ref "Array" p0)
        simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
        let Hs := s.heap.set q0 (.arr (ps ++ [.ref "Array" p0]))
        have hqg' : arrGet Hs q0 = some (ps ++ [.ref "Array" p0]) := arrGet_set_self hql0 _
        have hlastv : (ps ++ [Value.ref "Array" p0]).getLast?.getD .nil = .ref "Array" p0 := by simp
        have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hq0p0]; exact hpg
        have hpg1' : arrGet Hs p1 = some [es[i].1, .int (vf i)] := by rw [arrGet_set_ne hq0p1]; exact hpg1
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_last_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
        simp -implicitDefEqProofs only [bindO_ok, hlastv, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array,
          lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _, consSR_set hq0last _, ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk : t < vf i <;> simp [hk, hit])
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, -, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsMutate.«hash_ewo_cons_dup_count») rfl rfl hb, ho, hg⟩

/-!
### 窓の配列の先頭を2番目で置き換える `find_index`

`hash_ewo_cons_second_index(h, k, u, t)` は
`h.each_with_object([]).each_cons(k).find_index { |s| break nil if s[0][0][1] > t; s[0] = s[1]; s[0][0][1] == u }`。
-/

/-- **`hash_ewo_cons_second_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_second_index(h, k, u, t)`（`2 ≤ k < 2^62`）は、`k` 組ずつの窓を先頭から見て、最初の組の値が `t` より大きい窓に
先に出会えば nil を（`break nil`）、2番目の組の値が `u` の窓に先に出会えばその位置を、どちらにも出会わなければ nil を返す
（`breakIdxVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、窓の数までの整数がモードに
収まること。 -/
theorem hash_ewo_cons_second_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int)
    (n u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) (hn2 : 2 ≤ n)
    (hfit : ∀ j : Nat, j ≤ (es.length + 1 - n.toNat) → Fits c.mode (j : Int)) :
    ∃ st', table hcMs (kk + 8) "hash_ewo_cons_second_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
      (.ok (breakIdxVal ((es.length + 1 - n.toNat)) (fun j => decide (vf j > t))
        (fun j => decide (vf (j + 1) = u))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := es.length + 1 - K
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashEwoConsMutate.«hash_ewo_cons_second_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (vf j > t)) (fun j => decide (vf (j + 1) = u))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoConsMutate.Code.«hash_ewo_cons_second_index_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMutate.Code.«hash_ewo_cons_second_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u),
      ("t", Value.int t)] : Env) = E1 from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j > t)
    let hit : Nat → Bool := fun j => decide (vf (j + 1) = u)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_cons_chunkStopsETXSG (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) (consSR_refl _ _) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        rw [hval] at hpg1
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        obtain ⟨q0', ps', pb, qb, hq0e, -, hqg', hidxb, -, -, hpbg, hjtb, hqbg⟩ := heldEwoC_at hR (t := 1) (by omega)
        cases hq0e
        rw [hqg] at hqg'
        cases hqg'
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; omega
        have hidxb : arrIndex ps 1 = .ref "Array" pb := hidxb
        have hvalb : es[i + 1].2 = .int (vf (i + 1)) := hv _ hjtb
        rw [hvalb] at hqbg
        have hq0pb : q0 ≠ pb := fun he => heldEwoC_not_pair hR (he ▸ hpbg) (fun p hp => by cases hp; exact hqL)
        have hq0qb : q0 ≠ qb := fun he => heldEwoC_not_pair hR (he ▸ hqbg) (fun p hp => by cases hp)
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < vf i
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨HeapUpd.refl _ _, consSR_refl _ _⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidxb]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .ref "Array" pb) rfl hqg (zs := ps.set 0 (.ref "Array" pb)) (by simp [arrSet, normIndex, hpos])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set q0 (.arr (ps.set 0 (.ref "Array" pb)))
          have hq0l' : q0 < s.heap.length := arrGet_lt hqg
          have hqg2 : arrGet Hs q0 = some (ps.set 0 (.ref "Array" pb)) := arrGet_set_self hq0l' _
          have hix : arrIndex (ps.set 0 (.ref "Array" pb)) 0 = .ref "Array" pb := by
            have := arrIndex_of_lt (ps.set 0 (.ref "Array" pb)) (i := 0) (by simp [hpos])
            simpa using this
          have hpbg' : arrGet Hs pb = some [.ref "Array" qb, .ref "Array" q] := by rw [arrGet_set_ne hq0pb]; exact hpbg
          have hqbg' : arrGet Hs qb = some [es[i + 1].1, .int (vf (i + 1))] := by
            rw [arrGet_set_ne hq0qb]; exact hqbg
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg2]
          simp -implicitDefEqProofs only [bindO_ok, hix, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpbg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqbg']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _,
            consSR_set hq0last _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil, hJ, by simp [brk, hneg], ?_⟩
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
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial).1⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoConsMutate.«hash_ewo_cons_second_index») rfl rfl hb, ho, hg⟩

/-!
### 窓の配列に要素を足して、見つけた窓を返す `find`

`hash_ewo_cons_dup_find(h, k, t)` は
`h.each_with_object([]).each_cons(k).find { |s| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }`。見つけたときに返す窓は
ブロックが先頭をもう1つ足したあとの配列（`HashConsDupAt`）。
-/

/-- `find` が返す窓（先頭を末尾にもう1つ足したあと）: 値 `r` は番地 `w` の配列で、中身は長さ `len` の `xs` のあとに `xs` の先頭を
足したもの。`xs` の `j` 番目は番地 `p` の配列 `[組の配列, memo]` で、組の配列 `qq` の中身は `es` の `b + j` 番目の組 `[k, v]`、memo は
番地 `q` の配列。窓・`[組の配列, memo]`・組の配列は memo より後に作ったもの。 -/
def HashConsDupAt (H : Heap) (r : Value) (es : List (Value × Value)) (b len q : Nat) : Prop :=
  ∃ w xs, r = .ref "Array" w ∧ q < w ∧ arrGet H w = some (xs ++ [arrIndex xs 0]) ∧ xs.length = len ∧
    ∀ j < len, ∃ p qq, arrIndex xs j = .ref "Array" p ∧ q < p ∧ q < qq ∧
      arrGet H p = some [.ref "Array" qq, .ref "Array" q] ∧
      ∃ hj : b + j < es.length, arrGet H qq = some [es[b + j].1, es[b + j].2]

/-- memo より前の番地だけを書き換えても `HashConsDupAt` は崩れない。 -/
theorem HashConsDupAt.stab {X : Nat → Prop} {H H' : Heap} {r : Value} {es : List (Value × Value)} {b len q : Nat}
    (h : HashConsDupAt H r es b len q) (hX : ∀ x, X x → x < q) (hu : HeapUpd X H H') :
    HashConsDupAt H' r es b len q := by
  have hn : ∀ y, q ≤ y → ¬ X y := fun y hy hx => by have := hX _ hx; omega
  obtain ⟨w, xs, hr, hqw, hw, hl, hall⟩ := h
  refine ⟨w, xs, hr, hqw, hu.arrGet (hn _ (by omega)) hw, hl, fun j hj => ?_⟩
  obtain ⟨p, qq, hi, hqp, hqq, hp, hjt, hg⟩ := hall j hj
  exact ⟨p, qq, hi, hqp, hqq, hu.arrGet (hn _ (by omega)) hp, hjt, hu.arrGet (hn _ (by omega)) hg⟩

/-- **`hash_ewo_cons_dup_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_cons_dup_find(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの窓を先頭から見て、最初の組の値が負の窓にも `t` より
大きい窓にも出会わないか、先に負の窓に出会えば（`break nil`）nil を返す。先に最初の組の値が `t` より大きい `i` 番目の窓に
出会えば、その窓の末尾に先頭をもう1つ足した配列を返す。窓の `j` 番目は `[h の i + j 番目の組, memo]`（`HashConsDupAt`）。
出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_cons_dup_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table hcMs (kk + 8) "hash_ewo_cons_dup_find" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < (es.length + 1 - n.toNat),
            (decide (vf j < 0) || decide (vf j > t)) = false) ∨
          ∃ i < (es.length + 1 - n.toNat),
            (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < (es.length + 1 - n.toNat),
          (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧
          ¬ vf i < 0 ∧ vf i > t ∧
          HashConsDupAt st'.heap r es i n.toNat st.heap.length) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := es.length + 1 - K
  let g : Nat → Int := fun j => vf j
  let stop : Nat → Bool := fun j => decide (g j < 0) || decide (g j > t)
  let Spec : Value → Heap → Prop := fun r H => hashGet H pa = some (es, d, 0) ∧
    ((r = .nil ∧ ((∀ j < S, stop j = false) ∨ ∃ i < S, (∀ j < i, stop j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, stop j = false) ∧ ¬ g i < 0 ∧ g i > t ∧
        HashConsDupAt H r es i K st.heap.length)
  have hSiff : ∀ j, j < S ↔ j + K ≤ es.length := fun j => by show j < es.length + 1 - K ↔ _; omega
  have hb : ∃ r S2, denote (table hcMs (kk + 7)) HashEwoConsMutate.«hash_ewo_cons_dup_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwoConsMutate.Code.«hash_ewo_cons_dup_find_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoConsMutate.Code.«hash_ewo_cons_dup_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hcMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hcMs_free (hcMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := hcMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (g j < 0)
    let hit : Nat → Bool := fun j => decide (g j > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧
        HashConsDupAt s.heap v es i K q
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_cons_chunkStopsETXSG (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBSG (k := kk + 2) (a := n1) (h := H2)
      (hcMs_nodef _ (by simp)) (fun _ _ => trivial) (consSR_refl _ _) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ _ => h) (fun v s e h => h)
      (fun v s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ _ => ⟨a1, a2, i, a3, a4, a5, a6, a7.stab (fun x hx => by omega) hu⟩)
      (fun _ _ _ h _ _ _ => h) (fun _ _ _ => trivial)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, hRl⟩
        have hiL : i + K ≤ es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwoC_at hR (t := 0) (by omega)
        have hq0last : q0 + 1 = s.heap.length := hRl q0 rfl
        have hpsl : ps.length = K := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; omega
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        rw [hval] at hpg1
        have hq0p0 : q0 ≠ p0 := fun he => heldEwoC_not_pair hR (he ▸ hpg) (fun p hp => by cases hp; exact hqL)
        have hq0p1 : q0 ≠ p1 := fun he => heldEwoC_not_pair hR (he ▸ hpg1) (fun p hp => by cases hp)
        have hql0 : q0 < s.heap.length := arrGet_lt hqg
        let Ex : Env := E1.set "s" (.ref "Array" q0)
        have hbind : bindParams E1 ["s"] (yieldArgs ["s"] [Value.ref "Array" q0] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E1 ["s"] Ex = E1 := by
          simp [restoreVars, Ex, E1, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E1 ["s"] Ex :: st.frames = E1 :: st.frames := by rw [hres]
        have hls : Ex.lookup "s" = .ref "Array" q0 := by simp [Ex, E1, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E1, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨HeapUpd.refl _ _, consSR_refl _ _⟩, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
            by simp [brk, g, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0]
          have hsh := arr_shovel_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg (.ref "Array" p0)
          simp -implicitDefEqProofs only [hsh, bindO_ok, St.setHeap]
          let Hs := s.heap.set q0 (.arr (ps ++ [.ref "Array" p0]))
          have hqg' : arrGet Hs q0 = some (ps ++ [.ref "Array" p0]) := arrGet_set_self hql0 _
          have hix : arrIndex (ps ++ [.ref "Array" p0]) 0 = .ref "Array" p0 := by
            show arrIndex _ ((0 : Nat) : Int) = _
            rw [arrIndex_of_lt _ (by simp), List.getElem_append_left hpos, ← arrIndex_of_lt ps hpos]
            exact hidx0
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hq0p0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [es[i].1, .int (vf i)] := by rw [arrGet_set_ne hq0p1]; exact hpg1
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hix, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _,
            consSR_set hq0last _, ?_, ?_⟩
          · intro ht
            have hk : t < vf i := by
              by_cases hk : t < vf i
              · exact hk
              · simp [hk] at ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, g, hneg], by simp [hit, g, hk], q0, ps, rfl, by omega,
              by rw [hidx0]; exact hqg', hpsl, fun j hj => ?_⟩
            obtain ⟨q1, ps1, p, qq, he1, -, hg1, hidx1, hpl, hqql, hpgj, hjtj, hqqg⟩ := heldEwoC_at hR (t := j) hj
            cases he1
            obtain rfl := Option.some.inj (hqg.symm.trans hg1)
            have hvj : es[i + j].2 = .int (vf (i + j)) := hv _ hjtj
            have hq0p : q0 ≠ p := fun he => heldEwoC_not_pair hR (he ▸ hpgj) (fun p hp => by cases hp; exact hqL)
            have hq0qq : q0 ≠ qq := fun he => heldEwoC_not_pair hR (he ▸ (hvj ▸ hqqg)) (fun p hp => by cases hp)
            exact ⟨p, qq, hidx1, by omega, by omega, by rw [arrGet_set_ne hq0p]; exact hpgj, hjtj,
              by rw [arrGet_set_ne hq0qq]; exact hqqg⟩
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf j
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hsm⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hit, decide_eq_true_eq] at hh'
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial).1, .inr ⟨i, hi, hpre, hb, hh', hsm⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial).1, .inl ⟨rfl, .inr ⟨i, hi, hpre, hb⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoConsMutate.«hash_ewo_cons_dup_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoConsMutate
