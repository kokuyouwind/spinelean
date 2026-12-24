import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoSliceMutate
import SpinelSem.EnumrChainLemmas
import SpinelSem.EnumrSliceFreshLemmas
import SpinelSem.Specs.HashSliceConsEwoMemo

/-!
# tests/programs/hash_ewo_slice_mutate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoSliceMutate.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoSliceMutate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoSliceMutate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoSliceMutate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_slice_mutate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoSliceMutate.program =
      { stdout := "true\nfalse\nnil\n3\n2\n1\nnil\n[[[3, 4], []], [[4, 1], []], [[3, 4], []]]\nnil\n{1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk breakPredVal breakPredVal_none breakPredVal_hit breakPredVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.HashSliceConsEwoMemo (hashGet_append3)

/-- hash_ewo_slice_mutate.rb のメソッド表。 -/
def hmMs : Methods := [HashEwoSliceMutate.«hash_ewo_slice_last_any», HashEwoSliceMutate.«hash_ewo_slice_double_count»,
  HashEwoSliceMutate.«hash_ewo_slice_key_index», HashEwoSliceMutate.«hash_ewo_slice_dup_find»]

theorem hmMs_free : EnumrFree hmMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hmMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#each_slice", "Enumerator#each_slice&",
      "Enumerator#any?&", "Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&",
      "Array#<<", "Array#last", "Array#[]", "Array#[]="]) :
    NoDef hmMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 区切りの中の値はどれも番地 `L` 以上の `[組の配列, memo]` の配列を指すので、区切りの配列の中身が、2つ目が `L` 以上の配列でない
`[a, b]` になることはない。区切りの配列と、その中の組の配列や `[組の配列, memo]` の配列が同じ番地でないことを言うのに使う。 -/
theorem heldEwo_not_pair {es : List (Value × Value)} {g : Value} {N n L j : Nat} {H : Heap} {q : Nat} {a b : Value}
    (hr : heldSliceR (fun i M H v => hashEwoR es g M i H v ∧ L ≤ M) N n L j H (.ref "Array" q))
    (hg : arrGet H q = some [a, b]) (hb : ∀ p, b = .ref "Array" p → p < L) : False := by
  obtain ⟨q', ps, hv, -, hg', -, hp⟩ := hr
  cases hv
  rw [hg] at hg'
  cases hg'
  obtain ⟨M, -, ⟨p, qq, kv, -, hv1, hpM, -⟩, hLM⟩ := hp 1 (by simp)
  have := hb p (by simpa using hv1)
  omega

/-- 区切りの最後の組の位置: `j` 番目の区切り（`k` 組ずつ、組は全部で `L`）の最後の組は `j * k + (min k (L - j * k) - 1)` 番目。 -/
def lastIx (K L j : Nat) : Nat := j * K + (min K (L - j * K) - 1)

/-!
### 区切りの配列の先頭を書き換える `any?`

`hash_ewo_slice_last_any(h, k, t)` は
`h.each_with_object([]).each_slice(k).any? { |s| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }`。区切りの配列は
回すたびに作る新しい配列なので、ブロックがその先頭を書き換えても、次の区切りにも Hash にも届かない。`hash_ewo_slice_chunkStopsETX` の
書き換えてよい番地 `W` を「呼び出しより後ろの番地」にする。
-/

/-- **`hash_ewo_slice_last_any` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_slice_last_any(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りを先頭から見て、最初の組の値が負の区切りに先に出会えば
nil を（`break nil`）、最後の組の値が `t` より大きい区切りに先に出会えば true を、どちらにも出会わなければ false を返す
（`breakPredVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_slice_last_any_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table hmMs (kk + 8) "hash_ewo_slice_last_any" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (breakPredVal (sliceLen es.length n.toNat) (fun j => decide (vf (j * n.toNat) < 0))
        (fun j => decide (vf (lastIx n.toNat es.length j) > t)) false (fun _ => .nil)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let S := sliceLen es.length K
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hmMs (kk + 7)) HashEwoSliceMutate.«hash_ewo_slice_last_any».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (breakPredVal S (fun j => decide (vf (j * K) < 0)) (fun j => decide (vf (lastIx K es.length j) > t))
          false (fun _ => .nil)), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoSliceMutate.Code.«hash_ewo_slice_last_any_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSliceMutate.Code.«hash_ewo_slice_last_any», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := hmMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hmMs_free (hmMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf (j * K) < 0)
    let hit : Nat → Bool := fun j => decide (vf (lastIx K es.length j) > t)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_slice_chunkStopsETX (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXB (k := kk + 2) (a := n1) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hmMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun s e h => h)
      (fun _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        let len := min K (es.length - i * K)
        have hlen : 0 < len := by omega
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, -, -, hpg, hjt, hpg1⟩ := heldEwo_at hR (t := 0) (by omega)
        obtain ⟨q0', ps', pl, ql, hq0e, -, hqg', hidxl, -, -, hplg, hjtl, hqlg⟩ := heldEwo_at hR (t := len - 1) (by omega)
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
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        have hvall : es[i * K + (len - 1)].2 = .int (vf (lastIx K es.length i)) := hv _ hjtl
        rw [hvall] at hqlg
        have hq0pl : q0 ≠ pl := fun he => heldEwo_not_pair hR (he ▸ hplg) (fun p hp => by cases hp; exact hqL)
        have hq0ql : q0 ≠ ql := fun he => heldEwo_not_pair hR (he ▸ hqlg) (fun p hp => by cases hp)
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
        by_cases hneg : vf (i * K) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ,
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
          have hqlg' : arrGet Hs ql = some [es[i * K + (len - 1)].1, .int (vf (lastIx K es.length i))] := by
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, hneg], ?_⟩
            by_cases hk : t < vf (lastIx K es.length i)
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (lastIx K es.length j)
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakPredVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoSliceMutate.«hash_ewo_slice_last_any») rfl rfl hb, ho, hg⟩

/-!
### 区切りの中の組の配列を書き換える `count`

`hash_ewo_slice_double_count(h, k, t)` は
`h.each_with_object([]).each_slice(k).count { |s| s[0][0][1] = s[0][0][1] * 2; s[0][0][1] > t }`。区切りの値は `[組の配列, memo]` で、
組の配列は回すたびに作る写しなので、ブロックがその値を書き換えても Hash は変わらない。`hash_ewo_slice_chunkStopsETX` の書き換えてよい
番地 `W` を「呼び出しより後ろの番地」にする。
-/

/-- **`hash_ewo_slice_double_count` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_slice_double_count(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りのうち、最初の値の2倍が `t` より大きい区切りの数を返す。
出力は変えず、Hash は元のまま（ブロックが書き換えるのは組の写し）。前提は、組の数が繰り返しの上限より小さいこと、区切りの数までの
整数と値の2倍がモードに収まること。 -/
theorem hash_ewo_slice_double_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n.toNat → Fits c.mode (j : Int))
    (hfit2 : ∀ j, j < es.length → Fits c.mode (vf j * 2)) :
    ∃ st', table hmMs (kk + 8) "hash_ewo_slice_double_count" [.ref "Hash" pa, .int n, .int t] c st =
      (.ok (.int (cntPos (sliceLen es.length n.toNat) (fun j => decide (vf (j * n.toNat) * 2 > t)))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := sliceLen es.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hmMs (kk + 7)) HashEwoSliceMutate.«hash_ewo_slice_double_count».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok (.int (cntPos S (fun j => decide (g j * 2 > t)))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoSliceMutate.Code.«hash_ewo_slice_double_count_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSliceMutate.Code.«hash_ewo_slice_double_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := hmMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hmMs_free (hmMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let hit : Nat → Bool := fun j => decide (g j * 2 > t)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ m = cntPos i hit
    let Q : Error → St → Prop := fun _ _ => False
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hpack := hash_ewo_slice_chunkStopsETX (B := False) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TX (k := kk + 2) (a := n1) (h := H2)
      (hmMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H h hu => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, hm⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwo_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        rw [hval] at hpg1
        have hp1p0 : p1 ≠ p0 := fun he => by rw [he] at hpg1; rw [hpg1] at hpg; simp at hpg
        have hp1q0 : p1 ≠ q0 := fun he => heldEwo_not_pair hR (he ▸ hpg1) (fun p hp => by cases hp)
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
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), hls, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_array]
        rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_mul (hfit2 _ hjt), liftE, bindO_ok]
        have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 1)
          (v := .int (vf (i * K) * 2)) rfl hpg1 (zs := [es[i * K].1, .int (vf (i * K) * 2)]) (by simp [arrSet, normIndex])
        simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
        let Hs := s.heap.set p1 (.arr [es[i * K].1, .int (vf (i * K) * 2)])
        have hp1l' : p1 < s.heap.length := arrGet_lt hpg1
        have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hp1q0]; exact hqg
        have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hp1p0]; exact hpg
        have hpg1' : arrGet Hs p1 = some [es[i * K].1, .int (vf (i * K) * 2)] := arrGet_set_self hp1l' _
        simp -implicitDefEqProofs only [hls, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
        simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
        simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
        erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
        simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, by simp, HeapUpd.set (W := fun j => H2.length ≤ j) hp1l _, ho, hfr', ?_⟩
        rw [hm, cntPos_succ]
        by_cases hk : t < vf (i * K) * 2 <;> simp [hk, hit, g])
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hm⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · exact he.elim
    · exact he.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoSliceMutate.«hash_ewo_slice_double_count») rfl rfl hb, ho, hg⟩

/-!
### 区切りの中の組の配列のキーを書き換える `find_index`

`hash_ewo_slice_key_index(h, k, u, t)` は
`h.each_with_object([]).each_slice(k).find_index { |s| break nil if s[0][0][1] > t; s[0][0][0] = s[0][0][1]; s[0][0][0] == u }`。
組の配列は写しなので、キーを書き換えても Hash は変わらない。
-/

/-- **`hash_ewo_slice_key_index` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_slice_key_index(h, k, u, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りを先頭から見て、最初の組の値が `t` より大きい区切りに
先に出会えば nil を（`break nil`）、最初の組の値が `u` の区切りに先に出会えばその位置を、どちらにも出会わなければ nil を返す
（`breakIdxVal`）。出力は変えず、Hash は元のまま（ブロックが書き換えるのは組の写し）。前提は、組の数が繰り返しの上限より小さいこと、
区切りの数までの整数がモードに収まること。 -/
theorem hash_ewo_slice_key_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int)
    (n u t : Int) (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ sliceLen es.length n.toNat → Fits c.mode (j : Int)) :
    ∃ st', table hmMs (kk + 8) "hash_ewo_slice_key_index" [.ref "Hash" pa, .int n, .int u, .int t] c st =
      (.ok (breakIdxVal (sliceLen es.length n.toNat) (fun j => decide (vf (j * n.toNat) > t))
        (fun j => decide (vf (j * n.toNat) = u))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfit ⊢
  let S := sliceLen es.length K
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ S2, denote (table hmMs (kk + 7)) HashEwoSliceMutate.«hash_ewo_slice_key_index».body c
        { st with env := ["h", "k", "u", "t"].zip [Value.ref "Hash" pa, .int K, .int u, .int t] } =
        (.ok (breakIdxVal S (fun j => decide (vf (j * K) > t)) (fun j => decide (vf (j * K) = u))), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoSliceMutate.Code.«hash_ewo_slice_key_index_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSliceMutate.Code.«hash_ewo_slice_key_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("u", Value.int u),
      ("t", Value.int t)] : Env) = E1 from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := hmMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hmMs_free (hmMs_nodef _ (by simp)) (by omega) (by omega)
    let n1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf (j * K) > t)
    let hit : Nat → Bool := fun j => decide (vf (j * K) = u)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false)
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < S ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hpack := hash_ewo_slice_chunkStopsETX (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXB (k := kk + 2) (a := n1) (h := H2)
      (hmMs_nodef _ (by simp)) (ValsOther.of_meth hf2 hm2) (fun _ _ => trivial) hpack (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun i s e h => h)
      (fun _ _ _ h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwo_at hR (t := 0) (by omega)
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        rw [hval] at hpg1
        have hp1p0 : p1 ≠ p0 := fun he => by rw [he] at hpg1; rw [hpg1] at hpg; simp at hpg
        have hp1q0 : p1 ≠ q0 := fun he => heldEwo_not_pair hR (he ▸ hpg1) (fun p hp => by cases hp)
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
        by_cases hneg : t < vf (i * K)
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
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          rw [arr_index_lit_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg1, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          have hset := arr_set_run (mode := c.mode) (st := ⟨Ex, s.out, s.heap, st.frames⟩) (i := 0)
            (v := .int (vf (i * K))) rfl hpg1 (zs := [.int (vf (i * K)), .int (vf (i * K))]) (by simp [arrSet, normIndex])
          simp -implicitDefEqProofs only [hset, bindO_ok, St.setHeap]
          let Hs := s.heap.set p1 (.arr [.int (vf (i * K)), .int (vf (i * K))])
          have hp1l' : p1 < s.heap.length := arrGet_lt hpg1
          have hqg' : arrGet Hs q0 = some ps := by rw [arrGet_set_ne hp1q0]; exact hqg
          have hpg' : arrGet Hs p0 = some [.ref "Array" p1, .ref "Array" q] := by rw [arrGet_set_ne hp1p0]; exact hpg
          have hpg1' : arrGet Hs p1 = some [.int (vf (i * K)), .int (vf (i * K))] := arrGet_set_self hp1l' _
          simp -implicitDefEqProofs only [hls, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hqg']
          simp -implicitDefEqProofs only [bindO_ok, hidx0, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, dispatch_array]
          erw [arr_index_lit_run (st := ⟨Ex, s.out, Hs, st.frames⟩) rfl hpg1']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hp1l _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', hil, hJ, by simp [brk, hneg], ?_⟩
            by_cases hk : vf (i * K) = u
            · simp [hit, hk]
            · simp [hk] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : vf (j * K) = u
              · simp [hk] at ht
              · simp [brk, hit, hk]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hi hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hi hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoSliceMutate.«hash_ewo_slice_key_index») rfl rfl hb, ho, hg⟩

/-!
### 区切りの配列に要素を足して、見つけた区切りを返す `find`

`hash_ewo_slice_dup_find(h, k, t)` は
`h.each_with_object([]).each_slice(k).find { |s| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }`。見つけたときに返す区切りは
ブロックが先頭をもう1つ足したあとの配列（`HashSliceDupAt`）。
-/

/-- `find` が返す区切り（先頭を末尾にもう1つ足したあと）: 値 `r` は番地 `w` の配列で、中身は長さ `len` の `xs` のあとに `xs` の先頭を
足したもの。`xs` の `j` 番目は番地 `p` の配列 `[組の配列, memo]` で、組の配列 `qq` の中身は `es` の `b + j` 番目の組 `[k, v]`、memo は
番地 `q` の配列。区切り・`[組の配列, memo]`・組の配列は memo より後に作ったもの。 -/
def HashSliceDupAt (H : Heap) (r : Value) (es : List (Value × Value)) (b len q : Nat) : Prop :=
  ∃ w xs, r = .ref "Array" w ∧ q < w ∧ arrGet H w = some (xs ++ [arrIndex xs 0]) ∧ xs.length = len ∧
    ∀ j < len, ∃ p qq, arrIndex xs j = .ref "Array" p ∧ q < p ∧ q < qq ∧
      arrGet H p = some [.ref "Array" qq, .ref "Array" q] ∧
      ∃ hj : b + j < es.length, arrGet H qq = some [es[b + j].1, es[b + j].2]

/-- memo より前の番地だけを書き換えても `HashSliceDupAt` は崩れない。 -/
theorem HashSliceDupAt.stab {X : Nat → Prop} {H H' : Heap} {r : Value} {es : List (Value × Value)} {b len q : Nat}
    (h : HashSliceDupAt H r es b len q) (hX : ∀ x, X x → x < q) (hu : HeapUpd X H H') :
    HashSliceDupAt H' r es b len q := by
  have hn : ∀ y, q ≤ y → ¬ X y := fun y hy hx => by have := hX _ hx; omega
  obtain ⟨w, xs, hr, hqw, hw, hl, hall⟩ := h
  refine ⟨w, xs, hr, hqw, hu.arrGet (hn _ (by omega)) hw, hl, fun j hj => ?_⟩
  obtain ⟨p, qq, hi, hqp, hqq, hp, hjt, hg⟩ := hall j hj
  exact ⟨p, qq, hi, hqp, hqq, hu.arrGet (hn _ (by omega)) hp, hjt, hu.arrGet (hn _ (by omega)) hg⟩

/-- **`hash_ewo_slice_dup_find` の仕様**: 番地 `pa` の Hash（組の列 `es`、`j` 番目の値は整数 `vf j`、回している `each` はない）について、
`hash_ewo_slice_dup_find(h, k, t)`（`0 < k < 2^62`）は、`k` 組ずつの区切りを先頭から見て、最初の組の値が負の区切りにも `t` より
大きい区切りにも出会わないか、先に負の区切りに出会えば（`break nil`）nil を返す。先に最初の組の値が `t` より大きい `i` 番目の区切りに
出会えば、その区切りの末尾に先頭をもう1つ足した配列を返す。区切りの `j` 番目は `[h の i * k + j 番目の組, memo]`（`HashSliceDupAt`）。
出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_slice_dup_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table hmMs (kk + 8) "hash_ewo_slice_dup_find" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < sliceLen es.length n.toNat,
            (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∨
          ∃ i < sliceLen es.length n.toNat,
            (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧ vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen es.length n.toNat,
          (∀ j < i, (decide (vf (j * n.toNat) < 0) || decide (vf (j * n.toNat) > t)) = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) > t ∧
          HashSliceDupAt st'.heap r es (i * n.toNat) (min n.toNat (es.length - i * n.toNat)) st.heap.length) := by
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
        HashSliceDupAt H r es (i * K) (min K (es.length - i * K)) st.heap.length)
  have hSiff : ∀ j, j < S ↔ j * K < es.length := fun j => lt_sliceLen_iff hK
  have hb : ∃ r S2, denote (table hmMs (kk + 7)) HashEwoSliceMutate.«hash_ewo_slice_dup_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwoSliceMutate.Code.«hash_ewo_slice_dup_find_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoSliceMutate.Code.«hash_ewo_slice_dup_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("k", Value.int K), ("t", Value.int t)] : Env) = E1
      from rfl, bindO_ok, arrLit, allocO]
    let q := st.heap.length
    let H0 : Heap := st.heap ++ [.arr []]
    have hlx : E1.lookup "h" = .ref "Hash" pa := by simp [E1, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlx]
    have hpq : pa < q := hashGet_lt_length hh
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hmMs) (k := kk + 5) (a := pa) (g := .ref "Array" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hmMs_free (hmMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := hmMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E1, heap := H1 }) (n := K) hmMs_free (hmMs_nodef _ (by simp)) (by omega) (by omega)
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
        HashSliceDupAt s.heap v es (i * K) (min K (es.length - i * K)) q
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hO : EnumObj H2 n0 (.ref "Hash" pa) (.sym "each_with_object") (.ref "Array" q) := hA.obj.append _
    have hqL : q < H2.length := by simp [H2, H1, H0, q]
    have hpack := hash_ewo_slice_chunkStopsETX (B := True) (X := False) (W := fun j => H2.length ≤ j) (k := kk)
      (g := .ref "Array" q) (a := n1) (b := n0) (ha := pa) (c := c) (h := H2)
      (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp)) (hmMs_nodef _ (by simp))
      (by simp [n1, H2, H1, H0]) (by simp [n0, H2, H1, H0]) (by simp [H2, H1, H0]; omega) hO
      hf2 hr2 hm2 ha2 (hashGet_append3 _ _ _ hh) hfuel hK hK'
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n1) (h := H2)
      (hmMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun _ _ _ h _ => h) (fun v s e h => h)
      (fun v s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, a7.stab (fun x hx => by omega) hu⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hiL : i * K < es.length := (hSiff _).1 hil
        obtain ⟨q0, ps, p0, p1, rfl, hq0l, hqg, hidx, hp0l, hp1l, hpg, hjt, hpg1⟩ := heldEwo_at hR (t := 0) (by omega)
        have hpsl : ps.length = min K (es.length - i * K) := by
          obtain ⟨_, ps0, hv0, -, hg0, hl0, -⟩ := hR
          cases hv0
          rw [hqg] at hg0
          cases hg0
          exact hl0
        have hpos : 0 < ps.length := by rw [hpsl]; omega
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg1
        have hidx0 : arrIndex ps 0 = .ref "Array" p0 := hidx
        have hval : es[i * K].2 = .int (vf (i * K)) := hv _ hjt
        rw [hval] at hpg1
        have hq0p0 : q0 ≠ p0 := fun he => heldEwo_not_pair hR (he ▸ hpg) (fun p hp => by cases hp; exact hqL)
        have hq0p1 : q0 ≠ p1 := fun he => heldEwo_not_pair hR (he ▸ hpg1) (fun p hp => by cases hp)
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
          have hpg1' : arrGet Hs p1 = some [es[i * K].1, .int (vf (i * K))] := by rw [arrGet_set_ne hq0p1]; exact hpg1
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := fun j => H2.length ≤ j) hq0l _, ?_, ?_⟩
          · intro ht
            have hk : t < vf (i * K) := by
              by_cases hk : t < vf (i * K)
              · exact hk
              · simp [hk] at ht
            refine ⟨ho, hfr', i, hil, hJ, by simp [brk, g, hneg], by simp [hit, g, hk], q0, ps, rfl, by omega,
              by rw [hidx0]; exact hqg', hpsl, fun j hj => ?_⟩
            obtain ⟨q1, ps1, p, qq, he1, -, hg1, hidx1, hpl, hqql, hpgj, hjtj, hqqg⟩ := heldEwo_at hR (t := j) hj
            cases he1
            obtain rfl := Option.some.inj (hqg.symm.trans hg1)
            have hvj : es[i * K + j].2 = .int (vf (i * K + j)) := hv _ hjtj
            have hq0p : q0 ≠ p := fun he => heldEwo_not_pair hR (he ▸ hpgj) (fun p hp => by cases hp; exact hqL)
            have hq0qq : q0 ≠ qq := fun he => heldEwo_not_pair hR (he ▸ (hvj ▸ hqqg)) (fun p hp => by cases hp)
            exact ⟨p, qq, hidx1, by omega, by omega, by rw [arrGet_set_ne hq0p]; exact hpgj, hjtj,
              by rw [arrGet_set_ne hq0qq]; exact hqqg⟩
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk : t < vf (j * K)
              · simp [hk] at ht
              · simp [brk, hit, g]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => H2.length ≤ j) H2 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by simp [H2, H1, H0]; omega) (hashGet_append3 _ _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hsm⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hit, decide_eq_true_eq] at hh'
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inr ⟨i, hi, hpre, hb, hh', hsm⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hi, hpre, hb⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoSliceMutate.«hash_ewo_slice_dup_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoSliceMutate
