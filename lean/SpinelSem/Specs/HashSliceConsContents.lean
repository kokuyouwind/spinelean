import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsContents
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.Specs.RevEwiRaise

/-!
# tests/programs/hash_slice_cons_contents.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsContents.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsContents.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsContents.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsContents

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_contents.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsContents.program =
      { stdout := "16\n8\n0\n0\n15\n4\n0\n90\n[8, 6, 4]\n[]\n[30, 20, 10]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_contents.rb のメソッド表。 -/
def hcMs : Methods := [HashSliceConsContents.«hash_slice_first_vals», HashSliceConsContents.«hash_cons_first_keys»,
  HashSliceConsContents.«hash_cons_vals_into»]

theorem hcMs_free : EnumrFree hcMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hcMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#reverse_each&"]) :
    NoDef hcMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切りの最初の組の値を後ろから足し、位置が下限を下回ったら例外で抜ける

`hash_slice_first_vals(h, k, m)` は `h.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s[0][1] }`
を `rescue IndexError` で囲む。`Specs.HashSliceConsWiRev.hash_slice_wi_rev_call` と同じ証明で、ブロックが区切りの長さの代わりに
区切りの中身（最初の組の値）を読む。区切りの `t` 番目の組は `assocSliceR_at` で読む。和は後ろから足すので `tailSum` で言う。
-/

/-- **`hash_slice_first_vals` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）の値がどれも整数 `vf j` のとき、
`hash_slice_first_vals(h, k, m)` は、組を `k` 個ずつに区切った `S = sliceLen L k` 個の区切りのうち、1 から数えた位置が `m` 以上の
もの（後ろから `min S (S + 1 - m).toNat` 個）について、区切りの最初の組の値 `vf (j * k)` を足したものを返す。出力は変えない。
前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）、途中の和が整数のモードに収まること。 -/
theorem hash_slice_first_vals_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfitT : ∀ j : Nat, j ≤ sliceLen es.length k.toNat →
      Fits c.mode (tailSum (fun j => vf (j * k.toNat)) (sliceLen es.length k.toNat) j)) :
    ∃ st', table hcMs (kk + 8) "hash_slice_first_vals" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (tailSum (fun j => vf (j * k.toNat)) (sliceLen es.length k.toNat)
        (min (sliceLen es.length k.toNat) (((sliceLen es.length k.toNat : Nat) : Int) + 1 - m).toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfitT ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfitT ⊢
  have hSL : sliceLen L K ≤ L := sliceLen_le hK
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hSL hfitT ⊢
  let f : Nat → Int := fun j => vf (j * K)
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashSliceConsContents.«hash_slice_first_vals».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (tailSum f S (min S C))), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsContents.Code.«hash_slice_first_vals_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (tailSum f S j)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [HashSliceConsContents.Code.«hash_slice_first_vals», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, tailSum_zero]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hlh, hlk, bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2⟩ := hash_each_slice_enumr (ms := hcMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hcMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) hcMs_free (hcMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hh3 : hashGet H3 ha = some (es, d, n) := hashGet_append_left (hashGet_append_left hh)
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_slice_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := db)
      (L := H3.length) (o := 1) (h := H3) hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (hcMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL, hSd] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, hx⟩ := hR
        rw [hL, hSd] at hil hpg hx
        have hiS : i < S := hil
        have hjL : (S - 1 - i) * K < L := (hSiff _).1 (by omega)
        obtain ⟨q, ps, p', rfl, hqg, hidx, hjt, hpg'⟩ := assocSliceR_at hx (t := 0) (by
          rw [hL]; exact Nat.lt_min.2 ⟨hK, by omega⟩)
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg'
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hix] at hpg
        let Ex : Env := ((Et i).set "s" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams (Et i) ["s", "i"] (yieldArgs ["s", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (tailSum f S i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hlt' : ((S - i : Nat) : Int) < m
        · -- 位置が m を下回った: IndexError で抜ける
          have hiC' : i = C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s", "i"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          have hval : es[(S - 1 - i) * K].2 = .int (f (S - 1 - i)) := hv _ hjt
          have htv : tailSum f S i + f (S - 1 - i) = tailSum f S (i + 1) := by
            rw [tailSum_succ]; omega
          have hfs : Fits c.mode (tailSum f S i + f (S - 1 - i)) := by rw [htv]; exact hfitT _ (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array, lit_run (fits_zero' c.mode), lit_run h1]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hpg', arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["s", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, htv])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSC, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hCS, ho, hfr⟩
    · -- 区切りを回し切った
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hSC]
    · -- C 回目で IndexError
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et C, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hCS)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsContents.«hash_slice_first_vals») rfl rfl hb, ho⟩

/-!
### Hash の窓の最初の組のキーを後ろから足し、位置が下限を下回ったら `break` で抜ける

`hash_cons_first_keys(h, k, m)` は `h.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w[0][0] }`。
`Specs.HashSliceConsWiRev.hash_cons_wi_rev_call` と同じ証明で、ブロックが窓の長さの代わりに窓の中身（最初の組のキー）を読む。
`j` 番目の窓の最初の組は `es` の `j` 番目なので、和は後ろの窓から数えたキーの和になる。
-/

/-- **`hash_cons_first_keys` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーがどれも整数 `kf j` のとき、
`hash_cons_first_keys(h, k, m)` は、`S = L + 1 - k` 個の窓のうち、1 から数えた位置が `m` 以上のもの（後ろから
`min S (S + 1 - m).toNat` 個）について、窓の最初の組のキー `kf j` を足したものを返す。出力は変えない。
前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）、途中の和が整数のモードに収まること。 -/
theorem hash_cons_first_keys_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (kf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfitT : ∀ j : Nat, j ≤ es.length + 1 - k.toNat → Fits c.mode (tailSum kf (es.length + 1 - k.toNat) j)) :
    ∃ st', table hcMs (kk + 8) "hash_cons_first_keys" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (tailSum kf (es.length + 1 - k.toNat)
        (min (es.length + 1 - k.toNat) ((((es.length + 1 - k.toNat : Nat) : Int) + 1 - m).toNat)))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfitT ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfitT ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp -implicitDefEqProofs only [hSd] at hfitT ⊢
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hcMs (kk + 7)) HashSliceConsContents.«hash_cons_first_keys».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (tailSum kf S (min S C))), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsContents.Code.«hash_cons_first_keys_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (tailSum kf S j)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [HashSliceConsContents.Code.«hash_cons_first_keys», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, tailSum_zero]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlh, hlk]
    obtain ⟨fs2, hcn, hf2, hr2, hm2, ha2⟩ := hash_each_cons_enumr (ms := hcMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hcMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) hcMs_free (hcMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hh3 : hashGet H3 ha = some (es, d, n) := hashGet_append_left (hashGet_append_left hh)
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_cons_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := db)
      (L := H3.length) (o := 1) (h := H3) hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (hcMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, hx⟩ := hR
        rw [hL, hSd] at hil hpg hx
        have hiS : i < S := hil
        obtain ⟨q, ps, p', rfl, hqg, hidx, hjt, hpg'⟩ := assocConsR_at hx (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg'
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hix] at hpg
        let Ex : Env := ((Et i).set "w" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams (Et i) ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (tailSum kf S i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hlt' : ((S - i : Nat) : Int) < m
        · -- 位置が m を下回った: break で抜ける
          have hiC' : i = C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          right; left
          simp -implicitDefEqProofs only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w", "i"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          have hval : es[S - 1 - i].1 = .int (kf (S - 1 - i)) := hkey _ hjt
          have htv : tailSum kf S i + kf (S - 1 - i) = tailSum kf S (i + 1) := by
            rw [tailSum_succ]; omega
          have hfs : Fits c.mode (tailSum kf S i + kf (S - 1 - i)) := by rw [htv]; exact hfitT _ (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, dispatch_array, lit_run (fits_zero' c.mode)]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hpg', arrIndex_pair_zero, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["w", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, htv])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSC, ho, hfr⟩ | ⟨e, rfl, rfl, hCS, ho, hfr⟩
    · -- 窓を回し切った
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_left hSC]
    · -- C 回目で break
      have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et C, frames := st.frames }, ?_, ho⟩
      simp [bindO, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hCS)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsContents.«hash_cons_first_keys») rfl rfl hb, ho⟩

/-!
### ブロックが配列を書き換える形: Hash の窓の最初の組の値を後ろから配列に積む

`hash_cons_vals_into(h, k, m)` は `e = h.each_cons(k).with_index(1); r = []; e.reverse_each { |w, i| break if i < m; r << w[0][1] }`。
利用者のブロックが、Enumerator を作ったあとに作った配列 `r` を書き換える（`hash_cons_wi_reverse_each_stopsE` の `W` が `r` の番地）。
不変条件は「`i` 回目のあと `r` の中身は後ろの窓から `i` 個の最初の組の値」で、ブロックが `r` を書き換えても、まだ渡していない窓と
その組の配列は崩れない（`r` は Hash と窓の配列より前の番地なので、補題の `W` の条件を満たす）。
-/

/-- **`hash_cons_vals_into` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）の値がどれも整数 `vf j` のとき、
`hash_cons_vals_into(h, k, m)` は新しい配列を返し、その中身は `S = L + 1 - k` 個の窓のうち、1 から数えた位置が `m` 以上のもの
（後ろから `c = min S (S + 1 - m).toNat` 個）の最初の組の値を、後ろの窓から順に並べたもの `[vf (S - 1), vf (S - 2), …, vf (S - c)]`。
出力は変えない。前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）と、`L` が繰り返しの上限より小さいこと（Spinel モードでは
`Integer` の上限より小さいこと）。 -/
theorem hash_cons_vals_into_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) :
    ∃ r st', table hcMs (kk + 8) "hash_cons_vals_into" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.ref "Array" r), st') ∧
      arrGet st'.heap r = some ((List.range (min (es.length + 1 - k.toNat)
        ((((es.length + 1 - k.toNat : Nat) : Int) + 1 - m).toNat))).map
          fun t => .int (vf (es.length + 1 - k.toNat - 1 - t))) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp -implicitDefEqProofs only [hSd]
  let C := ((S : Int) + 1 - m).toNat
  let vals : Nat → List Value := fun i => (List.range i).map fun t => .int (vf (S - 1 - t))
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ ra S2, denote (table hcMs (kk + 7)) HashSliceConsContents.«hash_cons_vals_into».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.ref "Array" ra), S2) ∧ arrGet S2.heap ra = some (vals (min S C)) ∧ S2.out = st.out := by
    rw [HashSliceConsContents.Code.«hash_cons_vals_into_eq»]
    let E : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [HashSliceConsContents.Code.«hash_cons_vals_into», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    have hlh : E.lookup "h" = .ref "Hash" ha := by simp [E, Env.lookup, List.lookup]
    have hlk : E.lookup "k" = .int K := by simp [E, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) = E from rfl]
    simp -implicitDefEqProofs only [bindO_ok, hlh, hlk]
    let S0 : St := { st with env := E }
    obtain ⟨fs2, hcn, hf2, hr2, hm2, ha2⟩ := hash_each_cons_enumr (ms := hcMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) hcMs_free (hcMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hcMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) hcMs_free (hcMs_nodef _ (by simp))
    erw [hwi]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    let ra := H3.length
    let H4 : Heap := H3 ++ [.arr []]
    let E0 : Env := [("r", Value.ref "Array" ra), ("e", Value.ref "Enumerator" w), ("h", Value.ref "Hash" ha),
      ("k", Value.int K), ("m", Value.int m)]
    have hE0 : (E.set "e" (.ref "Enumerator" w)).set "r" (.ref "Array" ra) = E0 := by
      simp [E, E0, Env.set]
    simp -implicitDefEqProofs only [bindO_ok, assign_run, arrLit, allocO]
    erw [hE0]
    have hle : E0.lookup "e" = .ref "Enumerator" w := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hle]
    have hh3 : hashGet H3 ha = some (es, d, n) := hashGet_append_left (hashGet_append_left hh)
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      arrGet s.heap ra = some (vals i)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap ra = some (vals C)
    have hra : arrGet H4 ra = some (vals 0) := by simp [H4, ra, arrGet, vals]
    obtain ⟨r, s', hrun, hcase⟩ := hash_cons_wi_reverse_each_stopsE (W := (· = ra)) (k := kk) (a := w) (b := db)
      (L := ra + 1) (o := 1) (h := H3) hcMs_free (hcMs_nodef _ (by simp)) (hcMs_nodef _ (by simp))
      (hcMs_nodef _ (by simp)) (fun j hj => by subst hj; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) (Nat.le_succ _)
      (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL] at hj; omega))
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J Q (by simp [H4, ra])
      (HeapUpd.append _ _ _)
      (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, h.2.2.1, arrGet_append_list h.2.2.2 t⟩) ⟨Nat.zero_le _, rfl, rfl, hra⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr, hrs⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, hx⟩ := hR
        rw [hL, hSd] at hil hpg hx
        have hiS : i < S := hil
        obtain ⟨q, ps, p', rfl, hqg, hidx, hjt, hpg'⟩ := assocConsR_at hx (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp -implicitDefEqProofs only [Nat.add_zero] at hjt hpg'
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hix] at hpg
        let Ex : Env := (E0.set "w" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams E0 ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, E0, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlr : Ex.lookup "r" = .ref "Array" ra := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hlt' : ((S - i : Nat) : Int) < m
        · -- 位置が m を下回った: break で抜ける
          have hiC' : i = C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          right; left
          simp -implicitDefEqProofs only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_, ?_⟩⟩
          · show restoreVars E0 ["w", "i"] Ex :: st.frames = E0 :: st.frames
            simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
          · rw [← hiC']; exact hrs
        · left
          have hiC' : i + 1 ≤ C := by simp -implicitDefEqProofs only [C] at hiC ⊢; omega
          have hval : es[S - 1 - i].2 = .int (vf (S - 1 - i)) := hv _ hjt
          have hral : ra < s.heap.length := arrGet_lt hrs
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlr, hlw, dispatch_array, lit_run (fits_zero' c.mode), lit_run h1]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hidx, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hpg',
            arrIndex_pair_one, hval]
          simp -implicitDefEqProofs only [bindO_ok]
          simp -implicitDefEqProofs only [arraySendO, hrs, retToO, handleO, excO, St.setHeap]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ra)) rfl _, hiC', ho, ?_, ?_⟩
          · show restoreVars E0 ["w", "i"] Ex :: st.frames = E0 :: st.frames
            simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
          · rw [arrGet_set_self hral]
            simp [vals, List.range_succ])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSC, ho, hfr, hrs⟩ | ⟨e, rfl, rfl, hCS, ho, hfr, hrs⟩
    · -- 窓を回し切った
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, ?_, ho⟩
      · simp [bindO, E0, Env.lookup, List.lookup]
      · simpa [Nat.min_eq_left hSC] using hrs
    · -- C 回目で break
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, ?_, ho⟩
      · simp [bindO, E0, Env.lookup, List.lookup]
      · simpa [Nat.min_eq_right (Nat.le_of_lt hCS)] using hrs
  obtain ⟨ra, S2, hb, hra, ho⟩ := hb
  exact ⟨ra, _, table_call (m := HashSliceConsContents.«hash_cons_vals_into») rfl rfl hb, hra, ho⟩

end SpinelSem.Specs.HashSliceConsContents
