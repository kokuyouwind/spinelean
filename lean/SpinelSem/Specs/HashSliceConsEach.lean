import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsEach
import SpinelSem.HashSliceConsEachLemmas
import SpinelSem.Specs.RevEwiRaise

/-!
# tests/programs/hash_slice_cons_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsEach.program =
      { stdout := "24\n12\n0\n0\n4321\n36\n12\n0\n90\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_each.rb のメソッド表。 -/
def heMs : Methods := [HashSliceConsEach.«hash_slice_all_vals», HashSliceConsEach.«hash_cons_all_keys»]

theorem heMs_free : EnumrFree heMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem heMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#reverse_each&"]) :
    NoDef heMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切りの組の値を全部、後ろの区切りから足し、位置が下限を下回ったら例外で抜ける

`hash_slice_all_vals(h, k, m)` は
`h.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; s.each { |kv| t += kv[1] } }` を
`rescue IndexError` で囲む。`Specs.HashSliceConsContents.hash_slice_first_vals_call` と同じ外側の不変条件で、ブロックの中の
`s.each { ... }` を `pairs_each_add`（入れ子のブロックの不変条件）で1回ぶんにまとめる。区切りの中身は `assocSliceR_get` で読む。
外の和は後ろの区切りから足すので `tailSum`、区切りの中の和は前から足すので `rangeSum` で言う。
-/

/-- **`j` 番目の区切りの値の和**: 組を `K` 個ずつに区切った `j` 番目の区切り（`j * K` 番目から `min K (L - j * K)` 個）の値の和。 -/
def sliceValSum (vf : Nat → Int) (L K j : Nat) : Int := rangeSum vf (j * K) (min K (L - j * K))

/-- **`hash_slice_all_vals` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）の値がどれも整数 `vf j` のとき、
`hash_slice_all_vals(h, k, m)` は、組を `k` 個ずつに区切った `S = sliceLen L k` 個の区切りのうち、1 から数えた位置が `m` 以上の
もの（後ろから `min S (S + 1 - m).toNat` 個）について、区切りの組の値を全部足したもの（区切りごとの和 `sliceValSum` の和）を
返す。出力は変えない。前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは
`Integer` の上限より小さいこと）、途中の和（後ろの `i` 個の区切りの和に、`i + 1` 個目の区切りの前から `u` 個を足したもの）が
整数のモードに収まること。 -/
theorem hash_slice_all_vals_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ i u : Nat, i < sliceLen es.length k.toNat →
      u ≤ min k.toNat (es.length - (sliceLen es.length k.toNat - 1 - i) * k.toNat) →
      Fits c.mode (tailSum (sliceValSum vf es.length k.toNat) (sliceLen es.length k.toNat) i +
        rangeSum vf ((sliceLen es.length k.toNat - 1 - i) * k.toNat) u)) :
    ∃ st', table heMs (kk + 8) "hash_slice_all_vals" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (tailSum (sliceValSum vf es.length k.toNat) (sliceLen es.length k.toNat)
        (min (sliceLen es.length k.toNat) (((sliceLen es.length k.toNat : Nat) : Int) + 1 - m).toNat))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  have hSL : sliceLen L K ≤ L := sliceLen_le hK
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd] at hSL hfit ⊢
  let f : Nat → Int := sliceValSum vf L K
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashSliceConsEach.«hash_slice_all_vals».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (tailSum f S (min S C))), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsEach.Code.«hash_slice_all_vals_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (tailSum f S j)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsEach.Code.«hash_slice_all_vals», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, tailSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlh, hlk, bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2⟩ := hash_each_slice_enumr (ms := heMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    simp only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := heMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) heMs_free (heMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hh3 : hashGet H3 ha = some (es, d, n) := hashGet_append_left (hashGet_append_left hh)
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_slice_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := db)
      (L := H3.length) (o := 1) (h := H3) heMs_free (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp))
      (heMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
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
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocSliceR_get hx
        rw [hL] at hpl
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp only [hix] at hpg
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
        simp only [liftE, bindO_ok]
        by_cases hlt' : ((S - i : Nat) : Int) < m
        · -- 位置が m を下回った: IndexError で抜ける
          have hiC' : i = C := by simp only [C] at hiC ⊢; omega
          right; right
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s", "i"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp only [C] at hiC ⊢; omega
          let j := S - 1 - i
          have hpos : 0 < ps.length := by
            rw [hpl]; exact Nat.lt_min.2 ⟨hK, by omega⟩
          have htv : tailSum f S i + rangeSum vf (j * K) ps.length = tailSum f S (i + 1) := by
            rw [tailSum_succ, hpl]; simp only [f, sliceValSum, j]; omega
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls]
          erw [pairs_each_add (E := Ex) (base := tailSum f S i) (f := vf) (a := j * K) hqg hpos
            (fun t ht => by
              obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
              exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_one, hv _ hjt]⟩)
            h1 hlt (by simp [Ex, Et, Env.set])
            (fun u hu => hfit i u hiS (by rw [← hpl]; exact hu))
            (by rw [hpl]; omega)]
          simp only [retToO, handleO, excO]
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
      simp only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et C, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup, Nat.min_eq_right (Nat.le_of_lt hCS)]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsEach.«hash_slice_all_vals») rfl rfl hb, ho⟩


/-!
### Hash の窓の組のキーを全部、後ろの窓から足し、位置が下限を下回ったら `break` で抜ける

`hash_cons_all_keys(h, k, m)` は `h.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; w.each { |kv| t += kv[0] } }`。
`Specs.HashSliceConsContents.hash_cons_first_keys_call` と同じ外側の不変条件で、ブロックの中の `w.each { ... }` を `pairs_each_add`
でまとめる。`j` 番目の窓は `es` の `j` 番目から `k` 個の組なので、窓ごとのキーの和は `rangeSum kf j k`。窓は重なるので、同じ組の
キーを何度も足す。
-/

/-- **`hash_cons_all_keys` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーがどれも整数 `kf j` のとき、
`hash_cons_all_keys(h, k, m)` は、`S = L + 1 - k` 個の窓のうち、1 から数えた位置が `m` 以上のもの（後ろから
`min S (S + 1 - m).toNat` 個）について、窓の組のキーを全部足したもの（窓ごとの和 `rangeSum kf j k` の和）を返す。出力は変えない。
前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）、途中の和が整数のモードに収まること。 -/
theorem hash_cons_all_keys_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx)
    (st : St) (kf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfit : ∀ i u : Nat, i < es.length + 1 - k.toNat → u ≤ k.toNat →
      Fits c.mode (tailSum (fun j => rangeSum kf j k.toNat) (es.length + 1 - k.toNat) i +
        rangeSum kf (es.length + 1 - k.toNat - 1 - i) u)) :
    ∃ st', table heMs (kk + 8) "hash_cons_all_keys" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (tailSum (fun j => rangeSum kf j k.toNat) (es.length + 1 - k.toNat)
        (min (es.length + 1 - k.toNat) ((((es.length + 1 - k.toNat : Nat) : Int) + 1 - m).toNat)))), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfit ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfit ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp only [hSd] at hfit ⊢
  let f : Nat → Int := fun j => rangeSum kf j K
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table heMs (kk + 7)) HashSliceConsEach.«hash_cons_all_keys».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (tailSum f S (min S C))), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsEach.Code.«hash_cons_all_keys_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (tailSum f S j)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsEach.Code.«hash_cons_all_keys», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, tailSum_zero]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    obtain ⟨fs2, hcn, hf2, hr2, hm2, ha2⟩ := hash_each_cons_enumr (ms := heMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) heMs_free (heMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcn]
    simp only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := heMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) heMs_free (heMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hh3 : hashGet H3 ha = some (es, d, n) := hashGet_append_left (hashGet_append_left hh)
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_cons_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := db)
      (L := H3.length) (o := 1) (h := H3) heMs_free (heMs_nodef _ (by simp)) (heMs_nodef _ (by simp))
      (heMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, hx⟩ := hR
        rw [hL, hSd] at hil hpg hx
        have hiS : i < S := hil
        obtain ⟨q, ps, rfl, hqg, hpl, hps⟩ := assocConsR_get hx
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp only [hix] at hpg
        let Ex : Env := ((Et i).set "w" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams (Et i) ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (tailSum f S i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt' : ((S - i : Nat) : Int) < m
        · -- 位置が m を下回った: break で抜ける
          have hiC' : i = C := by simp only [C] at hiC ⊢; omega
          right; left
          simp only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w", "i"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp only [C] at hiC ⊢; omega
          have htv : tailSum f S i + rangeSum kf (S - 1 - i) ps.length = tailSum f S (i + 1) := by
            rw [tailSum_succ, hpl]; simp only [f]; omega
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlw]
          erw [pairs_each_add (E := Ex) (base := tailSum f S i) (f := kf) (a := S - 1 - i) hqg (by rw [hpl]; exact hK)
            (fun t ht => by
              obtain ⟨p, hpt, hjt, hpg'⟩ := hps t ht
              exact ⟨p, _, hpt, hpg', by rw [arrIndex_pair_zero, hkey _ hjt]⟩)
            (fits_zero' c.mode) hlt (by simp [Ex, Et, Env.set])
            (fun u hu => hfit i u hiS (by rw [← hpl]; exact hu))
            (by rw [hpl]; omega)]
          simp only [retToO, handleO, excO]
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
  exact ⟨_, table_call (m := HashSliceConsEach.«hash_cons_all_keys») rfl rfl hb, ho⟩


end SpinelSem.Specs.HashSliceConsEach
