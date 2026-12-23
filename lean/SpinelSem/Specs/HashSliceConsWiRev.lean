import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsWiRev
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.Specs.RevEwiRaise
import SpinelSem.Specs.SliceConsRaise

/-!
# tests/programs/hash_slice_cons_wi_rev.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsWiRev.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsWiRev.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsWiRev.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsWiRev

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_wi_rev.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsWiRev.program =
      { stdout := "3\n3\n0\n0\n6\n4\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_wi_rev.rb のメソッド表。 -/
def hsMs : Methods := [HashSliceConsWiRev.«hash_slice_wi_rev», HashSliceConsWiRev.«hash_cons_wi_rev»]

theorem hsMs_free : EnumrFree hsMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hsMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_slice", "Hash#each_slice&", "Hash#each_cons", "Hash#each_cons&", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#reverse_each&"]) :
    NoDef hsMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切りの `with_index(1)` の Enumerator を `reverse_each` で回し、位置が下限を下回ったら例外で抜ける

`hash_slice_wi_rev(h, k, m)` は `h.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }`
を `rescue IndexError` で囲む。Range から直接作った版の `Specs.RangeSliceConsEnumr.range_slice_wi_rev_call` と同じ証明で、
`with_index(1)` が包む Enumerator を Hash から直接作った `each_slice` の Enumerator（`hash_slice_wi_reverse_each_stopsE`）にしたもの。
区切りの中身は組の配列だが、使うのは区切りの長さ（`assocSliceR` の長さの項）だけ。
-/

/-- **`hash_slice_wi_rev` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）について、`hash_slice_wi_rev(h, k, m)` は
`L - min L ((m - 1).toNat * k)` を返す（組を `k` 個ずつに区切り、1 から数えた位置が `m` 以上の区切りの長さを足す）。出力は変えない。
前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）。 -/
theorem hash_slice_wi_rev_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (es, d, n)) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) :
    ∃ st', table hsMs (kk + 8) "hash_slice_wi_rev" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (es.length - min es.length ((m - 1).toNat * k.toNat) : Nat)), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode ⊢
  have hSL : sliceLen L K ≤ L := sliceLen_le hK
  have hLS : L ≤ sliceLen L K * K := le_sliceLen_mul L hK
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd] at hSL hLS
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  let tv : Nat → Nat := fun i => L - min L ((S - i) * K)
  have hb : ∃ S2, denote (table hsMs (kk + 7)) HashSliceConsWiRev.«hash_slice_wi_rev».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (tv (min S C) : Nat)), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsWiRev.Code.«hash_slice_wi_rev_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (tv j : Nat)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsWiRev.Code.«hash_slice_wi_rev», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) =
        Et 0 := by
      have : tv 0 = 0 := by simp only [tv, Nat.sub_zero, Nat.min_eq_left hLS, Nat.sub_self]
      simp [Et, Env.set, this]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hlh, hlk, bindO_ok]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2⟩ := hash_each_slice_enumr (ms := hsMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) hsMs_free (hsMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    simp only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hsMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) hsMs_free (hsMs_nodef _ (by simp))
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
      (L := H3.length) (o := 1) (h := H3) hsMs_free (hsMs_nodef _ (by simp)) (hsMs_nodef _ (by simp))
      (hsMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL, hSd] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, q, ps, rfl, -, hqg, hpl, -⟩ := hR
        rw [hL, hSd] at hil hpg hpl
        have hiS : i < S := hil
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp only [hix] at hpg
        let Ex : Env := ((Et i).set "s" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams (Et i) ["s", "i"] (yieldArgs ["s", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (tv i : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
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
          have hsum := Specs.SliceConsRaise.slice_sum_step L K (S - 1 - i)
          have hsi : S - 1 - i + 1 = S - i := by omega
          rw [hsi] at hsum
          have htv : ((tv i : Nat) : Int) + ((min K (L - (S - 1 - i) * K) : Nat) : Int) = ((tv (i + 1) : Nat) : Int) := by
            simp only [tv, show S - (i + 1) = S - 1 - i by omega]; omega
          have hfs : Fits c.mode (((tv i : Nat) : Int) + ((min K (L - (S - 1 - i) * K) : Nat) : Int)) := by
            rw [htv]; exact hfitL _ (by omega) (by simp only [tv]; omega)
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array]
          simp only [arraySendO, hqg, hpl, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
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
  have hres : tv (min S C) = L - min L ((m - 1).toNat * K) := by
    simp only [tv]
    by_cases hm : (m - 1).toNat ≤ S
    · have : S - min S C = (m - 1).toNat := by simp only [C]; omega
      rw [this]
    · have h1 : S - min S C = S := by simp only [C]; omega
      have h2 : S * K ≤ (m - 1).toNat * K := Nat.mul_le_mul_right K (by omega)
      rw [h1, Nat.min_eq_left hLS, Nat.min_eq_left (Nat.le_trans hLS h2)]
  rw [hres] at hb
  exact ⟨_, table_call (m := HashSliceConsWiRev.«hash_slice_wi_rev») rfl rfl hb, ho⟩

/-!
### Hash の窓の `with_index(1)` の Enumerator を `reverse_each` で回し、位置が下限を下回ったら `break` で抜ける

`hash_cons_wi_rev(h, k, m)` は `h.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }`。
Range から直接作った版の `Specs.RangeSliceConsEnumr.range_cons_wi_rev_call` と同じ証明で、`with_index(1)` が包む Enumerator を
Hash から直接作った `each_cons` の Enumerator（`hash_cons_wi_reverse_each_stopsE`）にしたもの。窓の数を `S = L + 1 - k`
（`L` は Hash の組の数）とすると、不変条件は「`t` は `i * k`、`i ≤ C`」（`C = (S + 1 - m).toNat`）。
-/

/-- **`hash_cons_wi_rev` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）について、`hash_cons_wi_rev(h, k, m)` は
`k * min S (S + 1 - m).toNat`（`S = L + 1 - k` は窓の数）を返す（1 から数えた位置が `m` 以上の窓の長さを足す）。出力は変えない。
前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より
小さいこと）、途中の和 `j * k` が整数のモードに収まること。 -/
theorem hash_cons_wi_rev_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k m : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (es, d, n)) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807)
    (hfitT : ∀ j : Nat, j ≤ es.length + 1 - k.toNat → Fits c.mode ((j * k.toNat : Nat) : Int)) :
    ∃ st', table hsMs (kk + 8) "hash_cons_wi_rev" [.ref "Hash" ha, .int k, .int m] c st =
      (.ok (.int (min (es.length + 1 - k.toNat)
        ((((es.length + 1 - k.toNat : Nat) : Int) + 1 - m).toNat) * k.toNat : Nat)), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hfitT ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode hfitT ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp only [hSd] at hfitT ⊢
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hsMs (kk + 7)) HashSliceConsWiRev.«hash_cons_wi_rev».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int (min S C * K : Nat)), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsWiRev.Code.«hash_cons_wi_rev_eq»]
    let Et : Nat → Env := fun j =>
      [("t", .int (j * K : Nat)), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
    simp only [HashSliceConsWiRev.Code.«hash_cons_wi_rev», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "t"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    obtain ⟨fs2, hcn, hf2, hr2, hm2, ha2⟩ := hash_each_cons_enumr (ms := hsMs) (k := kk + 5) (a := ha)
      (c := c) (st := S0) (n := K) hsMs_free (hsMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcn]
    simp only [bindO_ok]
    let db := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := hsMs) (k := kk + 5) (b := db) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) hsMs_free (hsMs_nodef _ (by simp))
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
      (L := H3.length) (o := 1) (h := H3) hsMs_free (hsMs_nodef _ (by simp)) (hsMs_nodef _ (by simp))
      (hsMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hh3 hK hK' (by rw [hL]; exact hfuel) (by rw [hL]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [hL] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, q, ps, rfl, -, hqg, hpl, -⟩ := hR
        rw [hL, hSd] at hil hpg
        have hiS : i < S := hil
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp only [hix] at hpg
        let Ex : Env := ((Et i).set "w" (.ref "Array" q)).set "i" (.int ((S - i : Nat) : Int))
        have hbind : bindParams (Et i) ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hpg, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((S - i : Nat) : Int) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (i * K : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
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
          have htv : ((i * K : Nat) : Int) + (K : Int) = (((i + 1) * K : Nat) : Int) := by
            rw [Nat.succ_mul]; push_cast; rfl
          have hfs : Fits c.mode (((i * K : Nat) : Int) + (K : Int)) := by rw [htv]; exact hfitT _ (by omega)
          simp only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, dispatch_array]
          simp only [arraySendO, hqg, hpl, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["w", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, Int.add_mul])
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
  exact ⟨_, table_call (m := HashSliceConsWiRev.«hash_cons_wi_rev») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashSliceConsWiRev
