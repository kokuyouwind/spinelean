import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceWiRevEach
import SpinelSem.SliceWiRevEachLemmas
import SpinelSem.Specs.SliceEwiRaise

/-!
# tests/programs/slice_wi_rev_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceWiRevEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceWiRevEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceWiRevEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceWiRevEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_wi_rev_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceWiRevEach.program =
      { stdout := "3\n7\n0\n0\n4\n9\n15\n0\n0\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- slice_wi_rev_each.rb のメソッド表。 -/
def swMs : Methods := [SliceWiRevEach.«slice_wi_rev», SliceWiRevEach.«cons_wi_rev»]

theorem swMs_free : EnumrFree swMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem swMs_nodef (f : String)
    (hf : f ∈ ["Integer#times", "Enumerator#each_slice", "Enumerator#each_cons", "Enumerator#with_index",
      "Enumerator#with_index&", "Enumerator#reverse_each&", "Enumerator#each_slice&", "Enumerator#each_cons&"]) :
    NoDef swMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `n.times` の区切りの `with_index(1)` の Enumerator を `reverse_each` で回し、位置が下限を下回ったら例外で抜ける

`slice_wi_rev(n, k, m)` は `n.times.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }` を
`rescue IndexError` で囲む。区切りの数を `S` とすると、`i` 回目（0 から）のブロックは組 `[区切り S - 1 - i, S - i]` を受ける
（`revChainS_slice_wi_reverse_each_stopsE`）。位置 `S - i` が `m` 以上なら `t` に区切りの長さを足し、そうでなければ IndexError で抜ける。
不変条件は「`t` は後ろから `i` 個の区切りの長さの和 `L - min L ((S - i) * k)`、`i ≤ C`」（`C = (S + 1 - m).toNat` は足す回数の上限）。
-/

/-- **`slice_wi_rev` の仕様**: `slice_wi_rev(n, k, m)` は `n.toNat - min n.toNat ((m - 1).toNat * k)` を返す（`0, 1, …, n - 1` を `k` 個
ずつに区切り、1 から数えた位置が `m` 以上の区切りの長さを足す）。出力は変えない。前提は、`0 < k < 2^62`（`each_slice` の引数の範囲）、
`n` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem slice_wi_rev_call (kk : Nat) (n k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table swMs (kk + 8) "slice_wi_rev" [.int n, .int k, .int m] c st =
      (.ok (.int (n.toNat - min n.toNat ((m - 1).toNat * k.toNat) : Nat)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := n.toNat
  have hSL : sliceLen L K ≤ L := sliceLen_le hK
  have hLS : L ≤ sliceLen L K * K := le_sliceLen_mul L hK
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd] at hSL hLS
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  let tv : Nat → Nat := fun i => L - min L ((S - i) * K)
  have hb : ∃ S2, denote (table swMs (kk + 7)) SliceWiRevEach.«slice_wi_rev».body c
        { st with env := ["n", "k", "m"].zip [Value.int n, .int K, .int m] } =
        (.ok (.int (tv (min S C) : Nat)), S2) ∧ S2.out = st.out := by
    rw [SliceWiRevEach.Code.«slice_wi_rev_eq»]
    let Et : Nat → Env := fun j => [("t", .int (tv j : Nat)), ("n", Value.int n), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [SliceWiRevEach.Code.«slice_wi_rev», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("k", Value.int K), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      have : tv 0 = 0 := by simp -implicitDefEqProofs only [tv, Nat.sub_zero, Nat.min_eq_left hLS, Nat.sub_self]
      simp [Et, Env.set, this]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := swMs) (k := kk + 5) (n := n) (c := c) (st := S0) swMs_free
      (swMs_nodef _ (by simp))
    erw [htimes]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := swMs) (k := kk + 5) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) (n := K) swMs_free (swMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    simp -implicitDefEqProofs only [bindO_ok]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := swMs) (k := kk + 5) (b := d) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) swMs_free (swMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevChainS H3 (.times n) (timesVals n) 0 n0 :=
      ⟨fsA, fieldsGet_append_list (fieldsGet_append_list hfA _) _, hrA, hmA, rfl⟩
    have htl : (timesVals n).length = L := timesVals_length n
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_slice_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := d)
      (L := H3.length) (o := 1) (h := H3) swMs_free (swMs_nodef _ (by simp)) (swMs_nodef _ (by simp))
      (swMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hsrc hK hK' (by rw [htl]; exact hfuel) (by rw [htl]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [htl, hSd] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        rw [htl, hSd] at hil hpg hqg
        have hiS : i < S := hil
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hix] at hpg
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
          have hlen : (sliceAt (revIter 0 (timesVals n)) K (S - 1 - i)).length = min K (L - (S - 1 - i) * K) := by
            rw [Specs.SliceConsRaise.sliceAt_length_min]; simp [L]
          have hsum := Specs.SliceConsRaise.slice_sum_step L K (S - 1 - i)
          have hsi : S - 1 - i + 1 = S - i := by omega
          rw [hsi] at hsum
          have htv : ((tv i : Nat) : Int) + ((min K (L - (S - 1 - i) * K) : Nat) : Int) = ((tv (i + 1) : Nat) : Int) := by
            simp -implicitDefEqProofs only [tv, show S - (i + 1) = S - 1 - i by omega]; omega
          have hfs : Fits c.mode (((tv i : Nat) : Int) + ((min K (L - (S - 1 - i) * K) : Nat) : Int)) := by
            rw [htv]; exact hfitL _ (by omega) (by simp -implicitDefEqProofs only [tv]; omega)
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array]
          simp -implicitDefEqProofs only [arraySendO, hqg, hlen, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["s", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, htv])
    rw [htl, hSd] at hcase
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
  have hres : tv (min S C) = L - min L ((m - 1).toNat * K) := by
    simp -implicitDefEqProofs only [tv]
    by_cases hm : (m - 1).toNat ≤ S
    · have : S - min S C = (m - 1).toNat := by simp -implicitDefEqProofs only [C]; omega
      rw [this]
    · have h1 : S - min S C = S := by simp -implicitDefEqProofs only [C]; omega
      have h2 : S * K ≤ (m - 1).toNat * K := Nat.mul_le_mul_right K (by omega)
      rw [h1, Nat.min_eq_left hLS, Nat.min_eq_left (Nat.le_trans hLS h2)]
  rw [hres] at hb
  exact ⟨_, table_call (m := SliceWiRevEach.«slice_wi_rev») rfl rfl hb, ho⟩

/-!
### `n.times` の窓の `with_index(1)` の Enumerator を `reverse_each` で回し、位置が下限を下回ったら `break` で抜ける

`cons_wi_rev(n, k, m)` は `n.times.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }`。窓の数を
`S = n + 1 - k` とすると、`i` 回目（0 から）のブロックは組 `[窓 S - 1 - i, S - i]` を受ける（`revChainS_cons_wi_reverse_each_stopsE`）。
窓の長さはどれも `k` なので、不変条件は「`t` は `i * k`、`i ≤ C`」（`C = (S + 1 - m).toNat`）。
-/

/-- **`cons_wi_rev` の仕様**: `cons_wi_rev(n, k, m)` は `k * min S (S + 1 - m).toNat`（`S = n + 1 - k` は窓の数）を返す（1 から数えた
位置が `m` 以上の窓の長さを足す）。出力は変えない。前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`n` が繰り返しの上限より
小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、途中の和 `j * k` が整数のモードに収まること。 -/
theorem cons_wi_rev_call (kk : Nat) (n k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfitT : ∀ j : Nat, j ≤ n.toNat + 1 - k.toNat → Fits c.mode ((j * k.toNat : Nat) : Int)) :
    ∃ st', table swMs (kk + 8) "cons_wi_rev" [.int n, .int k, .int m] c st =
      (.ok (.int (min (n.toNat + 1 - k.toNat) ((((n.toNat + 1 - k.toNat : Nat) : Int) + 1 - m).toNat) * k.toNat : Nat)), st') ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast] at hfitT ⊢
  let L := n.toNat
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  simp -implicitDefEqProofs only [show n.toNat + 1 - K = S from hSd] at hfitT ⊢
  let C := ((S : Int) + 1 - m).toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table swMs (kk + 7)) SliceWiRevEach.«cons_wi_rev».body c
        { st with env := ["n", "k", "m"].zip [Value.int n, .int K, .int m] } =
        (.ok (.int (min S C * K : Nat)), S2) ∧ S2.out = st.out := by
    rw [SliceWiRevEach.Code.«cons_wi_rev_eq»]
    let Et : Nat → Env := fun j => [("t", .int (j * K : Nat)), ("n", Value.int n), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [SliceWiRevEach.Code.«cons_wi_rev», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("k", Value.int K), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hn]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := swMs) (k := kk + 5) (n := n) (c := c) (st := S0) swMs_free
      (swMs_nodef _ (by simp))
    erw [htimes]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hcn, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := swMs) (k := kk + 5) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) (n := K) swMs_free (swMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcn]
    simp -implicitDefEqProofs only [bindO_ok]
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [lit_run h1, bindO_ok]
    obtain ⟨fs3, hwi, hW0⟩ := with_index_enumr (ms := swMs) (k := kk + 5) (b := d) (off := 1) (c := c)
      (st := { S0 with heap := H2 }) swMs_free (swMs_nodef _ (by simp))
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    let w := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevChainS H3 (.times n) (timesVals n) 0 n0 :=
      ⟨fsA, fieldsGet_append_list (fieldsGet_append_list hfA _) _, hrA, hmA, rfl⟩
    have htl : (timesVals n).length = L := timesVals_length n
    obtain ⟨r, s', hrun, hcase⟩ := revChainS_cons_wi_reverse_each_stopsE (W := fun _ => False) (k := kk) (a := w) (b := d)
      (L := H3.length) (o := 1) (h := H3) swMs_free (swMs_nodef _ (by simp)) (swMs_nodef _ (by simp))
      (swMs_nodef _ (by simp)) (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf2 _) hr2 hm2 ha2
      hsrc hK hK' (by rw [htl]; exact hfuel) (by rw [htl]; exact hmode)
      (fun j hj => hfitL _ (by omega) (by rw [htl] at hj; omega))
      Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ hR
        obtain ⟨hi, p, x, rfl, -, hpg, ⟨q, rfl, hqg⟩, -⟩ := hR
        rw [htl, hSd] at hil hpg hqg
        have hiS : i < S := hil
        have hix : (1 : Int) + ((S - 1 - i : Nat) : Int) = ((S - i : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hix] at hpg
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
          have hlen : ((revIter 0 (timesVals n)).drop (S - 1 - i) |>.take K).length = K := by
            simp -implicitDefEqProofs only [revIter, List.length_take, List.length_drop, htl]; omega
          have htv : ((i * K : Nat) : Int) + (K : Int) = (((i + 1) * K : Nat) : Int) := by
            rw [Nat.succ_mul]; push_cast; rfl
          have hfs : Fits c.mode (((i * K : Nat) : Int) + (K : Int)) := by rw [htv]; exact hfitT _ (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, dispatch_array]
          simp -implicitDefEqProofs only [arraySendO, hqg, hlen, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["w", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, Int.add_mul])
    rw [htl, hSd] at hcase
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
  exact ⟨_, table_call (m := SliceWiRevEach.«cons_wi_rev») rfl rfl hb, ho⟩

end SpinelSem.Specs.SliceWiRevEach
