import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceConsRaise
import SpinelSem.SliceConsStopsELemmas
import SpinelSem.Specs.RevEwiRaise
import SpinelSem.Specs.TimesStops

/-!
# tests/programs/slice_cons_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceConsRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceConsRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceConsRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceConsRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_cons_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceConsRaise.program =
      { stdout := "4\n7\n0\n0\n6\n5\n0\n0\n38\n8\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `each_slice` の区切りを `with_index(1)` で回し、ブロックが例外で抜ける

`slice_wi_raise(n, k, m)` は `n.times.each_slice(k).with_index(1) { |s, i| raise IndexError if i > m; t += s.length }` を
`rescue IndexError` で囲む。`n.times.each_slice(k)` の Enumerator の `%each_pack` は、`each_slice` の一般形
`revChainS_each_slice_stopsE`（包まない `m = 0`）を `enumr_slice_enumr_chunkStopsE` で Enumerator にしたもので、例外で抜けてよい。
それを `with_index` の一般の仕様 `enumr_with_index_stopsE` に渡す。`i` 回目（0 から）のブロックは `i` 番目の区切りと添字 `1 + i` を
受け、`i ≥ m` なら IndexError で抜ける。不変条件は「`t` は最初の `i` 個の区切りの長さの和 `min L (i * k)`、`i ≤ m.toNat`」。
-/

/-- slice_cons_raise.rb のメソッド表。 -/
def scrMs : Methods := [SliceConsRaise.«slice_wi_raise», SliceConsRaise.«rev_slice_raise», SliceConsRaise.«rev_cons_raise»]

theorem scrMs_free : EnumrFree scrMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem scrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_slice&", "Enumerator#each_cons&", "Enumerator#reverse_each&", "Enumerator#with_index&",
      "Enumerator#%each_pack&", "Enumerator#each_slice", "Enumerator#reverse_each", "Range#each", "Integer#times"]) :
    NoDef scrMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `each_slice(k)` の `i` 番目の区切りの長さ。 -/
theorem sliceAt_length_min (xs : List Value) (k i : Nat) : (sliceAt xs k i).length = min k (xs.length - i * k) := by
  simp [sliceAt, Nat.min_comm]

/-- 区切りの長さの和: 最初の `i` 個の区切りの長さを足すと `min L (i * k)` になる。 -/
theorem slice_sum_step (L k i : Nat) : min L (i * k) + min k (L - i * k) = min L ((i + 1) * k) := by
  rw [Nat.succ_mul]; omega

/-- **`slice_wi_raise` の仕様**: `slice_wi_raise(n, k, m)` は `min n.toNat (m.toNat * k)` を返す（`0, 1, …, n - 1` を `k` 個ずつに
区切り、最初の `m` 個の区切りの長さを足す。`m + 1` 個目で IndexError で抜け、`rescue` に来る）。出力は変えない。前提は、
`0 < k < 2^62`（`each_slice` の引数の範囲）、`n` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem slice_wi_raise_call (kk : Nat) (n k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807) :
    ∃ st', table scrMs (kk + 6) "slice_wi_raise" [.int n, .int k, .int m] c st =
      (.ok (.int (min n.toNat (m.toNat * k.toNat) : Nat)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := n.toNat
  let M := m.toNat
  let S := sliceLen L K
  have hSL : S ≤ L := sliceLen_le hK
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table scrMs (kk + 5)) SliceConsRaise.«slice_wi_raise».body c
        { st with env := ["n", "k", "m"].zip [Value.int n, .int K, .int m] } =
        (.ok (.int (min L (M * K) : Nat)), S2) ∧ S2.out = st.out := by
    rw [SliceConsRaise.Code.«slice_wi_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (min L (j * K) : Nat)), ("n", Value.int n), ("k", Value.int K),
      ("m", Value.int m)]
    simp -implicitDefEqProofs only [SliceConsRaise.Code.«slice_wi_raise», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("k", Value.int K), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    have hkl : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := scrMs) (k := kk + 3) (n := n) (c := c) (st := S0) scrMs_free
      (scrMs_nodef _ (by simp))
    erw [htimes]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hsl, hf2, hr2, hm2, ha2, -⟩ := enumr_each_slice_enumr (ms := scrMs) (k := kk + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) (n := K) scrMs_free (scrMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hsl]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [bindO_ok, lit_run h1]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "with_index") = "Enumerator#with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp -implicitDefEqProofs only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevChainS H2 (.times n) (timesVals n) 0 n0 :=
      ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hin := revChainS_each_slice_stopsE (k := kk) (n := K) scrMs_free (scrMs_nodef _ (by simp)) (scrMs_nodef _ (by simp))
      hsrc hK hK' (by simpa using hfuel) (by simpa using hmode)
    have hb := enumr_slice_enumr_chunkStopsE (k := kk) (scrMs_nodef _ (by simp)) (fun h => h) hf2 hr2 hm2 ha2 hin
    let J : Nat → St → Prop := fun i s => i ≤ M ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ M < S ∧
      s.out = st.out ∧ s.frames = Et M :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := enumr_with_index_stopsE (W := fun _ => False) (k := kk) (Pa := fun _ => True) (o := 1)
      (scrMs_nodef _ (by simp)) hb
      (fun j hj => hfitL _ (by omega) (by have := hSL; simp [S, L] at hj this; omega))
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q trivial (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiM, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiS : i < S := by simpa [S, L] using hil
        let Ex : Env := ((Et i).set "s" (.ref "Array" q)).set "i" (.int (1 + i))
        have hbind : bindParams (Et i) ["s", "i"] (yieldArgs ["s", "i"] [Value.ref "Array" q, .int (1 + i)] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (1 + i) := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (min L (i * K) : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hgt : 1 + (i : Int) > m
        · -- 添字が m を越えた: IndexError で抜ける
          have hiM' : i = M := by omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s", "i"] Ex :: st.frames = Et M :: st.frames
          rw [← hiM']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiM' : i + 1 ≤ M := by omega
          have hlen : (sliceAt (revIter 0 (timesVals n)) K i).length = min K (L - i * K) := by
            rw [sliceAt_length_min]; simp [L]
          have hsum := slice_sum_step L K i
          have hfs : Fits c.mode (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)) :=
            hfitL _ (by omega) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array]
          simp -implicitDefEqProofs only [arraySendO, hq, hlen, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiM', ho, ?_⟩
          show restoreVars (Et i) ["s", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          have hsum' : ((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int) = ((min L ((i + 1) * K) : Nat) : Int) := by
            rw [← hsum]; push_cast; rfl
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hsum'])
    simp -implicitDefEqProofs only [timesVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSM, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hMS, ho, hfr⟩
    · -- 区切りを回し切った: t は min L (S * K) = L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      have h1 : min L (S * K) = min L (M * K) := by
        have e1 : L ≤ S * K := le_sliceLen_mul L hK
        have e2 : S * K ≤ M * K := Nat.mul_le_mul_right K (by simpa [S] using hSM)
        rw [Nat.min_eq_left e1, Nat.min_eq_left (Nat.le_trans e1 e2)]
      simp [rescueO, bindO, Et, Env.lookup, List.lookup]
      exact ⟨by exact_mod_cast h1, rfl⟩
    · -- m.toNat + 1 個目の区切りで IndexError: t は min L (M * K)
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et M, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceConsRaise.«slice_wi_raise») rfl rfl hb, ho⟩

/-!
### `reverse_each` で包んだ Range の Enumerator を `each_slice` で区切り、ブロックが例外で抜ける

`rev_slice_raise(lo, hi, k, m)` は `(lo..hi).each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; c += 1; t += s.length }`
を `rescue IndexError` で囲む。`each_slice` の一般形 `revChainS_each_slice_stopsE` を一番内側が Range の `RevChainS`（`m = 1`）で使う。
`i` 回目（0 から）のブロックは、Range を後ろから並べた列の `i` 番目の区切りを受け、`i ≥ m` なら IndexError で抜ける。
-/

/-- **`rev_slice_raise` の仕様**: Range `lo..hi` の要素の数を `L` とすると、`rev_slice_raise(lo, hi, k, m)` は `min L (m.toNat * k)` を
返す（要素を後ろから `k` 個ずつに区切り、最初の `m` 個の区切りの長さを足す）。出力は変えない。前提は、`0 < k < 2^62`、要素の数が
繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem rev_slice_raise_call (kk : Nat) (lo hi k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : rangeLen lo hi false < c.fuel) (hmode : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table scrMs (kk + 6) "rev_slice_raise" [.int lo, .int hi, .int k, .int m] c st =
      (.ok (.int (min (rangeLen lo hi false) (m.toNat * k.toNat) : Nat)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := rangeLen lo hi false
  let M := m.toNat
  let S := sliceLen L K
  have hSL : S ≤ L := sliceLen_le hK
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table scrMs (kk + 5)) SliceConsRaise.«rev_slice_raise».body c
        { st with env := ["lo", "hi", "k", "m"].zip [Value.int lo, .int hi, .int K, .int m] } =
        (.ok (.int (min L (M * K) : Nat)), S2) ∧ S2.out = st.out := by
    rw [SliceConsRaise.Code.«rev_slice_raise_eq»]
    let Et : Nat → Env := fun j => [("c", .int (j : Nat)), ("t", .int (min L (j * K) : Nat)), ("lo", Value.int lo),
      ("hi", Value.int hi), ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [SliceConsRaise.Code.«rev_slice_raise», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set (Env.set ([("lo", Value.int lo), ("hi", Value.int hi), ("k", Value.int K), ("m", Value.int m)] : Env)
        "t" (Value.int 0)) "c" (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hlo : (Et 0).lookup "lo" = .int lo := by simp [Et, Env.lookup, List.lookup]
    have hhi : (Et 0).lookup "hi" = .int hi := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hlo, hhi, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := scrMs) (k := kk + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := S0) scrMs_free (scrMs_nodef _ (by simp))
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := scrMs) (k := kk + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) scrMs_free (scrMs_nodef _ (by simp))
    erw [hrev]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_slice") = "Enumerator#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp -implicitDefEqProofs only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChainS H2 (.range lo hi false) (rangeVals lo hi false) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hsl := revChainS_each_slice_stopsE (k := kk) (n := K) scrMs_free (scrMs_nodef _ (by simp))
      (scrMs_nodef _ (by simp)) hchain hK hK' (by simpa using hfuel) (by simpa using hmode)
    let J : Nat → St → Prop := fun i s => i ≤ M ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ M < S ∧
      s.out = st.out ∧ s.frames = Et M :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hsl Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiM, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiS : i < S := by simpa [S, L] using hil
        let Ex : Env := (Et i).set "s" (.ref "Array" q)
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlc : Ex.lookup "c" = .int (i : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (min L (i * K) : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hge : ((i : Nat) : Int) ≥ m
        · -- 区切りの数が m に届いた: IndexError で抜ける
          have hiM' : i = M := by omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s"] Ex :: st.frames = Et M :: st.frames
          rw [← hiM']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiM' : i + 1 ≤ M := by omega
          have hlen : (sliceAt (revIter 1 (rangeVals lo hi false)) K i).length = min K (L - i * K) := by
            rw [sliceAt_length_min]; simp [L]
          have hsum := slice_sum_step L K i
          have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
          have hfc : Fits c.mode (((i : Nat) : Int) + 1) := hfitL _ (by omega) (by omega)
          have hfs : Fits c.mode (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)) :=
            hfitL _ (by omega) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array, arraySendO, hq, hlen]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, var_run]
          have hlc' : (Ex.set "t" (.int (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)))).lookup "c" =
              .int (i : Nat) := by
            simp [Ex, Et, Env.set, Env.lookup, List.lookup]
          simp -implicitDefEqProofs only [hlc', lit_run h1, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfc]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiM', ho, ?_⟩
          have hsum' : ((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int) = ((min L ((i + 1) * K) : Nat) : Int) := by
            rw [← hsum]; push_cast; rfl
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hsum'])
    simp -implicitDefEqProofs only [rangeVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hSM, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hMS, ho, hfr⟩
    · -- 区切りを回し切った: t は min L (S * K) = L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      have h1 : min L (S * K) = min L (M * K) := by
        have e1 : L ≤ S * K := le_sliceLen_mul L hK
        have e2 : S * K ≤ M * K := Nat.mul_le_mul_right K (by simpa [S] using hSM)
        rw [Nat.min_eq_left e1, Nat.min_eq_left (Nat.le_trans e1 e2)]
      simp [rescueO, bindO, Et, Env.lookup, List.lookup]
      exact ⟨by exact_mod_cast h1, rfl, rfl⟩
    · -- m.toNat + 1 個目の区切りで IndexError: t は min L (M * K)
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et M, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceConsRaise.«rev_slice_raise») rfl rfl hb, ho⟩

/-!
### `reverse_each` で包んだ `n.times` の Enumerator を `each_cons(2)` で回し、ブロックが例外で抜ける

`rev_cons_raise(n, m)` は `n.times.reverse_each.each_cons(2) { |w| raise IndexError if w[1] < m; t += w[0] * w[1] }` を
`rescue IndexError` で囲む。`each_cons` の一般形 `revChainS_each_cons_stopsE` を一番内側が `n.times` の `RevChainS`（`m = 1`）で使う。
`j` 回目（0 から）のブロックは窓 `[L - 1 - j, L - 2 - j]`（`L = n.toNat`）を受け、`L - 2 - j < m` なら IndexError で抜ける。
-/

/-- `Σ_{j < i} (L - 1 - j) * (L - 2 - j)`。 -/
def consSumTo (L : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => consSumTo L i + ((L - 1 - i : Nat) : Int) * ((L - 2 - i : Nat) : Int)

theorem drop_take_two {l : List Value} {j : Nat} (h : j + 1 < l.length) : (l.drop j).take 2 = [l[j], l[j + 1]] := by
  have h1 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : l.drop (j + 1) = l[j + 1] :: l.drop (j + 2) := List.drop_eq_getElem_cons h
  rw [h1, h2]; rfl

/-- **`rev_cons_raise` の仕様**: `L = n.toNat` とすると、`rev_cons_raise(n, m)` は、`L - 1, L - 2, …, 0` の隣り合う2つの積を、
後ろの値が `m` より小さくなる手前まで（最大 `L - 1` 個）足した和 `consSumTo L (min (L - 1) (L - 1 - m).toNat)` を返す。出力は変えない。
前提は、`n` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem rev_cons_raise_call (kk : Nat) (n m : Int) (c : Ctx) (st : St)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j, j + 1 < n.toNat →
      Fits c.mode (((n.toNat - 1 - j : Nat) : Int) * ((n.toNat - 2 - j : Nat) : Int)) ∧ Fits c.mode (consSumTo n.toNat (j + 1))) :
    ∃ st', table scrMs (kk + 6) "rev_cons_raise" [.int n, .int m] c st =
      (.ok (.int (consSumTo n.toNat (min (n.toNat - 1) ((n.toNat : Int) - 1 - m).toNat))), st') ∧ st'.out = st.out := by
  let L := n.toNat
  let Jm := min (L - 1) ((L : Int) - 1 - m).toNat
  have hb : ∃ S2, denote (table scrMs (kk + 5)) SliceConsRaise.«rev_cons_raise».body c
        { st with env := ["n", "m"].zip [Value.int n, .int m] } =
        (.ok (.int (consSumTo L Jm)), S2) ∧ S2.out = st.out := by
    rw [SliceConsRaise.Code.«rev_cons_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (consSumTo L j)), ("n", Value.int n), ("m", Value.int m)]
    simp -implicitDefEqProofs only [SliceConsRaise.Code.«rev_cons_raise», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, consSumTo]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := scrMs) (k := kk + 3) (n := n) (c := c) (st := S0) scrMs_free
      (scrMs_nodef _ (by simp))
    erw [htimes]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := scrMs) (k := kk + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) scrMs_free (scrMs_nodef _ (by simp))
    erw [hrev]
    have h2 : Fits c.mode 2 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [bindO_ok, lit_run h2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_cons") = "Enumerator#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp -implicitDefEqProofs only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain : RevChainS H2 (.times n) (timesVals n) 1 d :=
      ⟨fs2, n0, by simp [d, H1, n0], hf2, hr2, hm2, fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hcs := revChainS_each_cons_stopsE (k := kk) (n := 2) scrMs_free (scrMs_nodef _ (by simp))
      (scrMs_nodef _ (by simp)) hchain (by decide) (by decide) (by simpa using hfuel) (by simpa using hmode)
    let J : Nat → St → Prop := fun i s => i ≤ Jm ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ Jm < L - 1 ∧
      s.out = st.out ∧ s.frames = Et Jm :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hcs Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiJ, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiL : i + 1 < L := by have := hil; simp -implicitDefEqProofs only [timesVals_length] at this; omega
        have hwin : ((revIter 1 (timesVals n)).drop i).take 2 = [.int ((L - 1 - i : Nat) : Int), .int ((L - 2 - i : Nat) : Int)] := by
          rw [drop_take_two (by simp -implicitDefEqProofs only [revIter_length, timesVals_length]; exact hiL), TimesStops.revIter_one_times, TimesStops.revIter_one_times]
          simp -implicitDefEqProofs only [L]; congr 3; omega
        rw [hwin] at hq
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (consSumTo L i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have h0 : Fits c.mode 0 := fits_zero' c.mode
        have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        have hi0 : arraySendO c.mode q "[]" [.int 0] { s with env := Ex, frames := st.frames } =
            (.ok (.int ((L - 1 - i : Nat) : Int)), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hq]; rfl
        have hi1 : arraySendO c.mode q "[]" [.int 1] { s with env := Ex, frames := st.frames } =
            (.ok (.int ((L - 2 - i : Nat) : Int)), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hq]; rfl
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlw, hlm, lit_run h0, lit_run h1, dispatch_array]
        erw [hi1]
        simp -implicitDefEqProofs only [bindO_ok, var_run, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hlt' : ((L - 2 - i : Nat) : Int) < m
        · -- 後ろの値が m より小さい: IndexError で抜ける
          have hiJ' : i = Jm := by simp -implicitDefEqProofs only [Jm]; omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hlt', Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by simp -implicitDefEqProofs only [Jm] at hiJ' ⊢; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w"] Ex :: st.frames = Et Jm :: st.frames
          rw [← hiJ']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiJ' : i + 1 ≤ Jm := by simp -implicitDefEqProofs only [Jm] at hiJ ⊢; omega
          obtain ⟨hfm, hfs⟩ := hfit i hiL
          simp -implicitDefEqProofs only [decide_eq_false hlt', Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, lit_run h0, lit_run h1, dispatch_array]
          erw [hi0]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlw, dispatch_array]
          erw [hi1]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiJ', ho, ?_⟩
          show restoreVars (Et i) ["w"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, consSumTo]
          rfl)
    simp -implicitDefEqProofs only [timesVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLJ, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hJL, ho, hfr⟩
    · -- 窓を回し切った
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hJ : n.toNat + 1 - 2 = Jm := by simp -implicitDefEqProofs only [Jm, L] at hLJ ⊢; omega
      refine ⟨{ s' with env := Et (n.toNat + 1 - 2), frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, hJ]
    · -- 後ろの値が m より小さくなる窓で IndexError
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et Jm, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceConsRaise.«rev_cons_raise») rfl rfl hb, ho⟩

end SpinelSem.Specs.SliceConsRaise
