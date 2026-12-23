import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayRevDeep
import SpinelSem.Specs.SliceConsRaise

/-!
# tests/programs/array_rev_deep.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayRevDeep.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayRevDeep.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayRevDeep.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayRevDeep

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_rev_deep.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayRevDeep.program =
      { stdout := "4\n3\n0\n0\n18\n20\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 配列の `each` を `reverse_each` で2段・3段重ねた Enumerator を `each_slice`・`each_cons` で回し、ブロックが例外で抜ける

`arr_rev2_slice_raise(a, k, m)` は `a.each.reverse_each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; ... }`、
`arr_rev3_cons_raise(a, m)` は `a.each.reverse_each.reverse_each.reverse_each.each_cons(2) { |w| raise IndexError if c >= m; ... }` を
`rescue IndexError` で囲む。`arr_each_enumr`・`enumr_reverse_each_enumr` で Enumerator を作り、`revChainS_each_slice_stopsE`・
`revChainS_each_cons_stopsE` を一番内側が配列の `RevChainS`（`m = 2`・`m = 3`）で使う。`reverse_each` のそれぞれの段が値を集める
配列と、`each_slice`・`each_cons` が作る配列と、もとの配列 `a` が重ならないことは、`RevChainS` の作りと
`revChainS_chunkStopsEM` が言う。3段重ねると `a` の要素を逆順に回す。
-/

/-- array_rev_deep.rb のメソッド表。 -/
def ardMs : Methods := [ArrayRevDeep.«arr_rev2_slice_raise», ArrayRevDeep.«arr_rev3_cons_raise»]

theorem ardMs_free : EnumrFree ardMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ardMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_slice&", "Enumerator#each_cons&", "Enumerator#reverse_each&", "Enumerator#reverse_each"]) :
    NoDef ardMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`arr_rev2_slice_raise` の仕様**: 番地 `p` の配列の要素の列が `ys`（長さ `L`）なら、`arr_rev2_slice_raise(a, k, m)` は
`min L (m.toNat * k)` を返す（要素を前から `k` 個ずつに区切り、最初の `m` 個の区切りの長さを足す）。出力は変えない。前提は、
`0 < k < 2^62`、要素の数が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem arr_rev2_slice_raise_call (kk p : Nat) (ys : List Value) (k m : Int) (c : Ctx) (st : St)
    (hp : arrGet st.heap p = some ys) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : ys.length < c.fuel) (hmode : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table ardMs (kk + 8) "arr_rev2_slice_raise" [.ref "Array" p, .int k, .int m] c st =
      (.ok (.int (min ys.length (m.toNat * k.toNat) : Nat)), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  let L := ys.length
  let M := m.toNat
  let S := sliceLen L K
  have hSL : S ≤ L := sliceLen_le hK
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table ardMs (kk + 7)) ArrayRevDeep.«arr_rev2_slice_raise».body c
        { st with env := ["a", "k", "m"].zip [Value.ref "Array" p, .int K, .int m] } =
        (.ok (.int (min L (M * K) : Nat)), S2) ∧ S2.out = st.out := by
    rw [ArrayRevDeep.Code.«arr_rev2_slice_raise_eq»]
    let Et : Nat → Env := fun j => [("c", .int (j : Nat)), ("t", .int (min L (j * K) : Nat)), ("a", Value.ref "Array" p),
      ("k", Value.int K), ("m", Value.int m)]
    simp -implicitDefEqProofs only [ArrayRevDeep.Code.«arr_rev2_slice_raise», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set (Env.set ([("a", Value.ref "Array" p), ("k", Value.int K), ("m", Value.int m)] : Env)
        "t" (Value.int 0)) "c" (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have ha : (Et 0).lookup "a" = .ref "Array" p := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, ha, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := ardMs) (k := kk + 5) (b := p) (c := c) (st := S0) ardMs_free
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := ardMs) (k := kk + 5) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) ardMs_free (ardMs_nodef _ (by simp))
    erw [hrev]
    simp -implicitDefEqProofs only [bindO_ok]
    let d1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp -implicitDefEqProofs only [show List.length H1 = d1 from rfl, hH2]
    obtain ⟨fs3, hrev2, hf3, hr3, hm3, -⟩ := enumr_reverse_each_enumr (ms := ardMs) (k := kk + 5) (b := d1) (c := c)
      (st := { S0 with heap := H2 }) ardMs_free (ardMs_nodef _ (by simp))
    erw [hrev2]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_slice") = "Enumerator#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp -implicitDefEqProofs only [show List.length H2 = d from rfl, hH3]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain1 : RevChainS H2 (.arr p) ys 1 d1 :=
      ⟨fs2, n0, by simp [d1, H1, n0], hf2, hr2, hm2, fsA, arrGet_lt hp, fieldsGet_append_list hfA _, hrA, hmA,
        arrGet_append_list (arrGet_append_list hp _) _⟩
    have hchain : RevChainS H3 (.arr p) ys 2 d :=
      ⟨fs3, d1, by simp [d, d1, H2], hf3, hr3, hm3, hchain1.append _⟩
    have hsl := revChainS_each_slice_stopsE (k := kk) (n := K) ardMs_free (ardMs_nodef _ (by simp))
      (ardMs_nodef _ (by simp)) hchain hK hK' hfuel hmode
    let J : Nat → St → Prop := fun i s => i ≤ M ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ M < S ∧
      s.out = st.out ∧ s.frames = Et M :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hsl Y { env := Et 0, out := st.out, heap := H3, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiM, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiS : i < S := by simpa [S, L] using hil
        let Ex : Env := (Et i).set "s" (.ref "Array" q)
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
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
          have hlen : (sliceAt (revIter 2 ys) K i).length = min K (L - i * K) := by
            rw [Specs.SliceConsRaise.sliceAt_length_min]; simp [L]
          have hsum := Specs.SliceConsRaise.slice_sum_step L K i
          have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
          have hfc : Fits c.mode (((i : Nat) : Int) + 1) := hfitL _ (by omega) (by omega)
          have hfs : Fits c.mode (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)) :=
            hfitL _ (by omega) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hls, dispatch_array, arraySendO, hq, hlen]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
          have hlc' : (Ex.set "t" (.int (((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int)))).lookup "c" =
              .int (i : Nat) := by
            simp [Ex, Et, Env.set, Env.lookup, List.lookup]
          simp -implicitDefEqProofs only [hlc', lit_run h1, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfc]
          simp -implicitDefEqProofs only [liftE, bindO_ok, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiM', ho, ?_⟩
          have hsum' : ((min L (i * K) : Nat) : Int) + ((min K (L - i * K) : Nat) : Int) = ((min L ((i + 1) * K) : Nat) : Int) := by
            rw [← hsum]; push_cast; rfl
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, hsum'])
    rcases hcase with ⟨v', rfl, -, -, hSM, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hMS, ho, hfr⟩
    · -- 区切りを回し切った: t は min L (S * K) = L
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Et S, frames := st.frames }, ?_, ho⟩
      have h1 : min L (S * K) = min L (M * K) := by
        have e1 : L ≤ S * K := le_sliceLen_mul L hK
        have e2 : S * K ≤ M * K := Nat.mul_le_mul_right K (by simpa [S] using hSM)
        rw [Nat.min_eq_left e1, Nat.min_eq_left (Nat.le_trans e1 e2)]
      simp [rescueO, bindO, Et, Env.lookup, List.lookup]
      exact ⟨by exact_mod_cast h1, rfl, rfl⟩
    · -- m.toNat + 1 個目の区切りで IndexError: t は min L (M * K)
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H3, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et M, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrayRevDeep.«arr_rev2_slice_raise») rfl rfl hb, ho⟩

/-- `rs` の隣り合う2つの積の、先頭から `j` 個の和 `Σ_{i < j} rs[i] * rs[i + 1]`。 -/
def pairSum (rs : List Int) : Nat → Int
  | 0 => 0
  | j + 1 => pairSum rs j + rs.getD j 0 * rs.getD (j + 1) 0

/-- **`arr_rev3_cons_raise` の仕様**: 番地 `p` の配列が整数の列 `zs`（長さ `L`）なら、`arr_rev3_cons_raise(a, m)` は、逆順の列
`zs.reverse` の隣り合う2つの積を、先頭から `min (L - 1) m.toNat` 個足した和を返す。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、積と途中の和が整数のモードに収まること。 -/
theorem arr_rev3_cons_raise_call (kk p : Nat) (zs : List Int) (m : Int) (c : Ctx) (st : St)
    (hp : arrGet st.heap p = some (zs.map .int))
    (hfuel : zs.length < c.fuel) (hmode : c.mode = .cruby ∨ zs.length < 9223372036854775807)
    (hfit : ∀ j, j + 1 < zs.length →
      Fits c.mode (zs.reverse.getD j 0 * zs.reverse.getD (j + 1) 0) ∧ Fits c.mode (pairSum zs.reverse (j + 1))) :
    ∃ st', table ardMs (kk + 10) "arr_rev3_cons_raise" [.ref "Array" p, .int m] c st =
      (.ok (.int (pairSum zs.reverse (min (zs.length - 1) m.toNat))), st') ∧ st'.out = st.out := by
  let rs := zs.reverse
  let L := zs.length
  let Jm := min (L - 1) m.toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L + 1 → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table ardMs (kk + 9)) ArrayRevDeep.«arr_rev3_cons_raise».body c
        { st with env := ["a", "m"].zip [Value.ref "Array" p, .int m] } =
        (.ok (.int (pairSum rs Jm)), S2) ∧ S2.out = st.out := by
    rw [ArrayRevDeep.Code.«arr_rev3_cons_raise_eq»]
    let Et : Nat → Env := fun j => [("c", .int (j : Nat)), ("t", .int (pairSum rs j)), ("a", Value.ref "Array" p),
      ("m", Value.int m)]
    simp -implicitDefEqProofs only [ArrayRevDeep.Code.«arr_rev3_cons_raise», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set (Env.set ([("a", Value.ref "Array" p), ("m", Value.int m)] : Env) "t" (Value.int 0)) "c"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set, pairSum]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have ha : (Et 0).lookup "a" = .ref "Array" p := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [rescueM, RubyM.bind_run, var_run, ha, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := ardMs) (k := kk + 7) (b := p) (c := c) (st := S0) ardMs_free
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hrev, hf2, hr2, hm2, -⟩ := enumr_reverse_each_enumr (ms := ardMs) (k := kk + 7) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) ardMs_free (ardMs_nodef _ (by simp))
    erw [hrev]
    simp -implicitDefEqProofs only [bindO_ok]
    let d1 := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp -implicitDefEqProofs only [show List.length H1 = d1 from rfl, hH2]
    obtain ⟨fs3, hrev2, hf3, hr3, hm3, -⟩ := enumr_reverse_each_enumr (ms := ardMs) (k := kk + 7) (b := d1) (c := c)
      (st := { S0 with heap := H2 }) ardMs_free (ardMs_nodef _ (by simp))
    erw [hrev2]
    simp -implicitDefEqProofs only [bindO_ok]
    let d2 := H2.length
    let H3 : Heap := H2 ++ [.fields fs3]
    have hH3 : H2 ++ [HeapObj.fields fs3] = H3 := rfl
    simp -implicitDefEqProofs only [show List.length H2 = d2 from rfl, hH3]
    obtain ⟨fs4, hrev3, hf4, hr4, hm4, -⟩ := enumr_reverse_each_enumr (ms := ardMs) (k := kk + 7) (b := d2) (c := c)
      (st := { S0 with heap := H3 }) ardMs_free (ardMs_nodef _ (by simp))
    erw [hrev3]
    have h2 : Fits c.mode 2 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp -implicitDefEqProofs only [bindO_ok, lit_run h2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_cons") = "Enumerator#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H3.length
    let H4 : Heap := H3 ++ [.fields fs4]
    have hH4 : H3 ++ [HeapObj.fields fs4] = H4 := rfl
    simp -implicitDefEqProofs only [show List.length H3 = d from rfl, hH4]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hchain1 : RevChainS H2 (.arr p) (zs.map .int) 1 d1 :=
      ⟨fs2, n0, by simp [d1, H1, n0], hf2, hr2, hm2, fsA, arrGet_lt hp, fieldsGet_append_list hfA _, hrA, hmA,
        arrGet_append_list (arrGet_append_list hp _) _⟩
    have hchain2 : RevChainS H3 (.arr p) (zs.map .int) 2 d2 :=
      ⟨fs3, d1, by simp [d2, d1, H2], hf3, hr3, hm3, hchain1.append _⟩
    have hchain : RevChainS H4 (.arr p) (zs.map .int) 3 d :=
      ⟨fs4, d2, by simp [d, d2, H3], hf4, hr4, hm4, hchain2.append _⟩
    have hcs := revChainS_each_cons_stopsE (k := kk) (n := 2) ardMs_free (ardMs_nodef _ (by simp))
      (ardMs_nodef _ (by simp)) hchain (by decide) (by decide) (by simpa using hfuel) (by simpa using hmode)
    have hrev3l : revIter 3 (zs.map Value.int) = rs.map Value.int := by simp [revIter, rs, List.map_reverse]
    let J : Nat → St → Prop := fun i s => i ≤ Jm ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ Jm < L - 1 ∧
      s.out = st.out ∧ s.frames = Et Jm :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hcs Y { env := Et 0, out := st.out, heap := H4, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiJ, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiL : i + 1 < L := by have := hil; simp -implicitDefEqProofs only [List.length_map] at this; omega
        have hwin : ((revIter 3 (zs.map Value.int)).drop i).take 2 =
            [.int (rs.getD i 0), .int (rs.getD (i + 1) 0)] := by
          rw [hrev3l, Specs.SliceConsRaise.drop_take_two (by simp [rs]; exact hiL)]
          simp -implicitDefEqProofs only [List.getElem_map, List.cons.injEq, Value.int.injEq, and_true]
          constructor <;> rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rs]; omega)] <;> rfl
        rw [hwin] at hq
        let Ex : Env := (Et i).set "w" (.ref "Array" q)
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup]
        have hlc : Ex.lookup "c" = .int (i : Nat) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (pairSum rs i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have h0 : Fits c.mode 0 := fits_zero' c.mode
        have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        have hi0 : arraySendO c.mode q "[]" [.int 0] { s with env := Ex, frames := st.frames } =
            (.ok (.int (rs.getD i 0)), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hq]; rfl
        have hi1 : arraySendO c.mode q "[]" [.int 1] { s with env := Ex, frames := st.frames } =
            (.ok (.int (rs.getD (i + 1) 0)), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hq]; rfl
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hge : ((i : Nat) : Int) ≥ m
        · -- 窓の数が m に届いた: IndexError で抜ける
          have hiJ' : i = Jm := by simp -implicitDefEqProofs only [Jm] at hiJ ⊢; omega
          right; right
          simp -implicitDefEqProofs only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by simp -implicitDefEqProofs only [Jm] at hiJ' ⊢; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w"] Ex :: st.frames = Et Jm :: st.frames
          rw [← hiJ']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiJ' : i + 1 ≤ Jm := by simp -implicitDefEqProofs only [Jm] at hiJ ⊢; omega
          obtain ⟨hfm, hfs⟩ := hfit i hiL
          have hfc : Fits c.mode (((i : Nat) : Int) + 1) := hfitL _ (by omega) (by omega)
          simp -implicitDefEqProofs only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, lit_run h0, lit_run h1, dispatch_array]
          erw [hi0]
          simp -implicitDefEqProofs only [bindO_ok, hlw, dispatch_array]
          erw [hi1]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfm]
          simp -implicitDefEqProofs only [liftE, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
          have hlc' : (Ex.set "t" (.int (pairSum zs.reverse i + zs.reverse.getD i 0 * zs.reverse.getD (i + 1) 0))).lookup "c" = .int (i : Nat) := by
            simp [Ex, Et, Env.set, Env.lookup, List.lookup]
          simp -implicitDefEqProofs only [hlc']
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfc]
          simp -implicitDefEqProofs only [liftE, bindO_ok, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiJ', ho, ?_⟩
          show restoreVars (Et i) ["w"] _ :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, pairSum, rs])
    simp -implicitDefEqProofs only [List.length_map] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLJ, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hJL, ho, hfr⟩
    · -- 窓を回し切った
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      have hJ : zs.length + 1 - 2 = Jm := by simp -implicitDefEqProofs only [Jm, L] at hLJ ⊢; omega
      refine ⟨{ s' with env := Et (zs.length + 1 - 2), frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, hJ]
    · -- m.toNat + 1 個目の窓で IndexError
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H4, st.frames⟩) hrun
      erw [hcb]
      simp -implicitDefEqProofs only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      refine ⟨{ s' with env := Et Jm, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ArrayRevDeep.«arr_rev3_cons_raise») rfl rfl hb, ho⟩

end SpinelSem.Specs.ArrayRevDeep
