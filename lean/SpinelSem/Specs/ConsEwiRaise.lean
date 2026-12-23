import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ConsEwiRaise
import SpinelSem.Specs.SliceConsRaise

/-!
# tests/programs/cons_ewi_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ConsEwiRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`ConsEwiRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ConsEwiRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ConsEwiRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/cons_ewi_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ConsEwiRaise.program =
      { stdout := "3\n10\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### `each_cons` の窓を `each_with_index` で回し、ブロックが例外で抜ける

`cons_ewi_raise(n, k, m)` は `n.times.each_cons(k).each_with_index { |w, i| raise IndexError if i >= m; t += w[0] }` を
`rescue IndexError` で囲む。`n.times.each_cons(k)` の Enumerator の `%each_pack`（`revChainS_each_cons_stopsE` を
`enumr_cons_enumr_chunkStopsE` で Enumerator にしたもの）を、`each_with_index` の一般の仕様 `enumr_each_with_index_stopsE` に渡す。
`i` 回目（0 から）のブロックは窓 `[i, i + 1, …, i + k - 1]` と添字 `i` を受け、`i ≥ m` なら IndexError で抜ける。
-/

/-- cons_ewi_raise.rb のメソッド表。 -/
def ceMs : Methods := [ConsEwiRaise.«cons_ewi_raise»]

theorem ceMs_free : EnumrFree ceMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ceMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#each_cons&", "Enumerator#reverse_each&", "Enumerator#each_with_index&", "Enumerator#%each_pack&",
      "Enumerator#each_cons", "Integer#times"]) :
    NoDef ceMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `0 + 1 + … + (j - 1)`。 -/
def idxSum : Nat → Int
  | 0 => 0
  | j + 1 => idxSum j + ((j : Nat) : Int)

/-- 長さ `k`（`0 < k`）の窓の先頭は、列の `i` 番目。 -/
theorem window_head {l : List Value} {i k : Nat} (hk : 0 < k) (hi : i < l.length) :
    arrIndex ((l.drop i).take k) 0 = l[i] := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h0 : 0 < min (k + 1) (l.length - i) := by omega
  simp [arrIndex, normIndex, h0]

/-- **`cons_ewi_raise` の仕様**: `L = n.toNat` とすると、`cons_ewi_raise(n, k, m)` は、窓の数 `L + 1 - k` と `m` の小さいほうを `j` として
`0 + 1 + … + (j - 1)`（窓の先頭の値の和）を返す。出力は変えない。前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`n` が繰り返しの
上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）、途中の和が整数のモードに収まること。 -/
theorem cons_ewi_raise_call (kk : Nat) (n k m : Int) (c : Ctx) (st : St) (hk : 0 < k) (hk' : k < 2 ^ 62)
    (hfuel : n.toNat < c.fuel) (hmode : c.mode = .cruby ∨ n.toNat < 9223372036854775807)
    (hfit : ∀ j, j < n.toNat → Fits c.mode (idxSum (j + 1))) :
    ∃ st', table ceMs (kk + 6) "cons_ewi_raise" [.int n, .int k, .int m] c st =
      (.ok (.int (idxSum (min (n.toNat + 1 - k.toNat) m.toNat))), st') ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let L := n.toNat
  let M := m.toNat
  let N := L + 1 - K
  have hb : ∃ S2, denote (table ceMs (kk + 5)) ConsEwiRaise.«cons_ewi_raise».body c
        { st with env := ["n", "k", "m"].zip [Value.int n, .int K, .int m] } =
        (.ok (.int (idxSum (min N M))), S2) ∧ S2.out = st.out := by
    rw [ConsEwiRaise.Code.«cons_ewi_raise_eq»]
    let Et : Nat → Env := fun j => [("t", .int (idxSum j)), ("n", Value.int n), ("k", Value.int K),
      ("m", Value.int m)]
    simp only [ConsEwiRaise.Code.«cons_ewi_raise», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("n", Value.int n), ("k", Value.int K), ("m", Value.int m)] : Env) "t" (Value.int 0) = Et 0 := by
      simp [Et, Env.set, idxSum]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    let S0 : St := { st with env := Et 0 }
    have hn : (Et 0).lookup "n" = .int n := by simp [Et, Env.lookup, List.lookup]
    simp only [rescueM, RubyM.bind_run, var_run, hn, bindO_ok]
    obtain ⟨fs1, htimes, hA⟩ := times_enumr (ms := ceMs) (k := kk + 3) (n := n) (c := c) (st := S0) ceMs_free
      (ceMs_nodef _ (by simp))
    erw [htimes]
    simp only [bindO_ok]
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hcs, hf2, hr2, hm2, ha2, -⟩ := enumr_each_cons_enumr (ms := ceMs) (k := kk + 3) (b := n0) (c := c)
      (st := { S0 with heap := H1 }) (n := K) ceMs_free (ceMs_nodef _ (by simp)) (by omega) (by omega)
    erw [hcs]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let d := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hH2 : H1 ++ [HeapObj.fields fs2] = H2 := rfl
    simp only [show List.length H1 = d from rfl, hH2]
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hsrc : RevChainS H2 (.times n) (timesVals n) 0 n0 :=
      ⟨fsA, fieldsGet_append_list hfA _, hrA, hmA, rfl⟩
    have hin := revChainS_each_cons_stopsE (k := kk) (n := K) ceMs_free (ceMs_nodef _ (by simp)) (ceMs_nodef _ (by simp))
      hsrc hK hK' (by simpa using hfuel) (by simpa using hmode)
    have hb := enumr_cons_enumr_chunkStopsE (k := kk) (ceMs_nodef _ (by simp)) (fun h => h) hf2 hr2 hm2 ha2 hin
    let J : Nat → St → Prop := fun i s => i ≤ M ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => (∃ rv, e = .exc "IndexError" "IndexError" rv) ∧ M < N ∧
      s.out = st.out ∧ s.frames = Et M :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := enumr_each_with_index_stopsE (W := fun _ => False) (k := kk) (Pa := fun _ => True)
      (ceMs_nodef _ (by simp)) hb
      (hmode.imp id (fun h => by simp only [timesVals_length]; omega))
      Y { env := Et 0, out := st.out, heap := H2, frames := Et 0 :: st.frames } J Q trivial (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiM, ho, hfr⟩ _ hR
        obtain ⟨q, rfl, hq⟩ := hR
        have hiN : i < N := by simpa [N, L] using hil
        have hiL : i < (revIter 0 (timesVals n)).length := by simp only [revIter, timesVals_length]; omega
        have hw0 : arrIndex (((revIter 0 (timesVals n)).drop i).take K) 0 = .int ((i : Nat) : Int) := by
          rw [window_head hK hiL]; simp [revIter]
        let Ex : Env := ((Et i).set "w" (.ref "Array" q)).set "i" (.int i)
        have hbind : bindParams (Et i) ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" q, .int i] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]
        have hlw : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int i := by simp [Ex, Et, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlt : Ex.lookup "t" = .int (idxSum i) := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hi0 : arraySendO c.mode q "[]" [.int 0] { s with env := Ex, frames := st.frames } =
            (.ok (.int ((i : Nat) : Int)), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hq, hw0]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hli, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : ((i : Nat) : Int) ≥ m
        · -- 添字が m に届いた: IndexError で抜ける
          have hiM' : i = M := by omega
          right; right
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok,
            strLit_run (show isAscii "IndexError" = true by decide), raiseCM_str, bindO_error, excO_error, excFix_exc,
            retToO, handleO]
          refine ⟨_, _, _, _, rfl, fun E => ⟨⟨_, rfl⟩, by omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w", "i"] Ex :: st.frames = Et M :: st.frames
          rw [← hiM']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiM' : i + 1 ≤ M := by omega
          have hfs : Fits c.mode (idxSum i + ((i : Nat) : Int)) := hfit i (by omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlt, hlw, lit_run (fits_zero' c.mode), dispatch_array]
          erw [hi0]
          simp only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiM', ho, ?_⟩
          show restoreVars (Et i) ["w", "i"] (Ex.set "t" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup, idxSum])
    simp only [timesVals_length] at hcase
    rcases hcase with ⟨v', rfl, -, -, hNM, ho, hfr⟩ | ⟨e, rfl, ⟨rv, rfl⟩, hMN, ho, hfr⟩
    · -- 窓を回し切った: t は idxSum N
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hNm : n.toNat + 1 - K = min N M := by simp only [N, L] at hNM ⊢; omega
      refine ⟨{ s' with env := Et (n.toNat + 1 - K), frames := st.frames }, ?_, ho⟩
      simp [rescueO, bindO, Et, Env.lookup, List.lookup, hNm]
    · -- m.toNat + 1 個目の窓で IndexError: t は idxSum M
      have hcb := callBlockO_exc (st := ⟨Et 0, st.out, H2, st.frames⟩) hrun
      erw [hcb]
      simp only [excFix_exc, popFrameSt, hfr, rescueO, RevEwiRaise.indexError_catches]
      have hMm : M = min N M := by omega
      refine ⟨{ s' with env := Et M, frames := st.frames }, ?_, ho⟩
      simp [bindO, pickM, Et, Env.lookup, List.lookup]
      rw [← hMm]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ConsEwiRaise.«cons_ewi_raise») rfl rfl hb, ho⟩

end SpinelSem.Specs.ConsEwiRaise
