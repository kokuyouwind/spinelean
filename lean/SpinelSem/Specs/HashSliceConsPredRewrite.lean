import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsPredRewrite
import SpinelSem.HashSliceConsRewriteLemmas
import SpinelSem.Specs.ArrHashSliceConsCountIndexBreak
import SpinelSem.Specs.HashConsRewrite

/-!
# tests/programs/hash_slice_cons_pred_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsPredRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsPredRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsPredRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsPredRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_pred_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsPredRewrite.program =
      { stdout := "2\n{0 => 5, 1 => -7, 2 => 5, 3 => -7, 4 => 5}\n2\n0\ntrue\nfalse\n3\n{0 => 4, 1 => 3, 2 => 4, 3 => 9, 4 => 4}\n0\n3\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_congr keyed_lookup keyed_update stageV
  hash_set_existing)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)

/-- hash_slice_cons_pred_rewrite.rb のメソッド表。 -/
def pcrMs : Methods := [HashSliceConsPredRewrite.«cycle_count», HashSliceConsPredRewrite.«cycle_all»,
  HashSliceConsPredRewrite.«carry_count»]

theorem pcrMs_free : EnumrFree pcrMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem pcrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#all?&", "Hash#each_cons", "Hash#each_cons&", "Hash#each_slice",
      "Hash#each_slice&", "Enumerator#%each_pack&"]) :
    NoDef pcrMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 回し始める前の値: `stageV` の `0` 個目はもとの値。 -/
theorem stageV_zero (f : Nat → Value) {K L : Nat} : keyed (stageV f K 0) 0 L = keyed f 0 L := keyed_congr (fun j _ _ => by
  unfold stageV
  by_cases h : j < K + 0
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h])

/-- 窓を全部渡したあとの値: はじめの `K` 個を繰り返したもの。 -/
theorem stageV_end (f : Nat → Value) {K L : Nat} (hK : 0 < K) (hKL : K ≤ L) :
    keyed (stageV f K (L + 1 - K)) 0 L = keyed (fun j => f (j % K)) 0 L := keyed_congr (fun j _ hj => by
  unfold stageV
  rw [ite_eq_left (by omega)])

/-!
### 窓の最初の組の値を、まだ読んでいない組に書きながら数える

`cycle_count(h, K)` は `h.each_cons(K).count { |w| x = w[0][0] + K; h[x] = w[0][1] if h.key?(x); w[K - 1][1] > 0 }`。ブロックは
`hash_cons_rewrite.rb` の `cycle_vals` と同じく `j + K` 番目の組の値を `j` 番目の組の値に書き換える。`j` 番目の組を読むのは
`j + 1 - K` 個の窓を渡したあとで、そのときの値は `f (j % K)`（`stageV`）。なので読む組の列は `keyed (fun j => f (j % K)) 0 L` で、
`i` 番目の窓の最後の組の値は `f ((i + (K - 1)) % K)`。`%each_pack` は `hash_cons_enumr_chunkStopsETXSG`（読む組を呼ぶ側の不変条件が
決める）、`count` は `enumr_count_TXSG`。
-/

/-- `i` 番目の窓の最後の組の値（はじめの `K` 個を繰り返したもの）が正か。 -/
def cycPos (g : Nat → Int) (K : Nat) (i : Nat) : Bool := decide (g ((i + (K - 1)) % K) > 0)

/-- **`cycle_count` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `g j`、既定値 `d`、動いている `each` が
ない（数が 0）とき、`cycle_count(h, K)`（`0 < K ≤ L`）は、`L + 1 - K` 個の窓のうち、最後の組の値が正のものの数を返す。最後の組の値は
書き換えたあとの値で、`i` 番目の窓では `g ((i + (K - 1)) % K)`（`cycPos`）。Hash の値は、はじめの `K` 個を繰り返したもの
（`j` の値が `g (j % K)`）になり、動いている `each` の数は 0 に戻る。出力は変えない。前提は、`2 * L < 2^62` と、`L` が繰り返しの
上限より小さいこと。 -/
theorem cycle_count_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ st', table pcrMs (kk + 8) "cycle_count" [.ref "Hash" ha, .int K] c st =
      (.ok (.int (cntPos (L + 1 - K) (cycPos g K))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table pcrMs (kk + 7)) HashSliceConsPredRewrite.«cycle_count».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (cntPos (L + 1 - K) (cycPos g K))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (F, d, 0) := by
    rw [HashSliceConsPredRewrite.Code.«cycle_count_eq»]
    simp -implicitDefEqProofs only [HashSliceConsPredRewrite.Code.«cycle_count», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := pcrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) pcrMs_free (pcrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ m = cntPos i (cycPos g K)
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_cons_enumr_chunkStopsETXSG (B := False) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (pcrMs_nodef _ (by simp)) (pcrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n0) (h := H1)
      (pcrMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h)
      (fun i m s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i m s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh1⟩, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hi0 : i < L := by omega
        obtain ⟨p0, kv, he, hv0, hp0L, hp0g⟩ := hp 0 (by omega)
        rw [Nat.add_zero] at he
        have hkv : kv = (.int i, gv (i % K)) := by
          rw [show F = keyed (fun j => gv (j % K)) 0 L from rfl, keyed_getElem? _ _ _ hi0] at he
          exact (Option.some.inj he).symm
        subst hkv
        obtain ⟨p1, kv1, he1, hv1, hp1L, hp1g⟩ := hp (K - 1) (by omega)
        have hkv1 : kv1 = (.int (i + (K - 1) : Nat), gv ((i + (K - 1)) % K)) := by
          rw [show F = keyed (fun j => gv (j % K)) 0 L from rfl, keyed_getElem? _ _ _ (by omega)] at he1
          exact (Option.some.inj he1).symm
        subst hkv1
        have hps0 : 0 < ps.length := by omega
        have hw0 : arrIndex ps 0 = .ref "Array" p0 := by
          rw [← hv0]; simp [arrIndex, normIndex, hps0]
        have hw1 : arrIndex ps ((K : Int) - 1) = .ref "Array" p1 := by
          rw [show ((K : Int) - 1) = ((K - 1 : Nat) : Int) by omega, arrIndex_of_lt ps (by omega)]; exact hv1
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hH1 : ha < H1.length := by simp [H1]; omega
        have hq1 : ha ≠ q := by omega
        have hp1 : ha ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Ew := E0.set "w" (.ref "Array" q)
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hfit1 : Fits c.mode ((K : Int) - 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, show E0.set "w" (.ref "Array" q) = Ew from rfl, RubyM.bind_run, var_run, hlw, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hcnt : ∀ b : Bool, b = cycPos g K i → (if (Value.bool b).truthy = true then m + 1 else m) = cntPos (i + 1) (cycPos g K) := by
          intro b hb; subst hb; rw [hm, cntPos_succ]; cases cycPos g K i <;> simp [Value.truthy]
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', hlk'', lit_run hone, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub hfit1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hq1]; exact hqg) | exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, arrIndexE_of_eq hw1, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
          rw [show gv ((i + (K - 1)) % K) = .int (g ((i + (K - 1)) % K)) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          left
          have hins : hashInsert (keyed (stageV gv K i) 0 L) (Value.int ((i + K : Nat) : Int)) (gv (i % K)) =
              keyed (stageV gv K (i + 1)) 0 L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ i + K ∧ i + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            apply keyed_congr
            intro j _ _
            unfold stageV
            by_cases hj : j = i + K
            · subst hj
              rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_mod_right]
            · rw [ite_eq_right hj]
              by_cases h2 : j < K + i
              · rw [ite_eq_left h2, ite_eq_left (by omega)]
              · rw [ite_eq_right h2, ite_eq_right (by omega)]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ?_, ho, ?_, ⟨cc, ?_⟩, hcnt _ rfl⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (stageV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl], by simp⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i + K ∧ i + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', hlk'', lit_run hone, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub hfit1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hq1]; exact hqg) | exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, arrIndexE_of_eq hw1, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
          rw [show gv ((i + (K - 1)) % K) = .int (g ((i + (K - 1)) % K)) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          left
          have hsame : keyed (stageV gv K (i + 1)) 0 L = keyed (stageV gv K i) 0 L := by
            apply keyed_congr
            intro j _ hj
            unfold stageV
            by_cases h2 : j < K + i
            · rw [ite_eq_left h2, ite_eq_left (by omega)]
            · rw [ite_eq_right h2, ite_eq_right (by omega)]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, HashShape.refl _ _, ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hcnt _ rfl⟩
          show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres])
    have hfin : ∀ H, HashShape ha H1 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨m, rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hm⟩ | ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hm], ho, ?_⟩
      rw [stageV_end _ hK hKL] at hg
      exact hg
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsPredRewrite.«cycle_count») rfl rfl hb, ho, hag⟩

/-- `i` 番目の窓の最後の組の値（はじめの `K` 個を繰り返したもの）が `t` 以下か。 -/
def cycLe (g : Nat → Int) (K : Nat) (t : Int) (i : Nat) : Bool := decide (g ((i + (K - 1)) % K) ≤ t)

/-- `S` 個の窓のどれも、最後の組の値が `t` 以下か。 -/
def cycAll (g : Nat → Int) (K : Nat) (t : Int) (S : Nat) : Bool := (List.range S).all (cycLe g K t)

theorem cycAll_of_all {g : Nat → Int} {K S : Nat} {t : Int} (h : ∀ j < S, cycLe g K t j = true) : cycAll g K t S = true := by
  simp -implicitDefEqProofs only [cycAll, List.all_eq_true, List.mem_range]; exact h

theorem cycAll_of_stop {g : Nat → Int} {K S i : Nat} {t : Int} (hi : i < S) (h : cycLe g K t i = false) :
    cycAll g K t S = false := by
  rw [← Bool.not_eq_true, cycAll, List.all_eq_true]
  intro ha
  have := ha i (List.mem_range.2 hi)
  rw [h] at this; cases this

/-!
### 同じ書き換えをしながら `all?` で確かめる

`cycle_all(h, K, t)` は `h.each_cons(K).all? { |w| x = w[0][0] + K; h[x] = w[0][1] if h.key?(x); w[K - 1][1] <= t }`。
`cycle_count` と同じく、`i` 番目の窓の最後の組の値は `g ((i + (K - 1)) % K)`。`all?` は `enumr_pred_TXBSG`。
-/

/-- **`cycle_all` の仕様**: `cycle_count_call` と同じ前提で、`cycle_all(h, K, t)` は、どの窓も最後の組の値（書き換えたあとの値
`g ((i + (K - 1)) % K)`）が `t` 以下なら true、そうでなければ false を返す（`cycAll`）。出力は変えない。 -/
theorem cycle_all_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ st', table pcrMs (kk + 8) "cycle_all" [.ref "Hash" ha, .int K, .int t] c st =
      (.ok (.bool (cycAll g K t (L + 1 - K))), st') ∧ st'.out = st.out := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)]
  have hb : ∃ S2, denote (table pcrMs (kk + 7)) HashSliceConsPredRewrite.«cycle_all».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" ha, .int K, .int t] } =
        (.ok (.bool (cycAll g K t (L + 1 - K))), S2) ∧ S2.out = st.out := by
    rw [HashSliceConsPredRewrite.Code.«cycle_all_eq»]
    simp -implicitDefEqProofs only [HashSliceConsPredRewrite.Code.«cycle_all», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := pcrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) pcrMs_free (pcrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ ∀ j < i, cycLe g K t j = true
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ i < L + 1 - K, cycLe g K t i = false
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_cons_enumr_chunkStopsETXSG (B := False) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (pcrMs_nodef _ (by simp)) (pcrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_TXBSG (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (pcrMs_nodef _ (by simp [blockName])) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun s e h => h) (fun s H h _ _ _ => h)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh1⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hi0 : i < L := by omega
        obtain ⟨p0, kv, he, hv0, hp0L, hp0g⟩ := hp 0 (by omega)
        rw [Nat.add_zero] at he
        have hkv : kv = (.int i, gv (i % K)) := by
          rw [show F = keyed (fun j => gv (j % K)) 0 L from rfl, keyed_getElem? _ _ _ hi0] at he
          exact (Option.some.inj he).symm
        subst hkv
        obtain ⟨p1, kv1, he1, hv1, hp1L, hp1g⟩ := hp (K - 1) (by omega)
        have hkv1 : kv1 = (.int (i + (K - 1) : Nat), gv ((i + (K - 1)) % K)) := by
          rw [show F = keyed (fun j => gv (j % K)) 0 L from rfl, keyed_getElem? _ _ _ (by omega)] at he1
          exact (Option.some.inj he1).symm
        subst hkv1
        have hps0 : 0 < ps.length := by omega
        have hw0 : arrIndex ps 0 = .ref "Array" p0 := by
          rw [← hv0]; simp [arrIndex, normIndex, hps0]
        have hw1 : arrIndex ps ((K : Int) - 1) = .ref "Array" p1 := by
          rw [show ((K : Int) - 1) = ((K - 1 : Nat) : Int) by omega, arrIndex_of_lt ps (by omega)]; exact hv1
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hH1 : ha < H1.length := by simp [H1]; omega
        have hq1 : ha ≠ q := by omega
        have hp1 : ha ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Ew := E0.set "w" (.ref "Array" q)
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hfit1 : Fits c.mode ((K : Int) - 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, show E0.set "w" (.ref "Array" q) = Ew from rfl, RubyM.bind_run, var_run, hlw, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hlt' : Ex.lookup "t" = .int t := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hstop : (Value.bool (decide (g ((i + (K - 1)) % K) ≤ t))).truthy = false → cycLe g K t i = false := by
          intro h; unfold cycLe; generalize decide (g ((i + (K - 1)) % K) ≤ t) = b at h ⊢
          cases b
          · rfl
          · exact absurd h (by decide)
        have hgo : (Value.bool (decide (g ((i + (K - 1)) % K) ≤ t))).truthy ≠ false → ∀ j < i + 1, cycLe g K t j = true := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold cycLe; generalize decide (g ((j + (K - 1)) % K) ≤ t) = b at h ⊢
            cases b
            · exact absurd (by decide) h
            · rfl
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', hlk'', lit_run hone, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub hfit1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hq1]; exact hqg) | exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, arrIndexE_of_eq hw1, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
          rw [show gv ((i + (K - 1)) % K) = .int (g ((i + (K - 1)) % K)) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_le, liftE, retToO, handleO, excO]
          left
          have hins : hashInsert (keyed (stageV gv K i) 0 L) (Value.int ((i + K : Nat) : Int)) (gv (i % K)) =
              keyed (stageV gv K (i + 1)) 0 L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ i + K ∧ i + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            apply keyed_congr
            intro j _ _
            unfold stageV
            by_cases hj : j = i + K
            · subst hj
              rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_mod_right]
            · rw [ite_eq_right hj]
              by_cases h2 : j < K + i
              · rw [ite_eq_left h2, ite_eq_left (by omega)]
              · rw [ite_eq_right h2, ite_eq_right (by omega)]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = ha)) rfl _, ?_, fun h => ⟨ho, ?_, i, hil, hstop h⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (stageV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl], by simp⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i + K ∧ i + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', hlk'', lit_run hone, bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub hfit1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hq1]; exact hqg) | exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, arrIndexE_of_eq hw1, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
          rw [show gv ((i + (K - 1)) % K) = .int (g ((i + (K - 1)) % K)) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_le, liftE, retToO, handleO, excO]
          left
          have hsame : keyed (stageV gv K (i + 1)) 0 L = keyed (stageV gv K i) 0 L := by
            apply keyed_congr
            intro j _ hj
            unfold stageV
            by_cases h2 : j < K + i
            · rw [ite_eq_left h2, ite_eq_left (by omega)]
            · rw [ite_eq_right h2, ite_eq_right (by omega)]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _, fun h => ⟨ho, ?_, i, hil, hstop h⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, -, ho, hfr, -, hall⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hst⟩ | ⟨_, _, _, -, hq, -⟩ |
      ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [cycAll_of_all hall]
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [cycAll_of_stop hi hst]; rfl
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsPredRewrite.«cycle_all») rfl rfl hb, ho⟩

/-- `j` 番目の組を読むときの値の出どころ: 区切りの最初の組（`j % K = 0`）ははじめの組、ほかは自分。 -/
def carryIdx (K j : Nat) : Nat := if j % K = 0 then 0 else j

theorem carryIdx_mul {K i : Nat} : carryIdx K (i * K) = 0 := by simp [carryIdx, Nat.mul_mod_left]

/-- `i` 個の区切りを渡したあとの値: `K * i` 以下の区切りの最初の組ははじめの組の値、ほかは元の値。 -/
def carryV (f : Nat → Value) (K i : Nat) (j : Nat) : Value := if j % K = 0 ∧ j ≤ K * i then f 0 else f j

theorem carryV_of_le (f : Nat → Value) {K i j : Nat} (hK : 0 < K) (hji : j / K ≤ i) : carryV f K i j = f (carryIdx K j) := by
  unfold carryV carryIdx
  by_cases h : j % K = 0
  · have hd := Nat.div_add_mod j K
    have := Nat.mul_le_mul_left K hji
    rw [if_pos ⟨h, by omega⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

theorem carryV_zero (f : Nat → Value) {K L : Nat} : keyed (carryV f K 0) 0 L = keyed f 0 L := keyed_congr (fun j _ _ => by
  unfold carryV
  by_cases h : j % K = 0 ∧ j ≤ K * 0
  · rw [if_pos h, show j = 0 by simp at h; omega]
  · rw [if_neg h])

theorem carryV_end (f : Nat → Value) {K L : Nat} (hK : 0 < K) :
    keyed (carryV f K (sliceLen L K)) 0 L = keyed (fun j => f (carryIdx K j)) 0 L := keyed_congr (fun j _ hj => by
  refine carryV_of_le f hK (Nat.le_of_lt ((lt_sliceLen_iff hK).2 ?_))
  have := Nat.div_mul_le_self j K
  omega)

theorem carryV_succ (f : Nat → Value) {K i j : Nat} (hK : 0 < K) :
    carryV f K (i + 1) j = if j = i * K + K then f 0 else carryV f K i j := by
  unfold carryV
  have hd := Nat.div_add_mod j K
  by_cases hj : j = i * K + K
  · subst hj
    rw [if_pos rfl, if_pos ⟨by rw [show i * K + K = (i + 1) * K by rw [Nat.succ_mul]]; exact Nat.mul_mod_left _ _,
      by rw [Nat.mul_succ, Nat.mul_comm]; exact Nat.le_refl _⟩]
  · rw [if_neg hj]
    by_cases hm : j % K = 0
    · rw [hm, Nat.add_zero] at hd
      have hiff : j ≤ K * (i + 1) ↔ j ≤ K * i := by
        constructor
        · intro h
          have h1 : K * (j / K) ≤ K * (i + 1) := by omega
          have h2 : j / K ≤ i + 1 := Nat.le_of_mul_le_mul_left h1 hK
          have h3 : j / K ≠ i + 1 := by
            intro e; apply hj; rw [← hd, e, Nat.mul_succ, Nat.mul_comm]
          have := Nat.mul_le_mul_left K (show j / K ≤ i by omega)
          omega
        · intro h; have := Nat.mul_le_mul_left K (show i ≤ i + 1 by omega); omega
      simp -implicitDefEqProofs only [hm, true_and, hiff]
    · simp [hm]

theorem cntPos_const (S : Nat) (p : Prop) [Decidable p] : cntPos S (fun _ => decide p) = if p then S else 0 := by
  induction S with
  | zero => simp [cntPos]
  | succ S ih => rw [cntPos_succ, ih]; by_cases h : p <;> simp [h]

/-!
### 区切りの最初の組の値を、次の区切りの最初の組に書きながら数える

`carry_count(h, K)` は `h.each_slice(K).count { |s| x = s[0][0] + K; h[x] = s[0][1] if h.key?(x); s[0][1] > 0 }`。`i` 番目の
区切りは次の区切りの最初の組（`i * K + K` 番目）の値を自分の最初の組の値に書き換え、次の区切りはその後に読む。なので、どの区切りの
最初の組の値もはじめの組の値になる（`carryV`・`carryIdx`）。`%each_pack` は `hash_slice_enumr_chunkStopsETXSG`、`count` は
`enumr_count_TXSG`。
-/

/-- **`carry_count` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `g j`、既定値 `d`、動いている `each`
がないとき、`carry_count(h, K)`（`0 < K < 2^62`）は、はじめの組の値 `g 0` が正なら区切りの数 `sliceLen L K` を、そうでなければ 0 を
返す（どの区切りの最初の組の値も、書き換えたあとの `g 0`）。Hash は区切りの最初の組の値が `g 0` に、ほかは元のままになり、動いている
`each` の数は 0 に戻る。出力は変えない。前提は、`2 * L < 2^62` と、`L` が繰り返しの上限より小さいこと。 -/
theorem carry_count_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ st', table pcrMs (kk + 8) "carry_count" [.ref "Hash" ha, .int K] c st =
      (.ok (.int (if g 0 > 0 then sliceLen L K else 0)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (fun j => .int (g (carryIdx K j))) 0 L, d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (carryIdx K j)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table pcrMs (kk + 7)) HashSliceConsPredRewrite.«carry_count».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (if g 0 > 0 then sliceLen L K else 0)), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (F, d, 0) := by
    rw [HashSliceConsPredRewrite.Code.«carry_count_eq»]
    simp -implicitDefEqProofs only [HashSliceConsPredRewrite.Code.«carry_count», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := pcrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) pcrMs_free (pcrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (carryV gv K i) 0 L, d, cc)) ∧ m = cntPos i (fun _ => decide (g 0 > 0))
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_slice_enumr_chunkStopsETXSG (B := False) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (pcrMs_nodef _ (by simp)) (pcrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    have hsl0 : sliceLen L K ≤ L := sliceLen_le hK
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_TXSG (k := kk + 2) (a := n0) (h := H1)
      (pcrMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h)
      (fun i m s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i m s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp -implicitDefEqProofs only [F, keyed, carryV, List.getElem?_map, List.getElem?_range', hj, ↓reduceIte, List.getElem_map,
            List.getElem_range', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Nat.zero_add]
          simp -implicitDefEqProofs only [Nat.one_mul]; exact ⟨trivial, carryV_of_le gv hK (by omega)⟩⟩)
      ⟨rfl, rfl, ⟨0, by rw [carryV_zero]; exact hh1⟩, by simp [cntPos]⟩
      (by
        intro i hil m s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        have hiK : i * K < L := (lt_sliceLen_iff hK).1 hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        obtain ⟨p0, kv, he, hv0, hp0L, hp0g⟩ := hp 0 (by rw [hpl]; simp [F]; omega)
        rw [Nat.add_zero] at he
        have hkv : kv = (.int (i * K : Nat), gv 0) := by
          rw [show F = keyed (fun j => gv (carryIdx K j)) 0 L from rfl, keyed_getElem? _ _ _ hiK, carryIdx_mul] at he
          exact (Option.some.inj he).symm
        subst hkv
        have hps0 : 0 < ps.length := by rw [hpl]; simp [F]; omega
        have hw0 : arrIndex ps 0 = .ref "Array" p0 := by
          rw [← hv0]; simp [arrIndex, normIndex, hps0]
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hH1 : ha < H1.length := by simp [H1]; omega
        have hp0' : ha ≠ p0 := by omega
        have hq1 : ha ≠ q := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = E0.set "s" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Ew := E0.set "s" (.ref "Array" q)
        have hlw : Ew.lookup "s" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode (((i * K : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, show E0.set "s" (.ref "Array" q) = Ew from rfl, RubyM.bind_run, var_run, hlw, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_lit_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i * K + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i * K + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hlw' : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i * K + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i * K + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["s", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hcnt : ∀ b : Bool, b = decide (g 0 > 0) →
            (if (Value.bool b).truthy = true then m + 1 else m) = cntPos (i + 1) (fun _ => decide (g 0 > 0)) := by
          intro b hb; subst hb; rw [hm, cntPos_succ]; cases decide (g 0 > 0) <;> rfl
        by_cases hlt : i * K + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i * K + K ∧ i * K + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by rw [arrGet_set_ne hq1]; exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by rw [arrGet_set_ne hp0']; exact hp0g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
          rw [show gv 0 = .int (g 0) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          left
          have hins : hashInsert (keyed (carryV gv K i) 0 L) (Value.int ((i * K + K : Nat) : Int)) (gv 0) =
              keyed (carryV gv K (i + 1)) 0 L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ i * K + K ∧ i * K + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            apply keyed_congr
            intro j _ _
            rw [carryV_succ gv hK]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ?_, ho, ?_, ⟨cc, ?_⟩, hcnt _ rfl⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (carryV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl] <;> rfl, by simp⟩
          · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i * K + K ∧ i * K + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_lit_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
          rw [show gv 0 = .int (g 0) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          left
          have hsame : keyed (carryV gv K (i + 1)) 0 L = keyed (carryV gv K i) 0 L := by
            apply keyed_congr
            intro j _ hj
            rw [carryV_succ gv hK, if_neg (by omega)]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, HashShape.refl _ _, ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hcnt _ rfl⟩
          show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres])
    have hfin : ∀ H, HashShape ha H1 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨m, rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hm⟩ | ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hm, cntPos_const]; split <;> rfl, ho, ?_⟩
      rw [carryV_end _ hK] at hg
      exact hg
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsPredRewrite.«carry_count») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashSliceConsPredRewrite
