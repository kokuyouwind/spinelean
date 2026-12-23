import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwiRewrite
import SpinelSem.PairReadLemmas
import SpinelSem.Specs.HashSliceConsPredRewrite
import SpinelSem.Specs.ArrHashSliceConsFindBreak
import SpinelSem.EnumrFindBreakLemmas
import SpinelSem.WiSelfLemmas
import SpinelSem.WithIndexNoArgLemmas
import SpinelSem.EnumrTwoCountLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.EnumrTwoFindIndexBreakLemmas

/-!
# tests/programs/hash_ewi_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwiRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwiRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwiRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwiRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewi_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwiRewrite.program =
      { stdout := "2\n{0 => 5, 1 => -7, 2 => 5, 3 => -7, 4 => 5}\n0\n0\nnil\n{0 => -5, 1 => -9, 2 => -5, 3 => -9, 4 => -5}\n0\n1\nnil\n{0 => -5, 1 => -9, 2 => -5, 3 => -9, 4 => -5}\n[[[0, 4], [1, 1]], 0]\nnil\ntrue\n{0 => 1, 1 => 3, 2 => 1, 3 => 9, 4 => 1, 5 => 7}\nfalse\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_congr keyed_lookup keyed_update stageV
  hash_set_existing)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (assocConsR_upd)
open SpinelSem.Specs.HashSliceConsPredRewrite (stageV_zero stageV_end carryIdx carryIdx_mul carryV carryV_of_le carryV_zero
  carryV_succ)

/-- hash_ewi_rewrite.rb のメソッド表。 -/
def hewrMs : Methods := [HashEwiRewrite.«cycle_ewi_count», HashEwiRewrite.«cycle_wi0_find_index»,
  HashEwiRewrite.«cycle_wi0_find», HashEwiRewrite.«carry_ewi_any»]

theorem hewrMs_free : EnumrFree hewrMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hewrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#find_index&", "Enumerator#find&", "Enumerator#any?&", "Enumerator#with_index", "Enumerator#each_with_index",
      "Enumerator#with_index&", "Hash#each_cons", "Hash#each_cons&", "Hash#each_slice", "Hash#each_slice&",
      "Enumerator#%each_pack&"]) :
    NoDef hewrMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 窓に番号をつけて、窓の最初の組の値をまだ読んでいない組に書きながら数える

`cycle_ewi_count(h, K)` は `h.each_cons(K).each_with_index.count { |w, i| x = w[0][0] + K; h[x] = w[0][1] if h.key?(x); w[K - 1][1] > i }`。
hash_wi_rewrite.rb の `cycle_wi_count` の番号を 0 から数える形。書き換えは hash_slice_cons_pred_rewrite.rb の `cycle_count` と同じで、
`i` 番目の窓の最後の組の値は `g ((i + (K - 1)) % K)`。ブロックなしの `each_with_index` は `with_index(0)` と同じ状態の Enumerator を作る
（`each_with_index_enumr`）ので、`%each_pack` は Hash の `each_cons(K)` の Enumerator の `%each_pack`（`hash_cons_enumr_chunkStopsETXSG`）に
`wi_chunkStopsETXSG`（`off = 0`）を重ねたもので、`i` 番目に組 `[窓, 0 + i]` を渡す。`count` は値を2つ渡す Enumerator の `enumr_count_twoTXSG`。
-/

/-- `i` 番目の窓の最後の組の値（はじめの `K` 個を繰り返したもの）が、0 から数えた番号 `0 + i`（`wiR` の `off + i` の形のまま）より大きいか。 -/
def cycEwi (g : Nat → Int) (K : Nat) (i : Nat) : Bool := decide (g ((i + (K - 1)) % K) > 0 + i)

/-- **`cycle_ewi_count` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `g j`、既定値 `d`、動いている `each`
がない（数が 0）とき、`cycle_ewi_count(h, K)`（`0 < K ≤ L`）は、`L + 1 - K` 個の窓のうち、最後の組の値が 0 から数えた番号より
大きいものの数を返す。最後の組の値は書き換えたあとの値で、`i` 番目の窓では `g ((i + (K - 1)) % K)`（`cycEwi`）。Hash の値は、はじめの
`K` 個を繰り返したもの（`j` の値が `g (j % K)`）になり、動いている `each` の数は 0 に戻る。出力は変えない。前提は、`2 * L < 2^62` と、
`L` が繰り返しの上限より小さいこと（番号が整数のモードに収まることは `2 * L < 2^62` から出る）。 -/
theorem cycle_ewi_count_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ st', table hewrMs (kk + 8) "cycle_ewi_count" [.ref "Hash" ha, .int K] c st =
      (.ok (.int (cntPos (L + 1 - K) (cycEwi g K))), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table hewrMs (kk + 7)) HashEwiRewrite.«cycle_ewi_count».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.int (cntPos (L + 1 - K) (cycEwi g K))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (F, d, 0) := by
    rw [HashEwiRewrite.Code.«cycle_ewi_count_eq»]
    simp -implicitDefEqProofs only [HashEwiRewrite.Code.«cycle_ewi_count», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hewrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) hewrMs_free (hewrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := hewrMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) hewrMs_free (hewrMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ m = cntPos i (cycEwi g K)
    have hh2 : hashGet H2 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left (hashGet_append_left hh)
    have hpack0 := hash_cons_enumr_chunkStopsETXSG (B := False) (X := False) (W := (· = ha)) (k := kk) (b := n0) (a := ha)
      (c := c) (h := H2) (F := F) (hewrMs_nodef _ (by simp)) (hewrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H2, H1] at hj; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hh2 (by simp [F, gv]) hK hK'
      (by simp [F]; omega)
    have hpack := wi_chunkStopsETXSG (Pb := fun _ => True) (k := kk + 2) (a := w) (b := n0) (off := 0) hewrMs_free
      (hewrMs_nodef _ (by simp)) hpack0 assocConsR_mono (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      (fun _ _ => hashShape_append _) (fun _ _ _ => HashShape.trans) (fun _ _ => hashCntOnly_append _)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTXSG (k := kk + 2) (a := w) (h := H2)
      (hewrMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩)
      (HashShape.refl _ _) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h)
      (fun i m s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i m s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh2⟩, by simp [cntPos]⟩
      (by
        intro i hil m s pp x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hRw hpp
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        obtain ⟨pp', x, hpv, -, hpg, hR⟩ := hRw
        cases hpv
        rw [hpg] at hpp
        simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hpp
        obtain ⟨rfl, rfl⟩ := hpp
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
        have hH2 : ha < H2.length := by simp [H2, H1]; omega
        have hq1 : ha ≠ q := by omega
        have hp1 : ha ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        let Ew := (E0.set "w" (.ref "Array" q)).set "i" (.int (0 + i))
        have hbind : bindParams E0 ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" q, .int (0 + i)] s.heap) = Ew := by
          simp [yieldArgs, bindParams, Ew]
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hfit1 : Fits c.mode ((K : Int) - 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup, List.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int (0 + i) := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "i", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hcnt : ∀ b : Bool, b = cycEwi g K i →
            (if (Value.bool b).truthy = true then m + 1 else m) = cntPos (i + 1) (cycEwi g K) := by
          intro b hb; subst hb; rw [hm, cntPos_succ]; cases cycEwi g K i <;> simp [Value.truthy]
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hli]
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
          · show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hli]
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
          show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
          rw [hres])
    have hfin : ∀ H, HashShape ha H2 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh2
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨m, rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hm⟩ | ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hm], ho, ?_⟩
      rw [stageV_end _ hK hKL] at hg
      exact hg
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashEwiRewrite.«cycle_ewi_count») rfl rfl hb, ho, hag⟩

/-!
### 同じ書き換えをしながら `find_index` で位置を探す

`cycle_wi0_find_index(h, K)` は `h.each_cons(K).with_index.find_index { … }`（ブロックは `cycle_ewi_count` と同じ）。引数を省いた
`with_index` も `with_index(0)` と同じ状態の Enumerator を作る（`with_index_enumr_noarg`）。`find_index` は値を2つ渡す Enumerator の
`enumr_find_index_twoTXBSG`。
-/

/-- **`cycle_wi0_find_index` の仕様**: `cycle_ewi_count_call` と同じ前提で、`cycle_wi0_find_index(h, K)` は、最後の組の書き換えたあとの値が
0 から数えた番号 `i` より大きい最初の窓の位置 `i` を返す。そのとき Hash の値は `i + 1` 個の窓の書き換えを終えたもの。見つからなければ nil を返し、
Hash の値ははじめの `K` 個を繰り返したもの。どちらでも動いている `each` の数は 0 に戻る。出力は変えない。 -/
theorem cycle_wi0_find_index_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table hewrMs (kk + 8) "cycle_wi0_find_index" [.ref "Hash" ha, .int K] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycEwi g K i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧ r = .int i ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0)) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ (∀ i < L + 1 - K, cycEwi g K i = false) ∧ hashGet H ha = some (F, d, 0)) ∨
      ∃ i < L + 1 - K, (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
        r = .int i ∧ hashGet H ha = some (keyed (stageV gv K (i + 1)) 0 L, d, 0)
  have hb : ∃ r S2, denote (table hewrMs (kk + 7)) HashEwiRewrite.«cycle_wi0_find_index».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwiRewrite.Code.«cycle_wi0_find_index_eq»]
    simp -implicitDefEqProofs only [HashEwiRewrite.Code.«cycle_wi0_find_index», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hewrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) hewrMs_free (hewrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := hewrMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) hewrMs_free (hewrMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ ∀ j < i, cycEwi g K j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ i < L + 1 - K ∧
      (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K (i + 1)) 0 L, d, cc))
    have hh1 : hashGet H2 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left (hashGet_append_left hh)
    have hpack0 := hash_cons_enumr_chunkStopsETXSG (B := True) (X := False) (W := (· = ha)) (k := kk) (b := n0) (a := ha)
      (c := c) (h := H2) (F := F) (hewrMs_nodef _ (by simp)) (hewrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H2, H1] at hj; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK'
      (by simp [F]; omega)
    have hpack := wi_chunkStopsETXSG (Pb := fun _ => True) (k := kk + 2) (a := w) (b := n0) (off := 0) hewrMs_free
      (hewrMs_nodef _ (by simp)) hpack0 assocConsR_mono (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      (fun _ _ => hashShape_append _) (fun _ _ _ => HashShape.trans) (fun _ _ => hashCntOnly_append _)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXBSG (k := kk + 2) (a := w) (h := H2)
      (hewrMs_nodef _ (by simp)) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩)
      (HashShape.refl _ _) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, hi, hp, hc, ⟨cc, hg⟩⟩ _ htr _ => ⟨ho, hfr, hi, hp, hc, htr _ _ _ hg⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh1⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s pp x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hRw hpp
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        obtain ⟨pp', x, hpv, -, hpg, hR⟩ := hRw
        cases hpv
        rw [hpg] at hpp
        simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hpp
        obtain ⟨rfl, rfl⟩ := hpp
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
        have hH2 : ha < H2.length := by simp [H2, H1]; omega
        have hq1 : ha ≠ q := by omega
        have hp1 : ha ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        let Ew := (E0.set "w" (.ref "Array" q)).set "i" (.int (0 + i))
        have hbind : bindParams E0 ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" q, .int (0 + i)] s.heap) = Ew := by
          simp [yieldArgs, bindParams, Ew]
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hfit1 : Fits c.mode ((K : Int) - 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup, List.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "i", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hlt' : Ex.lookup "i" = .int (0 + i) := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hstop : (Value.bool (decide (g ((i + (K - 1)) % K) > 0 + i))).truthy = true → cycEwi g K i = true := by
          intro h; unfold cycEwi; generalize decide (g ((i + (K - 1)) % K) > 0 + i) = b at h ⊢
          cases b
          · exact absurd h (by decide)
          · rfl
        have hgo : (Value.bool (decide (g ((i + (K - 1)) % K) > 0 + i))).truthy = false → ∀ j < i + 1, cycEwi g K j = false := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold cycEwi; generalize decide (g ((j + (K - 1)) % K) > 0 + j) = b at h ⊢
            cases b
            · rfl
            · exact absurd h (by decide)
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = ha)) rfl _, ?_,
            fun h => ⟨ho, ?_, hil, hm, hstop h, ⟨cc, ?_⟩⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (stageV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl], by simp⟩
          · show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
          · show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _,
            fun h => ⟨ho, ?_, hil, hm, hstop h, ⟨cc, by rw [hsame]; exact hgs⟩⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    have hfin : ∀ H, HashShape ha H2 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hall⟩ | ⟨i, rfl, -, -, hB, ho, hfr, hi, hp, hc, ⟨cc, hg⟩⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      rw [stageV_end _ hK hKL] at hg
      exact ⟨.nil, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inl ⟨rfl, hall, hg⟩⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      exact ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inr ⟨i, hi, hp, hc, rfl, hg⟩⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwiRewrite.«cycle_wi0_find_index») rfl rfl hb, ho, hspec⟩


/-!
### 同じ書き換えをしながら `find` で窓と番号の組を探す

`cycle_wi0_find(h, K)` は `h.each_cons(K).with_index.find { |w, i| … }`（ブロックは `cycle_ewi_count` と同じ）。値を2つ渡す Enumerator の
`find` は、組 `[窓, 番号]` の配列を1つの値として `%each_pack` から受け取り、ブロックの引数 `|w, i|` に分ける（`yieldArgs`）ので、
値を1つ渡す `enumr_find_TXBSG` がそのまま使える。見つけたときに返すのはその組の配列で、`with_index` の `%each_pack` が渡す値の形
（`wiR`）で言う。
-/

/-- **`cycle_wi0_find` の仕様**: `cycle_ewi_count_call` と同じ前提で、`cycle_wi0_find(h, K)` は、最後の組の書き換えたあとの値が
0 から数えた番号 `i` より大きい最初の窓について、組 `[窓, i]` の配列を返す（`wiR`。窓は読む組の列 `keyed (fun j => g (j % K)) 0 L` の
`i` 番目からの `K` 個の組の配列を並べた配列 `assocConsR`。組の配列も窓も番地は呼び出しの前のヒープより後ろ）。そのとき Hash の値は
`i + 1` 個の窓の書き換えを終えたもの。見つからなければ nil を返し、
Hash の値ははじめの `K` 個を繰り返したもの。どちらでも動いている `each` の数は 0 に戻る。出力は変えない。 -/
theorem cycle_wi0_find_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table hewrMs (kk + 8) "cycle_wi0_find" [.ref "Hash" ha, .int K] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycEwi g K i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0) ∧
          wiR (assocConsR (keyed (fun j => .int (g (j % K))) 0 L) K (st.heap.length + 2)) 0 (st.heap.length + 2) i st'.heap r) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ (∀ i < L + 1 - K, cycEwi g K i = false) ∧ hashGet H ha = some (F, d, 0)) ∨
      ∃ i < L + 1 - K, (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
        hashGet H ha = some (keyed (stageV gv K (i + 1)) 0 L, d, 0) ∧
        wiR (assocConsR F K (st.heap.length + 2)) 0 (st.heap.length + 2) i H r
  have hb : ∃ r S2, denote (table hewrMs (kk + 7)) HashEwiRewrite.«cycle_wi0_find».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashEwiRewrite.Code.«cycle_wi0_find_eq»]
    simp -implicitDefEqProofs only [HashEwiRewrite.Code.«cycle_wi0_find», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := hewrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) hewrMs_free (hewrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr_noarg (ms := hewrMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) hewrMs_free (hewrMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ ∀ j < i, cycEwi g K j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ i < L + 1 - K,
      (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K (i + 1)) 0 L, d, cc)) ∧
      wiR (assocConsR F K H2.length) 0 H2.length i s.heap v
    have hWa : ∀ q, H2.length ≤ q → ¬ q = ha := fun q hq h => by simp [H2, H1] at hq; omega
    have hwiU : ∀ {i H H'} {v : Value}, HeapUpd (· = ha) H H' → wiR (assocConsR F K H2.length) 0 H2.length i H v →
        wiR (assocConsR F K H2.length) 0 H2.length i H' v := by
      intro i H H' v hu ⟨p, x, hv, hp, hg, hR⟩
      exact ⟨p, x, hv, hp, hu.arrGet (hWa _ hp) hg, assocConsR_upd hu hWa hR⟩
    have hh1 : hashGet H2 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left (hashGet_append_left hh)
    have hpack0 := hash_cons_enumr_chunkStopsETXSG (B := True) (X := False) (W := (· = ha)) (k := kk) (b := n0) (a := ha)
      (c := c) (h := H2) (F := F) (hewrMs_nodef _ (by simp)) (hewrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H2, H1] at hj; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK'
      (by simp [F]; omega)
    have hpack := wi_chunkStopsETXSG (Pb := fun _ => True) (k := kk + 2) (a := w) (b := n0) (off := 0) hewrMs_free
      (hewrMs_nodef _ (by simp)) hpack0 assocConsR_mono (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      (fun _ _ => hashShape_append _) (fun _ _ _ => HashShape.trans) (fun _ _ => hashCntOnly_append _)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBSG (k := kk + 2) (a := w) (h := H2)
      (hewrMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩)
      (HashShape.refl _ _) hpack
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hc, ⟨cc, hg⟩, hr⟩ hu htr _ => ⟨ho, hfr, i, hi, hp, hc, htr _ _ _ hg, hwiU hu hr⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh1⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hRw
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        have hRw0 := hRw
        obtain ⟨pp, x, rfl, -, hpg, hR⟩ := hRw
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
        have hH2 : ha < H2.length := by simp [H2, H1]; omega
        have hq1 : ha ≠ q := by omega
        have hp1 : ha ≠ p1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        let Ew := (E0.set "w" (.ref "Array" q)).set "i" (.int (0 + i))
        have hbind : bindParams E0 ["w", "i"] (yieldArgs ["w", "i"] [Value.ref "Array" pp] s.heap) = Ew := by
          simp [yieldArgs, bindParams, Ew, hpg]
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hfit1 : Fits c.mode ((K : Int) - 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup, List.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk'' : Ex.lookup "k" = .int K := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "i", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hlt' : Ex.lookup "i" = .int (0 + i) := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hstop : (Value.bool (decide (g ((i + (K - 1)) % K) > 0 + i))).truthy = true → cycEwi g K i = true := by
          intro h; unfold cycEwi; generalize decide (g ((i + (K - 1)) % K) > 0 + i) = b at h ⊢
          cases b
          · exact absurd h (by decide)
          · rfl
        have hgo : (Value.bool (decide (g ((i + (K - 1)) % K) > 0 + i))).truthy = false → ∀ j < i + 1, cycEwi g K j = false := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold cycEwi; generalize decide (g ((j + (K - 1)) % K) > 0 + j) = b at h ⊢
            cases b
            · rfl
            · exact absurd h (by decide)
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = ha)) rfl _, ?_,
            fun h => ⟨ho, ?_, i, hil, hm, hstop h, ⟨cc, ?_⟩, hwiU (HeapUpd.set (W := (· = ha)) rfl _) hRw0⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (stageV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl], by simp⟩
          · show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
          · show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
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
          simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl
            (by first | (rw [arrGet_set_ne hp1]; exact hp1g) | exact hp1g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _,
            fun h => ⟨ho, ?_, i, hil, hm, hstop h, ⟨cc, by rw [hsame]; exact hgs⟩, hRw0⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["w", "i", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    have hfin : ∀ H, HashShape ha H2 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hall⟩ | ⟨v, rfl, -, -, hB, ho, hfr, i, hi, hp, hc, ⟨cc, hg⟩, hr⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      rw [stageV_end _ hK hKL] at hg
      exact ⟨.nil, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inl ⟨rfl, hall, hg⟩⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨v, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inr ⟨i, hi, hp, hc, hg, ?_⟩⟩
      simpa [H2, H1] using hr
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwiRewrite.«cycle_wi0_find») rfl rfl hb, ho, hspec⟩


/-- 番号 `0 + i`（`each_with_index`）の区切りで、最初の組の値（書き換えたあとはどれも `g 0`）が番号より小さいか。 -/
def carLt (g : Nat → Int) (i : Nat) : Bool := decide (g 0 < 0 + i)

/-- `S` 個の区切りのどれかで、最初の組の値が番号より小さいか。 -/
def carAny (g : Nat → Int) (S : Nat) : Bool := (List.range S).any (carLt g)

theorem carAny_of_none {g : Nat → Int} {S : Nat} (h : ∀ j < S, carLt g j = false) : carAny g S = false := by
  rw [← Bool.not_eq_true, carAny, List.any_eq_true]
  rintro ⟨j, hj, hc⟩
  rw [h j (List.mem_range.1 hj)] at hc; cases hc

theorem carAny_of_stop {g : Nat → Int} {S i : Nat} (hi : i < S) (h : carLt g i = true) : carAny g S = true := by
  simp -implicitDefEqProofs only [carAny, List.any_eq_true, List.mem_range]; exact ⟨i, hi, h⟩

/-!
### 区切りに番号をつけて、区切りの最初の組の値を次の区切りの最初の組に書きながら確かめる

`carry_ewi_any(h, K)` は `h.each_slice(K).each_with_index.any? { |s, i| x = s[0][0] + K; h[x] = s[0][1] if h.key?(x); s[0][1] < i }`。
書き換えは hash_slice_cons_pred_rewrite.rb の `carry_count` と同じで、どの区切りの最初の組の値も `g 0` になる。`%each_pack` は
`hash_slice_enumr_chunkStopsETXSG` に `wi_chunkStopsETXSG` を重ねたもの、`any?` は値を2つ渡す Enumerator の `enumr_pred_twoTXBSG`。
-/

/-- **`carry_ewi_any` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `g j`、既定値 `d`、動いている `each`
がないとき、`carry_ewi_any(h, K)`（`0 < K < 2^62`）は、`sliceLen L K` 個の区切りのどれかで、最初の組の書き換えたあとの値 `g 0` が
0 から数えた番号より小さければ true、そうでなければ false を返す（`carAny`）。出力は変えない。前提は、`2 * L < 2^62` と、`L` が
繰り返しの上限より小さいこと。 -/
theorem carry_ewi_any_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ st', table hewrMs (kk + 8) "carry_ewi_any" [.ref "Hash" ha, .int K] c st =
      (.ok (.bool (carAny g (sliceLen L K))), st') ∧ st'.out = st.out := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (carryIdx K j)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table hewrMs (kk + 7)) HashEwiRewrite.«carry_ewi_any».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.bool (carAny g (sliceLen L K))), S2) ∧ S2.out = st.out := by
    rw [HashEwiRewrite.Code.«carry_ewi_any_eq»]
    simp -implicitDefEqProofs only [HashEwiRewrite.Code.«carry_ewi_any», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := hewrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) hewrMs_free (hewrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (show Fits c.mode 1 from fits_of_or (.inr ⟨by decide, by decide⟩))]
    obtain ⟨fs2, hwi, hW0⟩ := each_with_index_enumr (ms := hewrMs) (k := kk + 5) (b := n0) (c := c)
      (st := { st with env := E0, heap := H1 }) hewrMs_free (hewrMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (carryV gv K i) 0 L, d, cc)) ∧ ∀ j < i, carLt g j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ i < sliceLen L K, carLt g i = true
    have hh1 : hashGet H2 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left (hashGet_append_left hh)
    have hpack0 := hash_slice_enumr_chunkStopsETXSG (B := False) (X := False) (W := (· = ha)) (k := kk) (b := n0) (a := ha)
      (c := c) (h := H2) (F := F) (hewrMs_nodef _ (by simp)) (hewrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H2, H1] at hj; omega) (fieldsGet_append_list hf1 _) hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK'
      (by simp [F]; omega)
    have hsl0 : sliceLen L K ≤ L := sliceLen_le hK
    have hpack := wi_chunkStopsETXSG (Pb := fun _ => True) (k := kk + 2) (a := w) (b := n0) (off := 0) hewrMs_free
      (hewrMs_nodef _ (by simp)) hpack0 assocSliceR_mono
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      (fun _ _ => hashShape_append _) (fun _ _ _ => HashShape.trans) (fun _ _ => hashCntOnly_append _)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBSG (k := kk + 2) (a := w) (h := H2) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hewrMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, trivial⟩)
      (HashShape.refl _ _) hpack (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun s e h => h) (fun s H h _ _ _ => h)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp -implicitDefEqProofs only [F, keyed, carryV, List.getElem?_map, List.getElem?_range', hj, ↓reduceIte, List.getElem_map,
            List.getElem_range', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Nat.zero_add]
          simp -implicitDefEqProofs only [Nat.one_mul]; exact ⟨trivial, carryV_of_le gv hK (by omega)⟩⟩)
      ⟨rfl, rfl, ⟨0, by rw [carryV_zero]; exact hh1⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s pp x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hRw hpp
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        have hiK : i * K < L := (lt_sliceLen_iff hK).1 hil
        obtain ⟨pp', x, hpv, -, hpg, hR⟩ := hRw
        cases hpv
        rw [hpg] at hpp
        simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hpp
        obtain ⟨rfl, rfl⟩ := hpp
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
        have hH2 : ha < H2.length := by simp [H2, H1]; omega
        have hp0' : ha ≠ p0 := by omega
        have hq1 : ha ≠ q := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        let Ew := (E0.set "s" (.ref "Array" q)).set "i" (.int (0 + i))
        have hbind : bindParams E0 ["s", "i"] (yieldArgs ["s", "i"] [Value.ref "Array" q, .int (0 + i)] s.heap) = Ew := by
          simp [yieldArgs, bindParams, Ew]
        have hlw : Ew.lookup "s" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode (((i * K : Nat) : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i * K + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i * K + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup, List.lookup]
        have hlw' : Ex.lookup "s" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i * K + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i * K + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["s", "i", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hli : Ex.lookup "i" = .int (0 + i) := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hstop : (Value.bool (decide (g 0 < 0 + i))).truthy = true → carLt g i = true := by
          intro h; unfold carLt; generalize decide (g 0 < 0 + i) = b at h ⊢
          cases b
          · exact absurd h (by decide)
          · rfl
        have hgo : (Value.bool (decide (g 0 < 0 + i))).truthy ≠ true → ∀ j < i + 1, carLt g j = false := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold carLt; generalize decide (g 0 < 0 + j) = b at h ⊢
            cases b
            · rfl
            · exact absurd (by decide) h
        by_cases hlt : i * K + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i * K + K ∧ i * K + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by rw [arrGet_set_ne hq1]; exact hqg)]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap.set ha _, frames := st.frames }) rfl
            (by rw [arrGet_set_ne hp0']; exact hp0g), arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hli]
          rw [show gv 0 = .int (g 0) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_lt, liftE, retToO, handleO, excO]
          left
          have hins : hashInsert (keyed (carryV gv K i) 0 L) (Value.int ((i * K + K : Nat) : Int)) (gv 0) =
              keyed (carryV gv K (i + 1)) 0 L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ i * K + K ∧ i * K + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            apply keyed_congr
            intro j _ _
            rw [carryV_succ gv hK]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = ha)) rfl _, ?_, fun h => ⟨ho, ?_, i, hil, hstop h⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (carryV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl] <;> rfl, by simp⟩
          · show restoreVars E0 ["s", "i", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · show restoreVars E0 ["s", "i", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i * K + K ∧ i * K + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hli]
          rw [show gv 0 = .int (g 0) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_lt, liftE, retToO, handleO, excO]
          left
          have hsame : keyed (carryV gv K (i + 1)) 0 L = keyed (carryV gv K i) 0 L := by
            apply keyed_congr
            intro j _ hj
            rw [carryV_succ gv hK, if_neg (by omega)]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _, fun h => ⟨ho, ?_, i, hil, hstop h⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["s", "i", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, -, ho, hfr, -, hall⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hst⟩ | ⟨_, _, _, -, hq, -⟩ |
      ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [carAny_of_none hall]
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [carAny_of_stop hi hst]; rfl
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashEwiRewrite.«carry_ewi_any») rfl rfl hb, ho⟩

/-! ### 見つけた窓を組の列として読む -/

/-- **`cycle_wi0_find` が返す窓の組**: `cycle_wi0_find_call` の組 `[窓, i]` の窓を組の列に読み戻すと（`readPairs`）、キー
`i, …, i + K - 1` と、キー `j` の値 `g (j % K)` の組の列になる。 -/
theorem cycle_wi0_find_pairs (kk ha : Nat) (g : Nat → Int) (L K : Nat) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table hewrMs (kk + 8) "cycle_wi0_find" [.ref "Hash" ha, .int K] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycEwi g K i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycEwi g K j = false) ∧ cycEwi g K i = true ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0) ∧
          ∃ p w, r = .ref "Array" p ∧ arrGet st'.heap p = some [w, .int i] ∧
            readPairs st'.heap w = some (keyed (fun j => .int (g (j % K))) i K)) := by
  obtain ⟨r, st', hr, ho, hs⟩ := cycle_wi0_find_call kk ha g L K d c st hh hK hKL hL hfuel
  refine ⟨r, st', hr, ho, ?_⟩
  rcases hs with hs | ⟨i, hi, h1, h2, h3, p, w, hp, -, hg, hw⟩
  · exact .inl hs
  · refine .inr ⟨i, hi, h1, h2, h3, p, w, hp, by simpa using hg, ?_⟩
    rw [assocConsR_readPairs hw]
    simp -implicitDefEqProofs only [keyed]
    rw [range'_map_drop_take, Nat.min_eq_left (by omega), Nat.zero_add]

end SpinelSem.Specs.HashEwiRewrite
