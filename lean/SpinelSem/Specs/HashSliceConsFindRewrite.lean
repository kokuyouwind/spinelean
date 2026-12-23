import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsFindRewrite
import SpinelSem.PairReadLemmas
import SpinelSem.Specs.HashSliceConsPredRewrite
import SpinelSem.Specs.ArrHashSliceConsFindBreak
import SpinelSem.Specs.ArrHashSliceConsAnyBreak
import SpinelSem.EnumrFindIndexBreakLemmas

/-!
# tests/programs/hash_slice_cons_find_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsFindRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsFindRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsFindRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsFindRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_find_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsFindRewrite.program =
      { stdout := "[[1, -7], [2, 5]]\n{0 => 5, 1 => -7, 2 => 5, 3 => -7, 4 => 0}\n[[2, -3], [3, 1], [4, 2]]\nnil\nnil\n2\n{0 => -2, 1 => 3, 2 => 0, 3 => -2, 4 => 3, 5 => 0}\nnil\n0\n[[0, 4], [1, 3]]\n{0 => 4, 1 => 3, 2 => 4, 3 => 9, 4 => 0}\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_congr keyed_lookup keyed_update stageV
  hash_set_existing)
open SpinelSem.Specs.HashSliceConsPredRewrite (stageV_zero stageV_end carryIdx carryIdx_mul carryV carryV_of_le carryV_zero
  carryV_end carryV_succ)
open SpinelSem.Specs.ArrHashSliceConsFindBreak (assocConsR_upd)
open SpinelSem.Specs.ArrHashSliceConsAnyBreak (assocSliceR_upd)

/-- hash_slice_cons_find_rewrite.rb のメソッド表。 -/
def cfrMs : Methods := [HashSliceConsFindRewrite.«cycle_find», HashSliceConsFindRewrite.«cycle_find_index»,
  HashSliceConsFindRewrite.«carry_find»]

theorem cfrMs_free : EnumrFree cfrMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem cfrMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#find&", "Enumerator#find_index&", "Hash#each_cons", "Hash#each_cons&", "Hash#each_slice",
      "Hash#each_slice&", "Enumerator#%each_pack&"]) :
    NoDef cfrMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `i` 番目の窓の最後の組の値（はじめの `K` 個を繰り返したもの）が `t` より大きいか。 -/
def cycGt (g : Nat → Int) (K : Nat) (t : Int) (i : Nat) : Bool := decide (g ((i + (K - 1)) % K) > t)

/-!
### 窓の最初の組の値を、まだ読んでいない組に書きながら `find` で探す

`cycle_find(h, K, t)` は `h.each_cons(K).find { |w| x = w[0][0] + K; h[x] = w[0][1] if h.key?(x); w[K - 1][1] > t }`。書き換えは
`hash_slice_cons_pred_rewrite.rb` の `cycle_count` と同じで、読む組の列は `keyed (fun j => f (j % K)) 0 L`、`i` 番目の窓の最後の組の
値は `g ((i + (K - 1)) % K)`。`%each_pack` は `hash_cons_enumr_chunkStopsETXSG`、`find` は `enumr_find_TXBSG`。`find` は見つけた
ところで内部の `break` で抜けるので、`B` を真にして、抜けたあとも Hash の形（`HashShape`）が保たれることを使う。
-/

/-- **`cycle_find` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `g j`、既定値 `d`、動いている `each` が
ない（数が 0）とき、`cycle_find(h, K, t)`（`0 < K ≤ L`）は、`L + 1 - K` 個の窓を先頭から見て、最後の組の書き換えたあとの値
`g ((i + (K - 1)) % K)` が `t` より大きい最初の窓を返す（`cycGt`）。返す窓は、読む組の列 `keyed (fun j => g (j % K)) 0 L` の
`i` 番目からの `K` 個の組の配列を並べた配列（`assocConsR`。番地は呼び出しの前のヒープより後ろ）。そのとき Hash の値は `i + 1` 個の
窓の書き換えを終えたもの（`stageV`）。見つからなければ nil を返し、Hash の値ははじめの `K` 個を繰り返したもの。どちらでも動いている
`each` の数は 0 に戻る。出力は変えない。前提は、`2 * L < 2^62` と、`L` が繰り返しの上限より小さいこと。 -/
theorem cycle_find_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table cfrMs (kk + 8) "cycle_find" [.ref "Hash" ha, .int K, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycGt g K t i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0) ∧
          assocConsR (keyed (fun j => .int (g (j % K))) 0 L) K (st.heap.length + 1) i st'.heap r) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)]
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ (∀ i < L + 1 - K, cycGt g K t i = false) ∧ hashGet H ha = some (F, d, 0)) ∨
      ∃ i < L + 1 - K, (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
        hashGet H ha = some (keyed (stageV gv K (i + 1)) 0 L, d, 0) ∧ assocConsR F K (st.heap.length + 1) i H r
  have hb : ∃ r S2, denote (table cfrMs (kk + 7)) HashSliceConsFindRewrite.«cycle_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" ha, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashSliceConsFindRewrite.Code.«cycle_find_eq»]
    simp -implicitDefEqProofs only [HashSliceConsFindRewrite.Code.«cycle_find», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := cfrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) cfrMs_free (cfrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ ∀ j < i, cycGt g K t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ ∃ i < L + 1 - K,
      (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K (i + 1)) 0 L, d, cc)) ∧ assocConsR F K H1.length i s.heap v
    have hWa : ∀ q, H1.length ≤ q → ¬ q = ha := fun q hq h => by simp [H1] at hq; omega
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_cons_enumr_chunkStopsETXSG (B := True) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (cfrMs_nodef _ (by simp)) (cfrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBSG (k := kk + 2) (a := n0) (h := H1)
      (cfrMs_nodef _ (by simp)) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hc, ⟨cc, hg⟩, hr⟩ hu htr _ => ⟨ho, hfr, i, hi, hp, hc, htr _ _ _ hg, assocConsR_upd hu hWa hr⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp [F, keyed, stageV, show j < K + i by omega]⟩)
      ⟨rfl, rfl, ⟨0, by rw [stageV_zero]; exact hh1⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        have hR0 := hR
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
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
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
        have hstop : (Value.bool (decide (g ((i + (K - 1)) % K) > t))).truthy = true → cycGt g K t i = true := by
          intro h; unfold cycGt; generalize decide (g ((i + (K - 1)) % K) > t) = b at h ⊢
          cases b
          · exact absurd h (by decide)
          · rfl
        have hgo : (Value.bool (decide (g ((i + (K - 1)) % K) > t))).truthy = false → ∀ j < i + 1, cycGt g K t j = false := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold cycGt; generalize decide (g ((j + (K - 1)) % K) > t) = b at h ⊢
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
            fun h => ⟨ho, ?_, i, hil, hm, hstop h, ⟨cc, ?_⟩, assocConsR_upd (HeapUpd.set (W := (· = ha)) rfl _) hWa hR0⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (stageV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl], by simp⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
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
            fun h => ⟨ho, ?_, i, hil, hm, hstop h, ⟨cc, by rw [hsame]; exact hgs⟩, hR0⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    have hfin : ∀ H, HashShape ha H1 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hall⟩ | ⟨v, rfl, -, -, hB, ho, hfr, i, hi, hp, hc, ⟨cc, hg⟩, hr⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      rw [stageV_end _ hK hKL] at hg
      exact ⟨.nil, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inl ⟨rfl, hall, hg⟩⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨v, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inr ⟨i, hi, hp, hc, hg, ?_⟩⟩
      simpa [H1] using hr
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashSliceConsFindRewrite.«cycle_find») rfl rfl hb, ho, hspec⟩

/-!
### 同じ書き換えをしながら `find_index` で位置を探す

`cycle_find_index(h, K, t)` は `cycle_find` と同じブロックで `find_index` を呼ぶ。`find_index` は `enumr_find_index_TXBSG`。
-/

/-- **`cycle_find_index` の仕様**: `cycle_find_call` と同じ前提で、`cycle_find_index(h, K, t)` は、最後の組の書き換えたあとの値が
`t` より大きい最初の窓の位置 `i` を返す。そのとき Hash の値は `i + 1` 個の窓の書き換えを終えたもの。見つからなければ nil を返し、
Hash の値ははじめの `K` 個を繰り返したもの。どちらでも動いている `each` の数は 0 に戻る。出力は変えない。 -/
theorem cycle_find_index_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table cfrMs (kk + 8) "cycle_find_index" [.ref "Hash" ha, .int K, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycGt g K t i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧ r = .int i ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0)) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)]
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ (∀ i < L + 1 - K, cycGt g K t i = false) ∧ hashGet H ha = some (F, d, 0)) ∨
      ∃ i < L + 1 - K, (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
        r = .int i ∧ hashGet H ha = some (keyed (stageV gv K (i + 1)) 0 L, d, 0)
  have hb : ∃ r S2, denote (table cfrMs (kk + 7)) HashSliceConsFindRewrite.«cycle_find_index».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" ha, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashSliceConsFindRewrite.Code.«cycle_find_index_eq»]
    simp -implicitDefEqProofs only [HashSliceConsFindRewrite.Code.«cycle_find_index», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := cfrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) cfrMs_free (cfrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K i) 0 L, d, cc)) ∧ ∀ j < i, cycGt g K t j = false
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ i < L + 1 - K ∧
      (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
      (∃ cc, hashGet s.heap ha = some (keyed (stageV gv K (i + 1)) 0 L, d, cc))
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_cons_enumr_chunkStopsETXSG (B := True) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (cfrMs_nodef _ (by simp)) (cfrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_TXBSG (k := kk + 2) (a := n0) (h := H1)
      (cfrMs_nodef _ (by simp)) (ValsOther.of_meth hf1 hm1) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      (fun j hj => fits_of_or (.inr ⟨by omega, by simp [F] at hj; omega⟩))
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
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
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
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
        have hstop : (Value.bool (decide (g ((i + (K - 1)) % K) > t))).truthy = true → cycGt g K t i = true := by
          intro h; unfold cycGt; generalize decide (g ((i + (K - 1)) % K) > t) = b at h ⊢
          cases b
          · exact absurd h (by decide)
          · rfl
        have hgo : (Value.bool (decide (g ((i + (K - 1)) % K) > t))).truthy = false → ∀ j < i + 1, cycGt g K t j = false := by
          intro h j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hm j hj
          · unfold cycGt; generalize decide (g ((j + (K - 1)) % K) > t) = b at h ⊢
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
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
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
          all_goals show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    have hfin : ∀ H, HashShape ha H1 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hall⟩ | ⟨i, rfl, -, -, hB, ho, hfr, hi, hp, hc, ⟨cc, hg⟩⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      rw [stageV_end _ hK hKL] at hg
      exact ⟨.nil, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inl ⟨rfl, hall, hg⟩⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      exact ⟨_, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inr ⟨i, hi, hp, hc, rfl, hg⟩⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashSliceConsFindRewrite.«cycle_find_index») rfl rfl hb, ho, hspec⟩

/-!
### 区切りの最初の組の値を、次の区切りの最初の組に書きながら `find` で探す

`carry_find(h, K, t)` は `h.each_slice(K).find { |s| x = s[0][0] + K; h[x] = s[0][1] if h.key?(x); s[0][1] > t }`。書き換えは
`hash_slice_cons_pred_rewrite.rb` の `carry_count` と同じで、どの区切りの最初の組の値もはじめの組の値になる（`carryV`・`carryIdx`）。
なので最初の区切りで見つかるか、どこでも見つからないかのどちらか。`%each_pack` は `hash_slice_enumr_chunkStopsETXSG`、`find` は
`enumr_find_TXBSG`。
-/

/-- **`carry_find` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1`（`0 < L`）で `j` の値が整数 `g j`、既定値 `d`、動いている
`each` がないとき、`carry_find(h, K, t)`（`0 < K < 2^62`）は、はじめの組の値 `g 0` が `t` より大きければ最初の区切り（読む組の列
`keyed (fun j => g (carryIdx K j)) 0 L` の先頭からの組の配列を並べた配列。`assocSliceR`）を返し、Hash は最初の区切りの書き換えを
終えたもの（`carryV _ K 1`）になる。そうでなければ nil を返し、Hash は区切りの最初の組の値が `g 0` に、ほかは元のままになる。
どちらでも動いている `each` の数は 0 に戻る。出力は変えない。前提は、`2 * L < 2^62` と、`L` が繰り返しの上限より小さいこと。 -/
theorem carry_find_call (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hL0 : 0 < L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table cfrMs (kk + 8) "carry_find" [.ref "Hash" ha, .int K, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((g 0 > t ∧ assocSliceR (keyed (fun j => .int (g (carryIdx K j))) 0 L) K (st.heap.length + 1) 0 st'.heap r ∧
          hashGet st'.heap ha = some (keyed (carryV (fun j => .int (g j)) K 1) 0 L, d, 0)) ∨
        (¬ g 0 > t ∧ r = .nil ∧ hashGet st'.heap ha = some (keyed (fun j => .int (g (carryIdx K j))) 0 L, d, 0))) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let gv : Nat → Value := fun j => .int (g j)
  let F := keyed (fun j => gv (carryIdx K j)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)]
  let Spec : Value → Heap → Prop := fun r H =>
    (g 0 > t ∧ assocSliceR F K (st.heap.length + 1) 0 H r ∧ hashGet H ha = some (keyed (carryV gv K 1) 0 L, d, 0)) ∨
      (¬ g 0 > t ∧ r = .nil ∧ hashGet H ha = some (F, d, 0))
  have hb : ∃ r S2, denote (table cfrMs (kk + 7)) HashSliceConsFindRewrite.«carry_find».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" ha, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [HashSliceConsFindRewrite.Code.«carry_find_eq»]
    simp -implicitDefEqProofs only [HashSliceConsFindRewrite.Code.«carry_find», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K), ("t", Value.int t)] = E0 from rfl, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hcons, hf1, hr1, hm1, ha1⟩ := hash_each_slice_enumr (ms := cfrMs) (k := kk + 5) (a := ha) (c := c)
      (st := { st with env := E0 }) (n := K) cfrMs_free (cfrMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcons]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      (∃ cc, hashGet s.heap ha = some (keyed (carryV gv K i) 0 L, d, cc)) ∧ (0 < i → ¬ g 0 > t)
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧ g 0 > t ∧ ∃ i,
      (0 < i → ¬ g 0 > t) ∧ (∃ cc, hashGet s.heap ha = some (keyed (carryV gv K (i + 1)) 0 L, d, cc)) ∧
      assocSliceR F K H1.length i s.heap v
    have hWa : ∀ q, H1.length ≤ q → ¬ q = ha := fun q hq h => by simp [H1] at hq; omega
    have hh1 : hashGet H1 ha = some (keyed gv 0 L, d, 0) := hashGet_append_left hh
    have hpack := hash_slice_enumr_chunkStopsETXSG (B := True) (X := False) (W := (· = ha)) (k := kk + 2) (b := n0) (a := ha)
      (c := c) (h := H1) (F := F) (cfrMs_nodef _ (by simp)) (cfrMs_nodef _ (by simp)) (show ¬ n0 = ha by omega) rfl
      (fun j hj hja => by simp [H1] at hj; omega) hf1 hr1 hm1 ha1 hh1 (by simp [F, gv]) hK hK' (by simp [F]; omega)
    have hsl0 : sliceLen L K ≤ L := sliceLen_le hK
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBSG (k := kk + 2) (a := n0) (h := H1)
      (cfrMs_nodef _ (by simp)) (fun _ _ => trivial) (HashShape.refl _ _) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun v s e h => h)
      (fun v s H ⟨ho, hfr, hgt, i, hi, ⟨cc, hg⟩, hr⟩ hu htr _ => ⟨ho, hfr, hgt, i, hi, htr _ _ _ hg, assocSliceR_upd hu hWa hr⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      (fun i s ⟨_, _, ⟨cc, hg⟩, _⟩ j hj hji => ⟨_, _, _, hg, by
          simp -implicitDefEqProofs only [F, keyed_length] at hj
          rw [keyed_getElem? _ _ _ hj]
          simp -implicitDefEqProofs only [F, keyed, carryV, List.getElem?_map, List.getElem?_range', hj, ↓reduceIte, List.getElem_map,
            List.getElem_range', Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Nat.zero_add]
          simp -implicitDefEqProofs only [Nat.one_mul]; exact ⟨trivial, carryV_of_le gv hK (by omega)⟩⟩)
      ⟨rfl, rfl, ⟨0, by rw [carryV_zero]; exact hh1⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
      (by
        intro i hil s v ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        have hiK : i * K < L := (lt_sliceLen_iff hK).1 hil
        have hR0 := hR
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
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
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
        have hlt' : Ex.lookup "t" = .int t := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hstop : (Value.bool (decide (g 0 > t))).truthy = true → g 0 > t := by
          intro h; generalize hb : decide (g 0 > t) = b at h
          cases b
          · exact absurd h (by decide)
          · exact of_decide_eq_true hb
        have hgo : (Value.bool (decide (g 0 > t))).truthy = false → 0 < i + 1 → ¬ g 0 > t := by
          intro h _; generalize hb : decide (g 0 > t) = b at h
          cases b
          · exact of_decide_eq_false hb
          · exact absurd h (by decide)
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
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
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
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = ha)) rfl _, ?_,
            fun h => ⟨ho, ?_, hstop h, i, hm, ⟨cc, ?_⟩, assocSliceR_upd (HeapUpd.set (W := (· = ha)) rfl _) hWa hR0⟩,
            fun h => ⟨ho, ?_, ⟨cc, ?_⟩, hgo h⟩⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨keyed (carryV gv K (i + 1)) 0 L, by rw [← hins]; simp [hashGet, hsl] <;> rfl, by simp⟩
          · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
          · show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [hins]; simp [hashGet, hsl]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i * K + K ∧ i * K + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, RubyM.pure_run, bindO_ok]
          simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw', lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, var_run, hlt']
          rw [show gv 0 = .int (g 0) from rfl, binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          left
          have hsame : keyed (carryV gv K (i + 1)) 0 L = keyed (carryV gv K i) 0 L := by
            apply keyed_congr
            intro j _ hj
            rw [carryV_succ gv hK, if_neg (by omega)]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _,
            fun h => ⟨ho, ?_, hstop h, i, hm, ⟨cc, by rw [hsame]; exact hgs⟩, hR0⟩,
            fun h => ⟨ho, ?_, ⟨cc, by rw [hsame]; exact hgs⟩, hgo h⟩⟩
          all_goals show restoreVars E0 ["s", "x"] Ex :: st.frames = E0 :: st.frames
          all_goals rw [hres])
    have hfin : ∀ H, HashShape ha H1 H → ∀ cc X, hashGet H ha = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ hh1
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    have hS0 : 0 < sliceLen L K := (lt_sliceLen_iff hK).2 (by omega)
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hall⟩ | ⟨v, rfl, -, -, hB, ho, hfr, hgt, i, hi, ⟨cc, hg⟩, hr⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ hsr _ _ hg
      subst h0
      rw [carryV_end _ hK] at hg
      exact ⟨.nil, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inr ⟨hall hS0, rfl, hg⟩⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      have hi0 : i = 0 := Nat.eq_zero_of_not_pos (fun h => hi h hgt)
      subst hi0
      refine ⟨v, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, .inl ⟨hgt, ?_, hg⟩⟩
      simpa [H1] using hr
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashSliceConsFindRewrite.«carry_find») rfl rfl hb, ho, hspec⟩

/-! ### 見つけた窓・区切りを組の列として読む -/

/-- **`cycle_find` が返す窓の組**: `cycle_find_call` の窓をヒープから組の列に読み戻すと（`readPairs`）、キー `i, i + 1, …,
i + K - 1` と、キー `j` の値 `g (j % K)`（はじめの `K` 個を繰り返した値）の組の列になる。 -/
theorem cycle_find_pairs (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hKL : K ≤ L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table cfrMs (kk + 8) "cycle_find" [.ref "Hash" ha, .int K, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ (∀ i < L + 1 - K, cycGt g K t i = false) ∧
          hashGet st'.heap ha = some (keyed (fun j => .int (g (j % K))) 0 L, d, 0)) ∨
        ∃ i < L + 1 - K, (∀ j < i, cycGt g K t j = false) ∧ cycGt g K t i = true ∧
          hashGet st'.heap ha = some (keyed (stageV (fun j => .int (g j)) K (i + 1)) 0 L, d, 0) ∧
          readPairs st'.heap r = some (keyed (fun j => .int (g (j % K))) i K)) := by
  obtain ⟨r, st', hr, ho, hs⟩ := cycle_find_call kk ha g L K t d c st hh hK hKL hL hfuel
  refine ⟨r, st', hr, ho, ?_⟩
  rcases hs with hs | ⟨i, hi, h1, h2, h3, h4⟩
  · exact .inl hs
  · refine .inr ⟨i, hi, h1, h2, h3, ?_⟩
    rw [assocConsR_readPairs h4]
    simp -implicitDefEqProofs only [keyed]
    rw [range'_map_drop_take, Nat.min_eq_left (by omega), Nat.zero_add]

/-- **`carry_find` が返す区切りの組**: `carry_find_call` で見つけた最初の区切りを組の列に読み戻すと、キー `0, 1, …` と元の値
`g j` の組の、はじめの `min K L` 個になる（最初の区切りは書き換えの前に読む）。 -/
theorem carry_find_pairs (kk ha : Nat) (g : Nat → Int) (L K : Nat) (t : Int) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (g j)) 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hL0 : 0 < L)
    (hL : 2 * L < 2 ^ 62) (hfuel : L < c.fuel) :
    ∃ r st', table cfrMs (kk + 8) "carry_find" [.ref "Hash" ha, .int K, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((g 0 > t ∧ readPairs st'.heap r = some (keyed (fun j => .int (g j)) 0 (min K L)) ∧
          hashGet st'.heap ha = some (keyed (carryV (fun j => .int (g j)) K 1) 0 L, d, 0)) ∨
        (¬ g 0 > t ∧ r = .nil ∧ hashGet st'.heap ha = some (keyed (fun j => .int (g (carryIdx K j))) 0 L, d, 0))) := by
  obtain ⟨r, st', hr, ho, hs⟩ := carry_find_call kk ha g L K t d c st hh hK hK' hL0 hL hfuel
  refine ⟨r, st', hr, ho, ?_⟩
  rcases hs with ⟨h1, h2, h3⟩ | hs
  · refine .inl ⟨h1, ?_, h3⟩
    rw [assocSliceR_readPairs h2]
    simp -implicitDefEqProofs only [keyed, Nat.zero_mul]
    rw [range'_map_drop_take, Nat.zero_add, Nat.sub_zero]
    refine congrArg some (List.map_congr_left fun j hj => ?_)
    have hjK : j < K := by simp [List.mem_range'] at hj; omega
    have : carryIdx K j = j := by
      unfold carryIdx; split
      · rename_i h; rw [Nat.mod_eq_of_lt hjK] at h; omega
      · rfl
    simp [this]
  · exact .inr hs

end SpinelSem.Specs.HashSliceConsFindRewrite
