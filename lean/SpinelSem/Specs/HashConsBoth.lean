import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashConsBoth
import SpinelSem.Specs.HashConsLastAdd

/-!
# tests/programs/hash_cons_both.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashConsBoth.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashConsBoth.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashConsBoth.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashConsBoth

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_cons_both.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashConsBoth.program =
      { stdout := "{0 => 1, 1 => 2, 2 => 3, 3 => 5, 4 => 8, 5 => 8}\n{0 => 3, 1 => 4, 2 => 6, 3 => 9, 4 => 13, 5 => 9, 6 => 13}\n{0 => 3, 1 => 6, 2 => 12, 3 => 24}\n{0 => 5, 1 => 5}\n{0 => 4}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update keyed_congr hash_set_existing)
open SpinelSem.Specs.HashSliceTail (keyed_getElem)
open SpinelSem.Specs.HashConsLastAdd (assocConsR_ends)

/-- hash_cons_both.rb のメソッド表。 -/
def cbMs : Methods := [HashConsBoth.«cons_both»]

theorem cbMs_nodef : NoDef cbMs "Hash#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 読み終えた組とまだ読んでいない組の両方を書き換える

`cons_both(h, k)` は `h.each_cons(k) { |w| x = w[-1][0]; h[w[0][0]] = w[-1][1]; h[x + 1] = w[0][1] + w[-1][1] if h.key?(x + 1) }; h`。
キーが `0, 1, …, L - 1` の Hash で、`j` 番目の窓は組 `j`〜`j + k - 1` を読んだときの値でできている。ブロックは読み終えた組 `j` の値を
書き換え（後の窓には入らない）、まだ読んでいない組 `j + k` の値を書き換える（`j + k` 番目の組はその後に読むので後の窓に入る）。
だから窓に入る値は `gv`（`k` 個前と1つ前の和、`k = 2` ならフィボナッチ数）で、`hash_each_cons_mut` の読む組の列 `F` は
`keyed (gv f K) 0 L` になる。`i` 個の窓を渡したあとの値は `stV`: `i` より前は読み終えた組の書き換え `gv (x + K - 1)`、
`i`〜`i + K - 1` はまだ読む前の `gv x`、その先は元の値。
-/

/-- 窓に入る値: はじめの `K` 個は元の値 `f j`、その先は `K` 個前と1つ前の和。 -/
def gv (f : Nat → Int) (K : Nat) (j : Nat) : Int :=
  if _h : j < K ∨ K = 0 then f j else gv f K (j - K) + gv f K (j - 1)
termination_by j
decreasing_by all_goals omega

theorem gv_lt (f : Nat → Int) (K j : Nat) (h : j < K) : gv f K j = f j := by
  rw [gv]; rw [dite_eq_left (.inl h)]

theorem gv_ge (f : Nat → Int) (K j : Nat) (hK : 0 < K) (h : K ≤ j) : gv f K j = gv f K (j - K) + gv f K (j - 1) := by
  rw [gv]; rw [dite_eq_right (by omega)]

/-- `i` 個の窓を渡したあとのキー `x` の値。 -/
def stV (f : Nat → Int) (K i x : Nat) : Value :=
  .int (if x < i then gv f K (x + K - 1) else if x < i + K then gv f K x else f x)

/-- 回し切ったあとのキー `x` の値: 窓の最初になった組（`x + K ≤ L`）は `gv (x + K - 1)`、ほかは `gv x`。 -/
def finV (f : Nat → Int) (K L x : Nat) : Value := .int (if x + K ≤ L then gv f K (x + K - 1) else gv f K x)

theorem stV_zero (f : Nat → Int) (K L : Nat) :
    keyed (stV f K 0) 0 L = keyed (fun j => .int (f j)) 0 L :=
  keyed_congr (fun x _ _ => by
    simp -implicitDefEqProofs only [stV]
    by_cases h : x < K
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), gv_lt _ _ _ h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)])

theorem stV_fin (f : Nat → Int) (K L : Nat) :
    keyed (stV f K (L + 1 - K)) 0 L = keyed (finV f K L) 0 L :=
  keyed_congr (fun x _ hx => by
    simp -implicitDefEqProofs only [stV, finV]
    by_cases h : x + K ≤ L
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
      by_cases h2 : x < L + 1 - K + K
      · rw [ite_eq_left h2]
      · omega)

theorem ne_of_arrGet_hashGet {H : Heap} {q a : Nat} {ps : List Value} {es : List (Value × Value)} {d : Value} {n : Nat}
    (h1 : arrGet H q = some ps) (h2 : hashGet H a = some (es, d, n)) : a ≠ q := by
  rintro rfl
  have := heap_of_hashGet h2
  simp [arrGet, this] at h1

/-- **`cons_both` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が整数 `f j`、既定値 `d`、動いている `each` の
数 `m` のとき、`cons_both(h, K)`（`0 < K`）は Hash の値を `finV` に書き換えて、その Hash を返す。`finV` は、窓の最初になった組
（`j + K ≤ L`）が `gv (j + K - 1)`、ほかが `gv j`。`gv` ははじめの `K` 個が `f j`、その先が `gv (j - K) + gv (j - 1)`。キー・既定値・
`each` の数と出力は変えない。前提は、`L < 2^62`・`K < 2^62`（キーと `each_cons` の引数が Integer に収まる）、窓に入る値 `gv j`
（`j < L`）が Integer に収まること、`L` が繰り返しの上限より小さいこと。 -/
theorem cons_both_call (kk ha : Nat) (f : Nat → Int) (L : Nat) (d : Value) (m K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed (fun j => .int (f j)) 0 L, d, m)) (hK : 0 < K) (hK' : K < 2 ^ 62)
    (hL : L < 2 ^ 62) (hg : ∀ j, j < L → Fits c.mode (gv f K j)) (hfuel : L < c.fuel) :
    ∃ st', table cbMs (kk + 4) "cons_both" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (finV f K L) 0 L, d, m) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let F := keyed (fun j => .int (gv f K j)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table cbMs (kk + 3)) HashConsBoth.«cons_both».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ha), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (keyed (finV f K L) 0 L, d, m) := by
    rw [HashConsBoth.Code.«cons_both_eq»]
    simp -implicitDefEqProofs only [HashConsBoth.Code.«cons_both», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ha = some (keyed (stV f K i) 0 L, d, m + 1)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (W := (· = ha)) (k := kk) (a := ha) (h := st.heap) (F := F)
      cbMs_nodef hK hK' (by simp [F]; omega) (by simp [F]) hal (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J (fun _ _ => False)
      (HeapUpd.refl _ _) hh (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, hashGet_append_left h.2.2⟩)
      ⟨rfl, rfl, by rw [stV_zero f K L]; simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, hgs⟩
        refine ⟨_, _, _, hgs, by simp [F, keyed_length], ?_⟩
        simp -implicitDefEqProofs only [F, keyed_length] at hi
        rw [keyed_getElem? _ _ _ hi, keyed_getElem]
        simp -implicitDefEqProofs only [stV]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)])
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        simp -implicitDefEqProofs only [F, keyed_length] at hil
        obtain ⟨q, ps, p0, p1, hvq, hqg, hw0, hw1, hjt, hp0g, hp1g⟩ := assocConsR_ends hR hK
        subst hvq
        simp -implicitDefEqProofs only [F, keyed_length] at hjt
        rw [keyed_getElem] at hp0g
        rw [keyed_getElem] at hp1g
        dsimp only at hp0g hp1g
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Ew := E0.set "w" (.ref "Array" q)
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup]
        simp -implicitDefEqProofs only [hbind, show E0.set "w" (.ref "Array" q) = Ew from rfl, RubyM.bind_run, var_run, hlw, bindO_ok,
          lit_run hneg, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw1, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp1g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + (K - 1) : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + (K - 1) : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ (es : List (Value × Value)) (y : Nat), hashKeyIn es (.int (y : Int)) = true :=
          fun es y => hashKeyIn_of_ok es rfl
        simp -implicitDefEqProofs only [show Ew.set "x" (Value.int ((i + (K - 1) : Nat) : Int)) = Ex from rfl, hlh', hlw', bindO_ok,
          lit_run hone, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp -implicitDefEqProofs only [bindO_ok, hlw', dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp -implicitDefEqProofs only [bindO_ok, hw1, dispatch_array]
        rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp1g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
        rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _ i)
          (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
        simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
        -- 読み終えた組 i の書き換えのあと
        let es1 := hashInsert (keyed (stV f K i) 0 L) (Value.int (i : Int)) (.int (gv f K (i + (K - 1))))
        have hes1 : es1 = keyed (fun y => if y = i then Value.int (gv f K (i + (K - 1))) else stV f K i y) 0 L := by
          simp -implicitDefEqProofs only [es1]
          rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
            ite_eq_left (show 0 ≤ i ∧ i < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
        let H1 := s.heap.set ha (HeapObj.hash es1 d (m + 1))
        have hg1 : hashGet H1 ha = some (es1, d, m + 1) := by simp [H1, hashGet, hsl]
        have hsl1 : ha < H1.length := by simp [H1, hsl]
        have hqg1 : arrGet H1 q = some ps := by rw [arrGet_set_ne (ne_of_arrGet_hashGet hqg hgs)]; exact hqg
        have hp0g1 : arrGet H1 p0 = some [.int (i : Int), .int (gv f K i)] := by
          rw [arrGet_set_ne (ne_of_arrGet_hashGet hp0g hgs)]; exact hp0g
        have hp1g1 : arrGet H1 p1 = some [.int ((i + (K - 1) : Nat) : Int), .int (gv f K (i + (K - 1)))] := by
          rw [arrGet_set_ne (ne_of_arrGet_hashGet hp1g hgs)]; exact hp1g
        have hfx : Fits c.mode (((i + (K - 1) : Nat) : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        have hx1 : ((i + (K - 1) : Nat) : Int) + 1 = ((i + K : Nat) : Int) := by omega
        simp -implicitDefEqProofs only [hlx]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfx, hx1]
        simp -implicitDefEqProofs only [liftE, bindO_ok, hlh', dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) hg1 (hkin _ _)]
        simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, hes1, keyed_lookup]
        have hres : restoreVars E0 ["w", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        by_cases hlt : i + K < L
        · simp -implicitDefEqProofs only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, bindO_ok, lit_run hone]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfx, hx1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, hlw', lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hqg1]
          simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hp0g1, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, hlw', lit_run hneg, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hqg1]
          simp -implicitDefEqProofs only [bindO_ok, hw1, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) rfl hp1g1, arrIndex_pair_one]
          have hsum : gv f K i + gv f K (i + (K - 1)) = gv f K (i + K) := by
            rw [gv_ge f K (i + K) hK (by omega), show i + K - K = i by omega, show i + K - 1 = i + (K - 1) by omega]
          have hfs : Fits c.mode (gv f K i + gv f K (i + (K - 1))) := hsum ▸ hg (i + K) hlt
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfs, hsum]
          simp -implicitDefEqProofs only [liftE, bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := H1, frames := st.frames }) hg1 (hkin _ _)
            (by rw [hes1, hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, ?_, ho, ?_, ?_⟩
          · exact HeapUpd.trans (HeapUpd.set (W := (· = ha)) rfl _) (HeapUpd.set (W := (· = ha)) rfl _)
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · have hins : hashInsert es1 (Value.int ((i + K : Nat) : Int)) (.int (gv f K (i + K))) =
                keyed (stV f K (i + 1)) 0 L := by
              rw [hes1, hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ i + K ∧ i + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
              apply keyed_congr
              intro y _ _
              simp -implicitDefEqProofs only [stV]
              repeat' split
              all_goals first | rfl | omega | (congr 1; congr 1; omega)
            simp -implicitDefEqProofs only [St.setHeap]
            rw [hins]
            simp [hashGet, hsl1]
        · simp -implicitDefEqProofs only [show ¬ (0 ≤ i + K ∧ i + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run]
          simp -implicitDefEqProofs only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, ?_⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · have hsame : es1 = keyed (stV f K (i + 1)) 0 L := by
              rw [hes1]
              apply keyed_congr
              intro y _ hy
              simp -implicitDefEqProofs only [stV]
              repeat' split
              all_goals first | rfl | omega | (congr 1; congr 1; omega)
            rw [← hsame]
            exact hg1)
    simp -implicitDefEqProofs only [F, keyed_length] at hcase
    rcases hcase with ⟨v', s1, rfl, -, ⟨ho, hfr, hgs⟩, rfl⟩ | ⟨e, s1, rfl, hf, -⟩
    · rw [hashIterSet_heap (heap_of_hashGet hgs)] at hrun
      have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hs1 : ha < s1.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
      let Hf : Heap := s1.heap.set ha (HeapObj.hash (keyed (stV f K (L + 1 - K)) 0 L) d m)
      refine ⟨St.mk E0 s1.out Hf st.frames, ?_, ho, ?_⟩
      · simp [bindO, E0, Env.lookup, List.lookup, Hf]
      · simp [Hf, hashGet, hs1, stV_fin f K L]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashConsBoth.«cons_both») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashConsBoth
