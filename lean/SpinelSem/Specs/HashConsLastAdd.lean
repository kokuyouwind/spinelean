import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashConsLastAdd
import SpinelSem.Specs.HashConsSetBreakAdd
import SpinelSem.Specs.HashSliceConsLookupHash

/-!
# tests/programs/hash_cons_last_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashConsLastAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashConsLastAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashConsLastAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashConsLastAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_cons_last_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashConsLastAdd.program =
      { stdout := "4\n{0 => 5, 1 => 5, 2 => 6, 3 => 7, 4 => 8, -1 => 4}\n2\n{0 => 1, 1 => 2, 2 => 1, 3 => 2, 4 => 5, 5 => 6, -1 => 2}\n0\n{0 => 3, 1 => 4, -1 => 0}\n0\n{0 => 6, 1 => 7, -1 => 0}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update keyed_congr hash_set_existing)
open SpinelSem.Specs.HashSliceTail (keyed_getElem)
open SpinelSem.Specs.HashSliceSetBreakAdd (keyed_lookup_neg)
open SpinelSem.Specs.HashSliceConsLookupHash (arrIndex_neg_one)

/-- hash_cons_last_add.rb のメソッド表。 -/
def clMs : Methods := [HashConsLastAdd.«cons_last_add»]

theorem clMs_nodef : NoDef clMs "Hash#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 窓の最後のキーを書き換えても、後の窓は読んだときの値のまま

`cons_last_add(h, k, m)` は `h.each_cons(k) { |w| break if c >= m; h[w[-1][0]] = w[0][1]; c += 1 }` のあとに `h[-1] = c` を実行して
`c` を返す。キーが `0, 1, …, L - 1` の Hash では、`j` 番目の窓の最後のキーは `j + k - 1` で、そのキーの値を窓の最初の組の値に
書き換える。`each_cons` は組を読んだときに配列 `[k, v]` にして窓にためるので、`j + k - 1` 番目の組は書き換える前に読み終えていて、
後の窓（`j + 1` 番目から `j + k - 1` 番目）に入るのは書き換える前の値になる。だから `w[0][1]` はいつも元の値 `f j` で、Hash の値は
元の値を `k - 1` だけ後ろにずらしたもの（`shV`）になる。書き換えた値を後の窓が読むなら、値ははじめの `k - 1` 個の繰り返しになるはず
だった。`hash_each_cons_mut` の読む組の列 `F` は元の Hash のまま（`keyed f 0 L`）で、`hread` は「`i` 番目の組を読むときには、
まだ `i` 番目のキーを書き換えていない」ことを言う。どちらの終わり方でも each の数は 0 に戻るので、`h[-1] = c` は新しいキーを足せる。
-/

/-- 前から `j` 個の窓が最後のキーを書き換えたあとの値: キー `x` が `k - 1 ≤ x < j + k - 1` なら `f (x - (k - 1))`、ほかは `f x`。 -/
def shV (f : Nat → Value) (K j x : Nat) : Value := if K ≤ x + 1 ∧ x + 1 < j + K then f (x + 1 - K) else f x

theorem shV_zero (f : Nat → Value) (K : Nat) : shV f K 0 = f := by
  funext x; simp -implicitDefEqProofs only [shV]; rw [ite_eq_right (by omega)]

theorem shV_set (f : Nat → Value) (K L j : Nat) (hK : 0 < K) :
    keyed (fun y => if y = j + K - 1 then f j else shV f K j y) 0 L = keyed (shV f K (j + 1)) 0 L :=
  keyed_congr (fun y _ _ => by
    by_cases hy : y = j + K - 1
    · subst hy
      rw [ite_eq_left rfl]
      unfold shV
      rw [ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right hy]
      unfold shV
      by_cases h : K ≤ y + 1 ∧ y + 1 < j + K
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)])

/-- 窓の最初と最後の組: `j` 番目の窓 `v` は配列 `ps` で、`ps[0]` と `ps[-1]` はそれぞれ `j` 番目と `j + n - 1` 番目の組の配列。 -/
theorem assocConsR_ends {es : List (Value × Value)} {n L0 j : Nat} {H : Heap} {v : Value}
    (hr : assocConsR es n L0 j H v) (hn : 0 < n) :
    ∃ q ps p0 p1, v = .ref "Array" q ∧ arrGet H q = some ps ∧ arrIndex ps 0 = .ref "Array" p0 ∧
      arrIndex ps (-1) = .ref "Array" p1 ∧ ∃ hj : j + (n - 1) < es.length,
      arrGet H p0 = some [es[j].1, es[j].2] ∧ arrGet H p1 = some [es[j + (n - 1)].1, es[j + (n - 1)].2] := by
  obtain ⟨q, ps, p0, hv, hg, h0, hj0, hg0⟩ := assocConsR_at (t := 0) hr hn
  obtain ⟨q1, ps1, p1, hv1, hg1, h1, hj1, hg1'⟩ := assocConsR_at (t := n - 1) hr (by omega)
  obtain ⟨q2, ps2, hv2, -, hg2, hl2, -⟩ := hr
  rw [hv] at hv1 hv2
  cases hv1; cases hv2
  rw [hg] at hg1 hg2
  cases hg1; cases hg2
  refine ⟨q, ps, p0, p1, hv, hg, h0, ?_, hj1, by simpa using hg0, hg1'⟩
  rw [arrIndex_neg_one ps (by omega), ← arrIndex_of_lt ps (by omega)]
  rw [hl2]
  exact h1

/-- **`cons_last_add` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が `f j`（`keyed f 0 L`）、既定値 `d`、
回している `each` がない（数が 0）とき、`cons_last_add(h, K, m)`（`0 < K`）は、窓の数 `L + 1 - K`（`L < K` なら 0）と `m` の小さいほう
`M` を返す。Hash は前から `M` 個の窓の最後のキー `j + K - 1` の値が `f j`（書き換える前の値）になり（`shV`）、最後に新しいキー `-1` に
`M` が足される。回している `each` の数は 0 に戻る。出力と既定値は変えない。前提は、`K < 2^62`（`each_cons` の引数の範囲）、
`L < 2^62`（数が Integer に収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem cons_last_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hL : L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table clMs (kk + 4) "cons_last_add" [.ref "Hash" ha, .int K, .int m] c st =
        (.ok (.int (min m (L + 1 - K) : Nat)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (shV f K (min m (L + 1 - K))) 0 L ++
        [(.int (-1), .int (min m (L + 1 - K) : Nat))], d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  obtain ⟨M, hM⟩ : ∃ M, M = min m (L + 1 - K) := ⟨_, rfl⟩
  rw [← hM]
  let Et : Nat → Env := fun j => [("c", .int j), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
  have hb : ∃ S2, denote (table clMs (kk + 3)) HashConsLastAdd.«cons_last_add».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int M), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (keyed (shV f K M) 0 L ++ [(.int (-1), .int M)], d, 0) := by
    rw [HashConsLastAdd.Code.«cons_last_add_eq»]
    simp -implicitDefEqProofs only [HashConsLastAdd.Code.«cons_last_add», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "c"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    simp -implicitDefEqProofs only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun j s => j ≤ m ∧ s.out = st.out ∧ s.frames = Et j :: st.frames ∧
      hashGet s.heap ha = some (keyed (shV f K j) 0 L, d, 1)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ m < L + 1 - K ∧ s.out = st.out ∧
      s.frames = Et m :: st.frames ∧ hashGet s.heap ha = some (keyed (shV f K m) 0 L, d, 1)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    have hneg : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := keyed f 0 L) (n := K)
      clMs_nodef hK hK' (by simp; omega) (by simp) hal (fun j hj hja => by omega)
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q
      (HeapUpd.refl _ _) hh (fun i s e h => h)
      (fun i s t h => ⟨h.1, h.2.1, h.2.2.1, hashGet_append_left h.2.2.2⟩)
      ⟨Nat.zero_le _, rfl, rfl, by rw [shV_zero]; simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, _, hg⟩
        simp -implicitDefEqProofs only [keyed_length] at hi
        refine ⟨_, _, _, hg, by simp [keyed_length], ?_⟩
        rw [keyed_getElem? _ _ _ hi, keyed_getElem]
        simp -implicitDefEqProofs only [shV]
        rw [ite_eq_right (by omega)])
      (by
        intro j hj s v ⟨hjm, ho, hfr, hg⟩ _ hR
        simp -implicitDefEqProofs only [keyed_length] at hj
        obtain ⟨q, ps, p0, p1, hvq, hqg, hw0, hw1, hjt, hp0g, hp1g⟩ := assocConsR_ends hR hK
        subst hvq
        simp -implicitDefEqProofs only [keyed_length] at hjt
        rw [keyed_getElem] at hp0g
        rw [keyed_getElem] at hp1g
        dsimp only at hp0g hp1g
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et j) ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = (Et j).set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Es := (Et j).set "w" (.ref "Array" q)
        have hls : Es.lookup "w" = .ref "Array" q := by simp [Es, Et, Env.set, Env.lookup]
        have hlc : Es.lookup "c" = .int j := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Es.lookup "m" = .int m := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
        have hlh' : Es.lookup "h" = .ref "Hash" ha := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hbind, show (Et j).set "w" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp -implicitDefEqProofs only [liftE, bindO_ok]
        by_cases hge : (j : Int) ≥ (m : Int)
        · right; left
          have hjm' : j = m := by omega
          simp -implicitDefEqProofs only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, by omega, ho, ?_, hg ▸ by rw [hjm']⟩⟩
          show restoreVars (Et j) ["w"] Es :: st.frames = Et m :: st.frames
          rw [← hjm']
          simp [restoreVars, Es, Et, Env.set, List.filter, List.lookup]
        · left
          have hjm' : j < m := by omega
          have hc1 : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
          simp -implicitDefEqProofs only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlh', hls, lit_run (fits_zero' c.mode), lit_run hneg, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw1, dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp1g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, hls, dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((j + (K - 1) : Nat) : Int)) = true :=
            fun es => hashKeyIn_of_ok es rfl
          rw [hash_set_existing (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlc]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, by omega, ho, ?_, ?_⟩
          · show restoreVars (Et j) ["w"] (Es.set "c" _) :: st.frames = Et (j + 1) :: st.frames
            simp [restoreVars, Es, Et, Env.set, List.filter, List.lookup]
          · have hins : hashInsert (keyed (shV f K j) 0 L) (Value.int ((j + (K - 1) : Nat) : Int)) (f j) =
                keyed (shV f K (j + 1)) 0 L := by
              rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ j + (K - 1) ∧ j + (K - 1) < 0 + L by omega), Option.isSome_some, ite_eq_left rfl,
                keyed_update]
              rw [show j + (K - 1) = j + K - 1 by omega]
              exact shV_set f K L j hK
            rw [hins]
            simp [hashGet, hsl])
    simp -implicitDefEqProofs only [keyed_length] at hcase
    have hcall : ∃ v0 o H, callBlockO (table clMs (kk + 3) (blockName "Hash#each_cons") [.ref "Hash" ha, .int K]
          { c with blk := some Y }) ⟨Et 0, st.out, st.heap, st.frames⟩ = (.ok v0, ⟨Et M, o, H, st.frames⟩) ∧
        o = st.out ∧ hashGet H ha = some (keyed (shV f K M) 0 L, d, 0) := by
      rcases hcase with ⟨v', s1, rfl, -, ⟨hjm, ho, hfr, hg1⟩, rfl⟩ | ⟨e, s1, rfl, ⟨rfl, hmL, ho, hfr, hg1⟩, rfl⟩
      · have hMv : M = L + 1 - K := by omega
        rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
        have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
        have hs1 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        rw [hMv]
        exact ⟨_, _, _, hcb, ho, by simp [hashGet, hs1]⟩
      · have hMv : M = m := by omega
        rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
        have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
        have hs1 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        rw [hMv]
        exact ⟨_, _, _, hcb, ho, by simp [hashGet, hs1]⟩
    obtain ⟨v0, o, H, hcb, ho, hg2⟩ := hcall
    erw [hcb]
    have hlh2 : (Et M).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlc2 : (Et M).lookup "c" = .int M := by simp [Et, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)), hlh2, hlc2, dispatch_hash]
    rw [hash_set (st := { env := Et M, out := o, heap := H, frames := st.frames }) hg2 rfl (Value.int M)]
    simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlc2]
    refine ⟨_, rfl, ho, ?_⟩
    have hins : hashInsert (keyed (shV f K M) 0 L) (Value.int (-1)) (.int M) =
        keyed (shV f K M) 0 L ++ [(.int (-1), .int M)] := by
      rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup_neg _ _ _ _ (by decide)]
      rfl
    rw [hins]
    have hlt := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg2)).1
    simp -implicitDefEqProofs only [hashGet]; rw [List.getElem?_set_self hlt]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashConsLastAdd.«cons_last_add») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashConsLastAdd
