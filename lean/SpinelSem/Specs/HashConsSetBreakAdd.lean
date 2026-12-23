import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashConsSetBreakAdd
import SpinelSem.Specs.HashSliceSetBreakAdd

/-!
# tests/programs/hash_cons_set_break_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashConsSetBreakAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashConsSetBreakAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashConsSetBreakAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashConsSetBreakAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_cons_set_break_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashConsSetBreakAdd.program =
      { stdout := "2\n{0 => 0, 1 => 1, 2 => 7, 3 => 8, 4 => 9, -1 => 2}\n0\n{0 => 3, 1 => 4, -1 => 0}\n2\n{0 => 0, 1 => 1, 2 => 3, 3 => 4, -1 => 2}\n2\n{0 => 0, 1 => 1, 2 => 3, -1 => 2}\n0\n{0 => 6, 1 => 7, -1 => 0}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update keyed_congr hash_set_existing)
open SpinelSem.Specs.HashSliceTail (keyed_getElem)
open SpinelSem.Specs.HashSliceSetBreakAdd (keyed_lookup_neg)

/-- hash_cons_set_break_add.rb のメソッド表。 -/
def csMs : Methods := [HashConsSetBreakAdd.«cons_set_break_add»]

theorem csMs_nodef : NoDef csMs "Hash#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 既にあるキーを書き換えてから `break` で抜け、そのあと新しいキーを足す（`each_cons` 版）

`cons_set_break_add(h, k, m)` は `h.each_cons(k) { |w| break if c >= m; h[w[0][0]] = c; c += 1 }` のあとに `h[-1] = c` を
実行して `c` を返す。キーが `0, 1, …, L - 1` の Hash では、`j` 番目の窓の最初のキーは `j` なので、前から `m` 個の窓がそれぞれ
キー `j` の値を `j` に書き換え（既にあるキーなので RuntimeError にならない）、`m` 番目の窓で `break` で抜ける。`each_cons` には
満ちていない窓がないので、`hash_each_cons_mut` の `Q`（`break` で抜けたとき）と、回し切ったときの2通りだけを考えればよい。
`j` 番目の窓を渡すまでに読む組は `j + k - 1` 番目までで、書き換えたキー（`j` より前）はもう読み終えているから、読む組の列は
元の Hash のままになる。どちらの終わり方でも Hash の「動いている `each` の数」は 0 に戻るので、`h[-1] = c` は新しいキーを足せる。
-/

/-- 前から `j` 個のキーの値を、キーと同じ数に書き換えたもの。 -/
def idxV (f : Nat → Value) (j x : Nat) : Value := if x < j then .int (x : Int) else f x

theorem idxV_zero (f : Nat → Value) : idxV f 0 = f := by
  funext x; simp [idxV]

theorem idxV_set (f : Nat → Value) (L j : Nat) :
    keyed (fun y => if y = j then .int (j : Int) else idxV f j y) 0 L = keyed (idxV f (j + 1)) 0 L :=
  keyed_congr (fun y _ _ => by
    by_cases hy : y = j
    · subst hy
      rw [ite_eq_left rfl]
      unfold idxV
      rw [ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right hy]
      unfold idxV
      by_cases h : y < j
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)])

/-- **`cons_set_break_add` の仕様（回し切る場合も含めて）**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が
`f j`（`keyed f 0 L`）、既定値 `d`、回している `each` がない（数が 0）とき、`cons_set_break_add(h, K, m)`（`0 < K`）は、窓の数
`L + 1 - K`（`L < K` なら 0）と `m` の小さいほう `M` を返す。Hash は前から `M` 個のキー `j` の値が `j` に書き換わり（`idxV`）、
最後に新しいキー `-1` に `M` が足される。回している `each` の数は 0 に戻る。出力と既定値は変えない。`m` 番目の窓で `break` で
抜ける場合（`m < L + 1 - K`）も、`break` せずに回し切る場合も、そのあとの Hash に新しいキーを足せる。前提は、`K < 2^62`
（`each_cons` の引数の範囲）、`L < 2^62`（数が Integer に収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem cons_set_break_add_min_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hL : L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table csMs (kk + 4) "cons_set_break_add" [.ref "Hash" ha, .int K, .int m] c st =
        (.ok (.int (min m (L + 1 - K) : Nat)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (idxV f (min m (L + 1 - K))) 0 L ++
        [(.int (-1), .int (min m (L + 1 - K) : Nat))], d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  obtain ⟨M, hM⟩ : ∃ M, M = min m (L + 1 - K) := ⟨_, rfl⟩
  rw [← hM]
  let Et : Nat → Env := fun j => [("c", .int j), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
  have hb : ∃ S2, denote (table csMs (kk + 3)) HashConsSetBreakAdd.«cons_set_break_add».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int M), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (keyed (idxV f M) 0 L ++ [(.int (-1), .int M)], d, 0) := by
    rw [HashConsSetBreakAdd.Code.«cons_set_break_add_eq»]
    simp -implicitDefEqProofs only [HashConsSetBreakAdd.Code.«cons_set_break_add», RubyM.bind_run, var_run]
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
    -- 窓を渡しているあいだ、動いている each の数は 1
    let J : Nat → St → Prop := fun j s => j ≤ m ∧ s.out = st.out ∧ s.frames = Et j :: st.frames ∧
      hashGet s.heap ha = some (keyed (idxV f j) 0 L, d, 1)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ m < L + 1 - K ∧ s.out = st.out ∧
      s.frames = Et m :: st.frames ∧ hashGet s.heap ha = some (keyed (idxV f m) 0 L, d, 1)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := keyed f 0 L) (n := K)
      csMs_nodef hK hK' (by simp; omega) (by simp) hal (fun j hj hja => by omega)
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q
      (HeapUpd.refl _ _) hh (fun i s e h => h)
      (fun i s t h => ⟨h.1, h.2.1, h.2.2.1, hashGet_append_left h.2.2.2⟩)
      ⟨Nat.zero_le _, rfl, rfl, by rw [idxV_zero]; simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, _, hg⟩
        simp -implicitDefEqProofs only [keyed_length] at hi
        refine ⟨_, _, _, hg, by simp [keyed_length], ?_⟩
        rw [keyed_getElem? _ _ _ hi, keyed_getElem]
        simp [idxV]
        omega)
      (by
        intro j hj s v ⟨hjm, ho, hfr, hg⟩ _ hR
        simp -implicitDefEqProofs only [keyed_length] at hj
        obtain ⟨q, ps, p0, hvq, hqg, hw0, hjt, hp0g⟩ := assocConsR_at (t := 0) hR hK
        subst hvq
        replace hw0 : arrIndex ps (0 : Int) = .ref "Array" p0 := by simpa using hw0
        simp -implicitDefEqProofs only [keyed_length, Nat.add_zero] at hjt hp0g
        rw [keyed_getElem] at hp0g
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
            RubyM.pure_run, var_run, hlh', hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp -implicitDefEqProofs only [bindO_ok, hw0, dispatch_array]
          rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, hlc, dispatch_hash]
          have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int (j : Int)) = true :=
            fun es => hashKeyIn_of_ok es rfl
          rw [hash_set_existing (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlc, lit_run hone]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
          simp -implicitDefEqProofs only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, by omega, ho, ?_, ?_⟩
          · show restoreVars (Et j) ["w"] (Es.set "c" _) :: st.frames = Et (j + 1) :: st.frames
            simp [restoreVars, Es, Et, Env.set, List.filter, List.lookup]
          · have hins : hashInsert (keyed (idxV f j) 0 L) (Value.int (j : Int)) (.int (j : Int)) =
                keyed (idxV f (j + 1)) 0 L := by
              rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ j ∧ j < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
              exact idxV_set f L j
            rw [hins]
            simp [hashGet, hsl])
    simp -implicitDefEqProofs only [keyed_length] at hcase
    -- どの終わり方でも、each_cons のあとは c が M、Hash は前から M 個のキーを書き換えて each の数が 0
    have hcall : ∃ v0 o H, callBlockO (table csMs (kk + 3) (blockName "Hash#each_cons") [.ref "Hash" ha, .int K]
          { c with blk := some Y }) ⟨Et 0, st.out, st.heap, st.frames⟩ = (.ok v0, ⟨Et M, o, H, st.frames⟩) ∧
        o = st.out ∧ hashGet H ha = some (keyed (idxV f M) 0 L, d, 0) := by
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
    have hins : hashInsert (keyed (idxV f M) 0 L) (Value.int (-1)) (.int M) =
        keyed (idxV f M) 0 L ++ [(.int (-1), .int M)] := by
      rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup_neg _ _ _ _ (by decide)]
      rfl
    rw [hins]
    have hlt := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg2)).1
    simp -implicitDefEqProofs only [hashGet]; rw [List.getElem?_set_self hlt]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashConsSetBreakAdd.«cons_set_break_add») rfl rfl hb, ho, hag⟩

/-- **`cons_set_break_add` の仕様（`break` で抜ける場合）**: `cons_set_break_add_min_call` の、`m + K ≤ L` の場合。前から `m` 個の
窓のキーを書き換えて `m` 番目の窓で `break` で抜け、`m` を返す。 -/
theorem cons_set_break_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hmL : m + K ≤ L) (hL : L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table csMs (kk + 4) "cons_set_break_add" [.ref "Hash" ha, .int K, .int m] c st = (.ok (.int m), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (idxV f m) 0 L ++ [(.int (-1), .int m)], d, 0) := by
  have hmS : min m (L + 1 - K) = m := Nat.min_eq_left (by omega)
  have := cons_set_break_add_min_call kk ha f L d K m c st hh hK hK' hL hfuel
  rw [hmS] at this
  exact this

/-- **`cons_set_break_add` の仕様（回し切る場合）**: `cons_set_break_add_min_call` の、`L + 1 ≤ m + K` の場合。`break` せずにすべての
窓（`L + 1 - K` 個）の最初のキーを書き換えて回し切り、そのあと新しいキー `-1` を足して窓の数を返す。要素が `K` 個より少なければ
窓はなく、Hash は書き換わらずにキー `-1` に 0 が足される。 -/
theorem cons_set_full_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hmL : L + 1 ≤ m + K) (hL : L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table csMs (kk + 4) "cons_set_break_add" [.ref "Hash" ha, .int K, .int m] c st =
        (.ok (.int (L + 1 - K : Nat)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (idxV f (L + 1 - K)) 0 L ++ [(.int (-1), .int (L + 1 - K : Nat))], d, 0) := by
  have hmS : min m (L + 1 - K) = L + 1 - K := Nat.min_eq_right (by omega)
  have := cons_set_break_add_min_call kk ha f L d K m c st hh hK hK' hL hfuel
  rw [hmS] at this
  exact this

end SpinelSem.Specs.HashConsSetBreakAdd
