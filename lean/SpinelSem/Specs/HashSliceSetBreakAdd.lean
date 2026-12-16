import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceSetBreakAdd
import SpinelSem.Specs.HashSliceFullAdd

/-!
# tests/programs/hash_slice_set_break_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceSetBreakAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceSetBreakAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceSetBreakAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceSetBreakAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_set_break_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceSetBreakAdd.program =
      { stdout := "1\n{0 => 0, 1 => 6, 2 => 7, 3 => 8, 4 => 9, -1 => 1}\n2\n{0 => 0, 1 => 6, 2 => 1, 3 => 8, 4 => 9, -1 => 2}\n0\n{0 => 3, 1 => 4, -1 => 0}\n2\n{0 => 0, 1 => 2, 2 => 1, -1 => 2}\n2\n{0 => 0, 1 => 2, 2 => 1, 3 => 4, -1 => 2}\n1\n{0 => 0, 1 => 7, -1 => 1}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashConsRewrite (keyed keyed_length keyed_getElem? keyed_lookup keyed_update keyed_congr hash_set_existing)
open SpinelSem.Specs.HashSliceTail (keyed_getElem)

/-- hash_slice_set_break_add.rb のメソッド表。 -/
def sbMs : Methods := [HashSliceSetBreakAdd.«slice_set_break_add»]

theorem sbMs_nodef : NoDef sbMs "Hash#each_slice&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 既にあるキーを書き換えてから `break` で抜け、そのあと新しいキーを足す

`slice_set_break_add(h, k, m)` は `h.each_slice(k) { |s| break if c >= m; h[s[0][0]] = c; c += 1 }` のあとに `h[-1] = c` を
実行して `c` を返す。キーが `0, 1, …, L - 1` の Hash（`m * k < L`）では、前から `m` 個の区切りがそれぞれ自分の最初のキー
`j * k` の値を `j` に書き換え（既にあるキーなので RuntimeError にならない）、`m` 番目の区切りで `break` で抜ける。`m` 番目の区切りは
満ちていることも、満ちていない最後の区切りのこともある。`hash_each_slice_mutL` の `Q`（満ちた区切りで抜けたとき。抜けたあと
`each` の数を戻す）と `Ql`（最後の区切りで抜けたとき。数は戻してから渡っている）の両方を使う。どちらでも抜けたあとの Hash の
「動いている `each` の数」は 0 に戻っているので、`h[-1] = c` は新しいキーを足せる（`hash_set`）。
-/

/-- 前から `j` 個の区切りの最初のキー（`K` の倍数）の値を区切りの番号に書き換えたもの。 -/
def cntV (f : Nat → Value) (K j x : Nat) : Value := if x % K = 0 ∧ x / K < j then .int ((x / K : Nat) : Int) else f x

theorem cntV_zero (f : Nat → Value) (K : Nat) : cntV f K 0 = f := by
  funext x; simp [cntV]

theorem cntV_self (f : Nat → Value) (K x : Nat) : cntV f K (x / K) x = f x := by
  simp [cntV]

theorem cntV_set (f : Nat → Value) (K L j : Nat) (hK : 0 < K) :
    keyed (fun y => if y = j * K then .int (j : Int) else cntV f K j y) 0 L = keyed (cntV f K (j + 1)) 0 L :=
  keyed_congr (fun y _ _ => by
    by_cases hy : y = j * K
    · subst hy
      rw [ite_eq_left rfl]
      unfold cntV
      rw [Nat.mul_div_cancel _ hK, ite_eq_left ⟨Nat.mul_mod_left _ _, Nat.lt_succ_self _⟩]
    · rw [ite_eq_right hy]
      unfold cntV
      have h1 := Nat.div_add_mod y K
      by_cases h : y % K = 0 ∧ y / K < j
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
      · by_cases h' : y % K = 0 ∧ y / K < j + 1
        · exfalso
          have hj : y / K = j := by omega
          apply hy
          rw [← hj, Nat.mul_comm]
          omega
        · rw [ite_eq_right h, ite_eq_right h'])

theorem keyed_lookup_neg (f : Nat → Value) (s L : Nat) (x : Int) (hx : x < 0) : (keyed f s L).lookup (.int x) = none := by
  induction L generalizing s with
  | zero => simp [keyed]
  | succ L ih =>
    simp only [keyed, List.range'_succ, List.map_cons, List.lookup] at ih ⊢
    have : (Value.int x == Value.int (s : Int)) = false := by simp; omega
    rw [this]
    exact ih (s + 1)

/-- 区切りの大きさが要素の数に抑えられても（`0 < L < K`）、区切りは1つだけなので、`M ≤ 1` 個の区切りの書き換えは大きさ `K` で
言っても同じ。 -/
theorem cntV_cap (f : Nat → Value) (L K M : Nat) (hLK : L < K) :
    keyed (cntV f L M) 0 L = keyed (cntV f K M) 0 L :=
  keyed_congr (fun y _ hy => by
    have h1 : y / L = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : y / K = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : y % L = y := Nat.mod_eq_of_lt (by omega)
    have h4 : y % K = y := Nat.mod_eq_of_lt (by omega)
    simp only [cntV, h1, h2, h3, h4])

/-- **`slice_set_break_add` の仕様（回し切る場合も含めて）**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が
`f j`（`keyed f 0 L`）、既定値 `d`、回している `each` がない（数が 0）とき、`slice_set_break_add(h, K, m)`（`0 < K`）は、区切りの数
`sliceLen L K`（`L / K` の切り上げ）と `m` の小さいほう `M` を返す。Hash は前から `M` 個の区切りの最初のキー `j * K` の値が `j` に
書き換わり（`cntV`）、最後に新しいキー `-1` に `M` が足される。回している `each` の数は 0 に戻る。出力と既定値は変えない。
`m` 番目の区切りで `break` で抜ける場合（`m < sliceLen L K`）も、`break` せずに回し切る場合も、抜けたあと・終わったあとの Hash に
新しいキーを足せる。前提は、`K < 2^62`（`each_slice` の引数の範囲）、`2 * L < 2^62`（数が Integer に収まる）と、`L` が繰り返しの
上限より小さいこと。 -/
theorem slice_set_break_add_min_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_set_break_add" [.ref "Hash" ha, .int K, .int m] c st =
        (.ok (.int (min m (sliceLen L K) : Nat)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (cntV f K (min m (sliceLen L K))) 0 L ++
        [(.int (-1), .int (min m (sliceLen L K) : Nat))], d, 0) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  -- 区切りの大きさ（要素が K 個より少なければその数）
  obtain ⟨n, hnN⟩ : ∃ n, n = if 0 < L ∧ L < K then L else K := ⟨_, rfl⟩
  have hn : 0 < n := by split at hnN <;> omega
  have hSn : sliceLen L n = sliceLen L K := by
    split at hnN
    · subst hnN; rw [sliceLen_one (by omega) (Nat.le_refl _), sliceLen_one (by omega) (by omega)]
    · subst hnN; rfl
  obtain ⟨M, hM⟩ : ∃ M, M = min m (sliceLen L K) := ⟨_, rfl⟩
  rw [← hM]
  have hcnt : keyed (cntV f n M) 0 L = keyed (cntV f K M) 0 L := by
    split at hnN
    · rw [hnN]; exact cntV_cap f L K M (by omega)
    · subst hnN; rfl
  rw [← hSn] at hM
  have hdm := Nat.div_add_mod L n
  rw [Nat.mul_comm] at hdm
  have hml := Nat.mod_lt L hn
  have hSL : sliceLen L n ≤ L := sliceLen_le hn
  let Et : Nat → Env := fun j => [("c", .int j), ("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)]
  have hb : ∃ S2, denote (table sbMs (kk + 3)) HashSliceSetBreakAdd.«slice_set_break_add».body c
        { st with env := ["h", "k", "m"].zip [Value.ref "Hash" ha, .int K, .int m] } =
        (.ok (.int M), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap ha = some (keyed (cntV f K M) 0 L ++ [(.int (-1), .int M)], d, 0) := by
    rw [HashSliceSetBreakAdd.Code.«slice_set_break_add_eq»]
    simp only [HashSliceSetBreakAdd.Code.«slice_set_break_add», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("k", Value.int K), ("m", Value.int m)] : Env) "c"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlk : (Et 0).lookup "k" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hlk]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    -- 動いている each の数は、満ちた区切りのあいだは 1、満ちていない最後の区切り（each のあとで渡る）では 0
    let J : Nat → St → Prop := fun j s => j ≤ m ∧ s.out = st.out ∧ s.frames = Et j :: st.frames ∧
      hashGet s.heap ha = some (keyed (cntV f n j) 0 L, d, if j ≤ L / n then 1 else 0)
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ m < L / n ∧ s.out = st.out ∧
      s.frames = Et m :: st.frames ∧ hashGet s.heap ha = some (keyed (cntV f n m) 0 L, d, 1)
    let Ql : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ m = L / n ∧ 0 < L % n ∧
      s.out = st.out ∧ s.frames = Et m :: st.frames ∧ hashGet s.heap ha = some (keyed (cntV f n m) 0 L, d, 0)
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    -- 区切りのブロック: 数えた数が m に達していれば break、そうでなければ最初のキーを書き換えて数を進める
    have hblk : ∀ j s (q ct : Nat), j ≤ m → s.out = st.out → s.frames = Et j :: st.frames →
        hashGet s.heap ha = some (keyed (cntV f n j) 0 L, d, ct) → j * n < L →
        assocSliceR (keyed f 0 L) n st.heap.length j s.heap (.ref "Array" q) →
        (j = m ∧ ∃ s', Y [.ref "Array" q] s = (.error (.brkOut st.frames.length .nil), s') ∧
          s'.out = st.out ∧ s'.frames = Et m :: st.frames ∧ s'.heap = s.heap) ∨
        (j < m ∧ ∃ s', Y [.ref "Array" q] s = (.ok (.int ((j + 1 : Nat) : Int)), s') ∧ s'.env = s.env ∧
          HeapUpd (· = ha) s.heap s'.heap ∧ s'.out = st.out ∧ s'.frames = Et (j + 1) :: st.frames ∧
          hashGet s'.heap ha = some (keyed (cntV f n (j + 1)) 0 L, d, ct)) := by
      intro j s q ct hjm ho hfr hg hjL hR
      obtain ⟨q', ps, p0, hvq, hqg, hw0, hjt, hp0g⟩ := assocSliceR_at (t := 0) hR (by simp; omega)
      injection hvq with _ hq
      subst hq
      replace hw0 : arrIndex ps (0 : Int) = .ref "Array" p0 := by simpa using hw0
      simp only [keyed_length, Nat.add_zero] at hjt hp0g
      rw [keyed_getElem] at hp0g
      have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
      subst hY
      rw [yieldBlkO_cons hfr]
      have hbind : bindParams (Et j) ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = (Et j).set "s" (.ref "Array" q) := by
        simp [yieldArgs, bindParams]
      let Es := (Et j).set "s" (.ref "Array" q)
      have hls : Es.lookup "s" = .ref "Array" q := by simp [Es, Et, Env.set, Env.lookup]
      have hlc : Es.lookup "c" = .int j := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
      have hlm : Es.lookup "m" = .int m := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
      have hlh' : Es.lookup "h" = .ref "Hash" ha := by simp [Es, Et, Env.set, Env.lookup, List.lookup]
      simp only [hbind, show (Et j).set "s" (.ref "Array" q) = Es from rfl, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
      simp only [liftE, bindO_ok]
      by_cases hge : (j : Int) ≥ (m : Int)
      · left
        have hjm' : j = m := by omega
        simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
        refine ⟨hjm', _, rfl, ho, ?_, rfl⟩
        show restoreVars (Et j) ["s"] Es :: st.frames = Et m :: st.frames
        rw [← hjm']
        simp [restoreVars, Es, Et, Env.set, List.filter, List.lookup]
      · right
        have hjm' : j < m := by omega
        have : j ≤ j * n := Nat.le_mul_of_pos_right j hn
        have hc1 : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
          RubyM.pure_run, var_run, hlh', hls, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlc, dispatch_hash]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((j * n : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        rw [hash_set_existing (st := { env := Es, out := s.out, heap := s.heap, frames := st.frames }) hg (hkin _)
          (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
        simp only [bindO_ok, St.setHeap, hlc, lit_run hone]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
        simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
        refine ⟨hjm', _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, ?_⟩
        · show restoreVars (Et j) ["s"] (Es.set "c" _) :: st.frames = Et (j + 1) :: st.frames
          simp [restoreVars, Es, Et, Env.set, List.filter, List.lookup]
        · have hins : hashInsert (keyed (cntV f n j) 0 L) (Value.int ((j * n : Nat) : Int)) (.int (j : Int)) =
              keyed (cntV f n (j + 1)) 0 L := by
            rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
              ite_eq_left (show 0 ≤ j * n ∧ j * n < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
            exact cntV_set f n L j hn
          rw [hins]
          simp [hashGet, hsl]
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_mutL (W := (· = ha)) (k := kk) (a := ha) (h := st.heap)
      (F := keyed f 0 L) (N := K) (n := n)
      sbMs_nodef hK hK' (by rw [keyed_length]; exact hnN) (by simp; omega) (by simp) hal (fun j hj hja => by omega)
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q Ql
      (HeapUpd.refl _ _) hh (fun i s e h => h)
      (fun i s t h => ⟨h.1, h.2.1, h.2.2.1, hashGet_append_left h.2.2.2⟩)
      ⟨Nat.zero_le _, rfl, rfl, by rw [cntV_zero]; simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, _, hg⟩
        simp only [keyed_length] at hi
        refine ⟨_, _, _, hg, by simp [keyed_length], ?_⟩
        rw [keyed_getElem? _ _ _ hi, keyed_getElem, cntV_self])
      (by
        intro j hj s v hJ _ hR
        simp only [keyed_length] at hj
        obtain ⟨q, -, hv, -⟩ := id hR
        subst hv
        have hjL : j * n < L := by
          have h1 := (Nat.le_div_iff_mul_le hn).1 (show j + 1 ≤ L / n by omega)
          rw [Nat.succ_mul] at h1
          omega
        have hg := hJ.2.2.2
        rw [ite_eq_left (show j ≤ L / n by omega)] at hg
        rcases hblk j s q 1 hJ.1 hJ.2.1 hJ.2.2.1 hg hjL hR with
          ⟨rfl, s'', hy, ho, hfr, hhp⟩ | ⟨hjm, s'', hy, he, hu, ho, hfr, hg'⟩
        · right; left
          exact ⟨_, _, _, hy, by simp, fun _ => ⟨rfl, hj, ho, hfr, by rw [show _ = _ from hhp]; exact hg⟩⟩
        · left
          refine ⟨_, _, hy, he, hu, hjm, ho, hfr, ?_⟩
          rw [ite_eq_left (show j + 1 ≤ L / n by omega)]
          exact hg')
      (by
        intro hpos s v ⟨hjm, ho, hfr, hg⟩ _ hR
        simp only [keyed_length] at hpos hjm hfr hg hR ⊢
        rw [ite_eq_left (Nat.le_refl _)] at hg
        have hjL : L / n * n < L := by omega
        rw [hashIterSet_heap (heap_of_hashGet hg)] at hR ⊢
        obtain ⟨q, -, hv, -⟩ := id hR
        subst hv
        have hsl := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg)).1
        have hg0 : hashGet (s.heap.set ha (.hash (keyed (cntV f n (L / n)) 0 L) d (1 - 1))) ha =
            some (keyed (cntV f n (L / n)) 0 L, d, 0) := by simp [hashGet, hsl]
        rcases hblk (L / n) { s with heap := s.heap.set ha (.hash (keyed (cntV f n (L / n)) 0 L) d (1 - 1)) } q 0
            hjm ho hfr hg0 hjL hR with
          ⟨hj, s'', hy, ho', hfr', hhp⟩ | ⟨hj, s'', hy, he, -, ho', hfr', hg'⟩
        · right; left
          refine ⟨_, _, _, hy, fun _ => ⟨rfl, hj.symm, hpos, ho', hfr', ?_⟩⟩
          show hashGet s''.heap ha = _
          rw [hhp, ← hj]; exact hg0
        · left
          refine ⟨_, _, hy, he, by omega, ho', hfr', ?_⟩
          rw [ite_eq_right (show ¬ (L / n + 1 ≤ L / n) by omega)]
          exact hg')
    simp only [keyed_length] at hcase
    -- どの終わり方でも、each_slice のあとは c が M、Hash は前から M 個の区切りを書き換えて each の数が 0
    have hcall : ∃ v0 o H, callBlockO (table sbMs (kk + 3) (blockName "Hash#each_slice") [.ref "Hash" ha, .int K]
          { c with blk := some Y }) ⟨Et 0, st.out, st.heap, st.frames⟩ = (.ok v0, ⟨Et M, o, H, st.frames⟩) ∧
        o = st.out ∧ hashGet H ha = some (keyed (cntV f n M) 0 L, d, 0) := by
      rcases hcase with ⟨v', s1, rfl, -, hdiv, hndiv⟩ | ⟨e, s1, rfl, ⟨rfl, hmL, ho, hfr, hg1⟩, rfl⟩ |
          ⟨e, s1, rfl, ⟨rfl, hmL, hpos, ho, hfr, hg1⟩, rfl⟩
      · by_cases hz : L % n = 0
        · obtain ⟨⟨hjm, ho, hfr, hg1⟩, rfl⟩ := hdiv hz
          rw [ite_eq_left (Nat.le_refl _)] at hg1
          have hMv : M = L / n := by rw [hM, sliceLen_of_dvd hn hz]; omega
          rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
          have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
          have hs1 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
          rw [hMv]
          exact ⟨_, _, _, hcb, ho, by simp [hashGet, hs1]⟩
        · obtain ⟨⟨hjm, ho, hfr, hg1⟩, rfl⟩ := hndiv (by omega)
          rw [ite_eq_right (show ¬ (L / n + 1 ≤ L / n) by omega)] at hg1
          have hMv : M = L / n + 1 := by rw [hM, sliceLen_of_ndvd hn hz]; omega
          have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
          rw [hMv]
          exact ⟨_, _, _, hcb, ho, hg1⟩
      · have hMv : M = m := by
          rw [hM]
          by_cases hz : L % n = 0
          · rw [sliceLen_of_dvd hn hz]; omega
          · rw [sliceLen_of_ndvd hn hz]; omega
        rw [hashIterSet_heap (heap_of_hashGet hg1)] at hrun
        have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
        have hs1 := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        rw [hMv]
        exact ⟨_, _, _, hcb, ho, by simp [hashGet, hs1]⟩
      · have hMv : M = m := by rw [hM, sliceLen_of_ndvd hn (by omega)]; omega
        have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
        rw [hMv]
        exact ⟨_, _, _, hcb, ho, hg1⟩
    obtain ⟨v0, o, H, hcb, ho, hg2⟩ := hcall
    erw [hcb]
    have hlh2 : (Et M).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hlc2 : (Et M).lookup "c" = .int M := by simp [Et, Env.lookup, List.lookup]
    simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)), hlh2, hlc2, dispatch_hash]
    rw [hash_set (st := { env := Et M, out := o, heap := H, frames := st.frames }) hg2 rfl (Value.int M)]
    simp only [bindO_ok, St.setHeap, hlc2]
    refine ⟨_, rfl, ho, ?_⟩
    have hins : hashInsert (keyed (cntV f n M) 0 L) (Value.int (-1)) (.int M) =
        keyed (cntV f K M) 0 L ++ [(.int (-1), .int M)] := by
      rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup_neg _ _ _ _ (by decide), hcnt]
      rfl
    rw [hins]
    have hlt := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg2)).1
    simp only [hashGet]; rw [List.getElem?_set_self hlt]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashSliceSetBreakAdd.«slice_set_break_add») rfl rfl hb, ho, hag⟩

/-- **`slice_set_break_add` の仕様（`break` で抜ける場合）**: `slice_set_break_add_min_call` の、`m * K < L` の場合。前から `m` 個の
区切りを書き換えて `m` 番目の区切りで `break` で抜け、`m` を返す。 -/
theorem slice_set_break_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hmL : m * K < L) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_set_break_add" [.ref "Hash" ha, .int K, .int m] c st = (.ok (.int m), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (cntV f K m) 0 L ++ [(.int (-1), .int m)], d, 0) := by
  have hmS : min m (sliceLen L K) = m := by
    apply Nat.min_eq_left
    unfold sliceLen
    apply (Nat.le_div_iff_mul_le hK).2
    have : m * K + 1 ≤ L := hmL
    omega
  have := slice_set_break_add_min_call kk ha f L d K m c st hh hK hK' hL hfuel
  rw [hmS] at this
  exact this

/-- **`slice_set_break_add` の仕様（回し切る場合）**: `slice_set_break_add_min_call` の、`L ≤ m * K` の場合。`break` せずにすべての
区切り（`sliceLen L K` 個）の最初のキーを書き換えて回し切り、そのあと新しいキー `-1` を足して区切りの数を返す。 -/
theorem slice_set_full_add_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (K m : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, 0)) (hK : 0 < K) (hK' : K < 2 ^ 62) (hmL : L ≤ m * K) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table sbMs (kk + 4) "slice_set_break_add" [.ref "Hash" ha, .int K, .int m] c st =
        (.ok (.int (sliceLen L K : Nat)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (keyed (cntV f K (sliceLen L K)) 0 L ++ [(.int (-1), .int (sliceLen L K : Nat))], d, 0) := by
  have hmS : min m (sliceLen L K) = sliceLen L K := by
    apply Nat.min_eq_right
    unfold sliceLen
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hK).2 (by rw [Nat.succ_mul]; omega))
  have := slice_set_break_add_min_call kk ha f L d K m c st hh hK hK' hL hfuel
  rw [hmS] at this
  exact this

end SpinelSem.Specs.HashSliceSetBreakAdd
