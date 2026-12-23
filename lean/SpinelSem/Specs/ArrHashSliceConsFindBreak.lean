import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrHashSliceConsFindBreak
import SpinelSem.EnumrFindBreakLemmas
import SpinelSem.ArrConsEnumrLemmas
import SpinelSem.ArrSliceEnumrLemmas
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.PairReadLemmas

/-!
# tests/programs/arr_hash_slice_cons_find_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrHashSliceConsFindBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrHashSliceConsFindBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrHashSliceConsFindBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrHashSliceConsFindBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_hash_slice_cons_find_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrHashSliceConsFindBreak.program =
      { stdout := "[4, 1]\nnil\nnil\nnil\nnil\n[7]\n[4, 5, 6]\nnil\nnil\nnil\n[[3, 7], [4, 2]]\n{1 => 5, 2 => 1, 3 => 7, 4 => 2, 6 => 0}\nnil\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- arr_hash_slice_cons_find_break.rb のメソッド表。 -/
def ahfMs : Methods := [ArrHashSliceConsFindBreak.«arr_cons_find_gt», ArrHashSliceConsFindBreak.«arr_slice_find_eq»,
  ArrHashSliceConsFindBreak.«hash_cons_find_break_add»]

theorem ahfMs_free : EnumrFree ahfMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ahfMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#find&", "Array#each_slice", "Array#each_cons", "Array#each_slice&", "Array#each_cons&",
      "Hash#each_cons", "Hash#each_cons&", "Enumerator#%each_pack&"]) :
    NoDef ahfMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 配列 `ys` の `i` 番目からの長さ `K` の窓（`i` が要素の数より小さい）の先頭は `ys[i]`。 -/
theorem arrIndex_window_zero {ys : List Value} {K i : Nat} (hK : 0 < K) (hi : i < ys.length) :
    arrIndex ((ys.drop i).take K) 0 = ys[i] := by
  have hlen : 0 < ((ys.drop i).take K).length := by
    simp [List.length_take, List.length_drop]; omega
  have := arrIndex_of_lt ((ys.drop i).take K) hlen
  simp only [Int.natCast_zero] at this
  rw [this]
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]

/-- 配列 `ys` を `K` 個ずつに区切った `i` 番目の区切り（`i * K` が要素の数より小さい）の先頭は `ys[i * K]`。 -/
theorem arrIndex_sliceAt_zero {ys : List Value} {K i : Nat} (hK : 0 < K) (hi : i * K < ys.length) :
    arrIndex (sliceAt ys K i) 0 = ys[i * K] := by
  have hlen : 0 < (sliceAt ys K i).length := by
    simp [sliceAt, List.length_take, List.length_drop]; omega
  have := arrIndex_of_lt (sliceAt ys K i) hlen
  simp only [Int.natCast_zero] at this
  rw [this]
  simp only [sliceAt, List.getElem_take, List.getElem_drop, Nat.add_zero]

/-- 先頭の値（`i` 番目は `vf i`）が負か `t` より大きいところで止まる。 -/
def negGtStop (vf : Nat → Int) (t : Int) (j : Nat) : Bool := decide (vf j < 0) || decide (vf j > t)

/-!
### 配列の `each_cons(n)` の Enumerator の `find` を利用者の `break` で抜ける

`arr_cons_find_gt(a, n, t)` は `a.each_cons(n).find { |w| break nil if w[0] < 0; w[0] > t }`。配列の `each_cons(n)` の Enumerator の
`%each_pack`（`arr_cons_enumr_chunkStopsE`）を `enumr_find_TXB` に重ねる。
-/

/-- **`arr_cons_find_gt` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_cons_find_gt(ys, n, t)`（`0 < n < 2^62`）は、
長さ `n` の窓（`S` 個）を先頭から見て、先頭が負の窓にも `t` より大きい窓にも出会わないか、先に先頭が負の窓に出会えば（`break nil`）
nil を返す。先に先頭が `t` より大きい `i` 番目の窓に出会えば、その窓（`ys` の `i` 番目からの `n` 個）の配列を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_cons_find_gt_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ r st', table ahfMs (kk + 8) "arr_cons_find_gt" [.ref "Array" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < ys.length + 1 - n.toNat, negGtStop vf t j = false) ∨
          ∃ i < ys.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0)) ∨
        ∃ i < ys.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          ∃ q, r = .ref "Array" q ∧ arrGet st'.heap q = some ((ys.drop i).take n.toNat)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := ys.length + 1 - K
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, negGtStop vf t j = false) ∨ ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0)) ∨
      ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        ∃ q, r = .ref "Array" q ∧ arrGet H q = some ((ys.drop i).take K)
  have hb : ∃ r S2, denote (table ahfMs (kk + 7)) ArrHashSliceConsFindBreak.«arr_cons_find_gt».body c
        { st with env := ["a", "n", "t"].zip [Value.ref "Array" pa, .int K, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrHashSliceConsFindBreak.Code.«arr_cons_find_gt_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)]
    simp only [ArrHashSliceConsFindBreak.Code.«arr_cons_find_gt», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("t", Value.int t)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := arr_each_cons_enumr (ms := ahfMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahfMs_free (ahfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcn]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negGtStop vf t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        ∃ q, v = .ref "Array" q ∧ arrGet s.heap q = some ((ys.drop i).take K)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_cons_enumr_chunkStopsE (W := fun _ => False) (k := kk + 2) (b := n0) (p := pa) (c := c) (h := H1)
        (ahfMs_nodef _ (by simp)) (ahfMs_nodef _ (by simp)) id id (fun _ _ h => h) hf1 hr1 hm1 ha1
        (arrGet_append_list ha _) hK hK' hfuel)))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (ahfMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hq⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hu.arrGet id hq⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hiL : i < ys.length := by omega
        have hidx := arrIndex_window_zero (ys := ys) hK hiL
        have hval := hv i hiL
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlt : Ex.lookup "t" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hval]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_, q, rfl, hqg⟩
            by_cases hg : vf i > t
            · exact hg
            · simp [show ¬ (t < vf i) from hg] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hg : vf j > t
              · simp [show t < vf j from hg] at ht
              · simp [negGtStop, hneg, hg])
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hng, hgt, q, rfl, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hng, hgt, q, rfl, hq⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrHashSliceConsFindBreak.«arr_cons_find_gt») rfl rfl hb, ho, hspec⟩

/-!
### 配列の `each_slice(n)` の Enumerator の `find` を利用者の `break` で抜ける

`arr_slice_find_eq(a, n, u)` は `a.each_slice(n).find { |s| break nil if s[0] < 0; s[0] == u }`。配列の `each_slice(n)` の Enumerator の
`%each_pack`（`arr_slice_enumr_chunkStopsE`）を `enumr_find_TXB` に重ねる。`i` 番目の区切りの先頭は `ys` の `i * n` 番目。
-/

/-- 先頭の値（`i` 番目は `vf i`）が負か `u` と等しいところで止まる。 -/
def negEqStop (vf : Nat → Int) (u : Int) (j : Nat) : Bool := decide (vf j < 0) || decide (vf j = u)

/-- **`arr_slice_find_eq` の仕様**: 番地 `pa` の配列 `ys`（`j` 番目は整数 `vf j`）について、`arr_slice_find_eq(ys, n, u)`（`0 < n < 2^62`）は、
`n` 個ずつの区切り（`S` 個）を先頭から見て、先頭が負の区切りにも `u` と等しい区切りにも出会わないか、先に先頭が負の区切りに出会えば
（`break nil`）nil を返す。先に先頭が `u` と等しい `i` 番目の区切りに出会えば、その区切り（`sliceAt`）の配列を返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem arr_slice_find_eq_call (kk pa : Nat) (ys : List Value) (vf : Nat → Int) (n u : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hv : ∀ j (hj : j < ys.length), ys[j] = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel) :
    ∃ r st', table ahfMs (kk + 8) "arr_slice_find_eq" [.ref "Array" pa, .int n, .int u] c st = (.ok r, st') ∧
      st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < sliceLen ys.length n.toNat, negEqStop (fun j => vf (j * n.toNat)) u j = false) ∨
          ∃ i < sliceLen ys.length n.toNat, (∀ j < i, negEqStop (fun j => vf (j * n.toNat)) u j = false) ∧
            vf (i * n.toNat) < 0)) ∨
        ∃ i < sliceLen ys.length n.toNat, (∀ j < i, negEqStop (fun j => vf (j * n.toNat)) u j = false) ∧
          ¬ vf (i * n.toNat) < 0 ∧ vf (i * n.toNat) = u ∧
          ∃ q, r = .ref "Array" q ∧ arrGet st'.heap q = some (sliceAt ys n.toNat i)) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := sliceLen ys.length K
  let g : Nat → Int := fun j => vf (j * K)
  have hSiff : ∀ j, j < S ↔ j * K < ys.length := fun j => lt_sliceLen_iff hK
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, negEqStop g u j = false) ∨ ∃ i < S, (∀ j < i, negEqStop g u j = false) ∧ g i < 0)) ∨
      ∃ i < S, (∀ j < i, negEqStop g u j = false) ∧ ¬ g i < 0 ∧ g i = u ∧
        ∃ q, r = .ref "Array" q ∧ arrGet H q = some (sliceAt ys K i)
  have hb : ∃ r S2, denote (table ahfMs (kk + 7)) ArrHashSliceConsFindBreak.«arr_slice_find_eq».body c
        { st with env := ["a", "n", "u"].zip [Value.ref "Array" pa, .int K, .int u] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [ArrHashSliceConsFindBreak.Code.«arr_slice_find_eq_eq»]
    let E0 : Env := [("a", Value.ref "Array" pa), ("n", Value.int K), ("u", Value.int u)]
    simp only [ArrHashSliceConsFindBreak.Code.«arr_slice_find_eq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    simp only [show ([("a", Value.ref "Array" pa), ("n", Value.int K), ("u", Value.int u)] : Env) = E0 from rfl]
    have hla : E0.lookup "a" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    have hln : E0.lookup "n" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [hla, hln, bindO_ok]
    obtain ⟨fs1, hsl, hf1, hr1, hm1, ha1⟩ := arr_each_slice_enumr (ms := ahfMs) (k := kk + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahfMs_free (ahfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hsl]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negEqStop g u j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negEqStop g u j = false) ∧ ¬ g i < 0 ∧ g i = u ∧
        ∃ q, v = .ref "Array" q ∧ arrGet s.heap q = some (sliceAt ys K i)
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, e = .brkOut st.frames.length .nil ∧ (∀ j < i, negEqStop g u j = false) ∧ g i < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_slice_enumr_chunkStopsE (W := fun _ => False) (k := kk + 4) (b := n0) (p := pa) (c := c) (h := H1)
        (ahfMs_nodef _ (by simp)) id id hf1 hr1 hm1 ha1 (arrGet_append_list ha _) hK
        (Nat.lt_of_le_of_lt (sliceLen_le hK) hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (ahfMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hq⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, q, hv, hu.arrGet id hq⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, -⟩ := hR
        have hiL : i * K < ys.length := (hSiff _).1 hil
        have hidx := arrIndex_sliceAt_zero (ys := ys) hK hiL
        have hval := hv (i * K) hiL
        let Ex : Env := E0.set "s" (.ref "Array" q)
        have hbind : bindParams E0 ["s"] (yieldArgs ["s"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["s"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["s"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "s" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlu : Ex.lookup "u" = .int u := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, hval]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : g i < 0
        · right; left
          simp only [g] at hneg
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨ho, hfr', i, hil, rfl, hJ, hneg⟩⟩
        · left
          simp only [g] at hneg
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, hval, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_, q, rfl, hqg⟩
            show vf (i * K) = u
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : vf (j * K) ≠ u := fun hc => by simp [hc] at ht
              simp [negEqStop, g]
              exact ⟨by omega, hne⟩)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, -, ho, hfr, i, hiS, hpre, hng, heq, q, rfl, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl hJn⟩⟩
    · erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr ⟨i, hiS, hpre, hng, heq, q, rfl, hq⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrHashSliceConsFindBreak.«arr_slice_find_eq») rfl rfl hb, ho, hspec⟩

/-!
### Hash の `each_cons(n)` の Enumerator の `find` を利用者の `break` で抜けたあとに新しいキーを足す

`hash_cons_find_break_add(h, n, k)` は `r = h.each_cons(n).find { |w| break nil if w[0][1] < 0; w[0][1] > k }` のあと `h[k] = 0` を
実行して `r` を返す。Hash の `each_cons(n)` の Enumerator の `%each_pack`（`hash_cons_enumr_chunkStopsETX`、`B` を真にする）を
`enumr_find_TXB` に重ねる。`break` で抜けても Hash の「動いている `each` の数」は 0 に戻るので、そのあとの `h[k] = 0` は通る。
見つけた窓は Hash の組の配列を並べた配列（`assocConsR`）で、窓や組の配列の番地は呼び出しのあとに作ったものなので、`h[k] = 0` で
書き換わらない。
-/

/-- 書き換えてよい番地がどれも `L0` より前なら、`assocConsR` の窓は書き換えのあとも同じ。 -/
theorem assocConsR_upd {W : Nat → Prop} {es : List (Value × Value)} {n L0 j : Nat} {H H' : Heap} {v : Value}
    (hu : HeapUpd W H H') (hW : ∀ q, L0 ≤ q → ¬ W q) (hr : assocConsR es n L0 j H v) : assocConsR es n L0 j H' v := by
  obtain ⟨q, ps, hv, hq, hg, hl, hp⟩ := hr
  refine ⟨q, ps, hv, hq, hu.arrGet (hW _ hq) hg, hl, fun t ht => ?_⟩
  obtain ⟨p, kv, he, hv', hp', hg'⟩ := hp t ht
  exact ⟨p, kv, he, hv', hp', hu.arrGet (hW _ hp') hg'⟩

/-- **`hash_cons_find_break_add` の仕様**: 番地 `pa` の Hash の組の列が `es`（`j` 番目の値は整数 `vf j`）で、動いている `each` がない
（数が 0）とき、`hash_cons_find_break_add(h, n, t)`（`0 < n < 2^62`）は、長さ `n` の窓（`S` 個）を先頭から見て、最初の組の値が負の窓にも
`t` より大きい窓にも出会わないか、先に最初の組の値が負の窓に出会えば（`break nil`）nil を返す。先に最初の組の値が `t` より大きい
`i` 番目の窓に出会えば、その窓（`es` の `i` 番目からの `n` 個の組の配列を並べた配列。番地は呼び出しの前のヒープより後ろ）を返す。
どの場合も Hash は `t` に 0 を足したもの（`hashInsert`）になり、`break` で抜けても RuntimeError にならない。出力は変えない。
前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_cons_find_break_add_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table ahfMs (kk + 8) "hash_cons_find_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length + 1 - n.toNat, negGtStop vf t j = false) ∨
          ∃ i < es.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0)) ∨
        ∃ i < es.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          assocConsR es n.toNat (st.heap.length + 1) i st'.heap r) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  let S := es.length + 1 - K
  let L0 := st.heap.length + 1
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hWa : ∀ q, L0 ≤ q → ¬ q = pa := fun q hq h => by omega
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < S, negGtStop vf t j = false) ∨ ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0)) ∨
      ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧ assocConsR es K L0 i H r
  have hb : ∃ r S2, denote (table ahfMs (kk + 7)) ArrHashSliceConsFindBreak.«hash_cons_find_break_add».body c
        { st with env := ["h", "n", "k"].zip [Value.ref "Hash" pa, .int K, .int t] } = (.ok r, S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧ Spec r S2.heap := by
    rw [ArrHashSliceConsFindBreak.Code.«hash_cons_find_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)]
    simp only [ArrHashSliceConsFindBreak.Code.«hash_cons_find_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("n", Value.int K), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hln : List.lookup "n" E0 = some (.int K) := rfl
    simp only [hln]
    obtain ⟨fs1, hcn, hf1, hr1, hm1, ha1⟩ := hash_each_cons_enumr (ms := ahfMs) (k := kk + 5) (a := pa) (c := c)
      (st := { st with env := E0 }) (n := K) ahfMs_free (ahfMs_nodef _ (by simp)) (by omega) (by omega)
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hcn]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, negGtStop vf t j = false
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧ assocConsR es K L0 i s.heap v
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i < S, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0
    have hpack := hash_cons_enumr_chunkStopsETX (B := True) (X := True) (W := fun _ => False)
      (k := kk + 2) (b := n0) (a := pa) (c := c) (h := H1)
      (ahfMs_nodef _ (by simp)) (ahfMs_nodef _ (by simp)) id id
      (fun _ _ h => h) hf1 hr1 hm1 ha1 (hashGet_append_left hh) hK hK' hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (ahfMs_nodef _ (by simp)) (fun _ _ => trivial) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hg, he, hr⟩ hu _ => ⟨ho, hfr, i, hi, hp, hg, he, assocConsR_upd hu hWa hr⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ hR
        have hR0 := hR
        obtain ⟨q, ps, p, rfl, hqg, hidx, hjt, hpg⟩ := assocConsR_at hR (t := 0) hK
        change arrIndex ps 0 = _ at hidx
        simp only [Nat.add_zero] at hjt hpg
        have hval : es[i].2 = .int (vf i) := hv _ hjt
        let Ex : Env := E0.set "w" (.ref "Array" q)
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs_one, bindParams, Ex]
        have hres : restoreVars E0 ["w"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        have hfr' : restoreVars E0 ["w"] Ex :: st.frames = E0 :: st.frames := by rw [hres]
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hls : Ex.lookup "w" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup]
        have hlk' : Ex.lookup "k" = .int t := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        simp only [hls, lit_run (fits_zero' c.mode), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
        simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
        simp only [bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : vf i < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, hfr', i, hil, hJ, hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hls, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hqg]
          simp only [bindO_ok, hidx, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), dispatch_array]
          rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hpg, arrIndex_pair_one, hval]
          simp only [bindO_ok, hlk']
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, hfr', i, hil, hJ, hneg, ?_, (show H1.length = L0 by simp [H1, L0]) ▸ hR0⟩
            by_cases hg : vf i > t
            · exact hg
            · simp [show ¬ (t < vf i) from hg] at ht
          · intro ht
            refine ⟨ho, hfr', ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hg : vf j > t
              · simp [show t < vf j from hg] at ht
              · simp [negGtStop, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hiS, hpre, hng, hgt, hr⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hiS, hpre, hneg⟩, hB⟩
    · have hg1 := hg0 _ hu
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inl ⟨rfl, .inl hJn⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hg1 := hg0 _ (hu trivial)
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" v) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" v) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" v, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inr ⟨i, hiS, hpre, hng, hgt, assocConsR_upd (HeapUpd.set (W := (· = pa)) rfl _) hWa hr⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hg1 := hg0 _ (hB trivial)
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup]
      refine ⟨_, _, rfl, ho, ?_, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := ArrHashSliceConsFindBreak.«hash_cons_find_break_add») rfl rfl hb, ho, hg, hspec⟩


/-! ### 見つけた窓を組の列として読む -/

/-- **`hash_cons_find_break_add` が返す窓の組**: `hash_cons_find_break_add_call` で見つけた `i` 番目の窓をヒープから組の列に
読み戻すと（`readPairs`）、Hash の組の列 `es` の `i` 番目からの `n` 個（`(es.drop i).take n`）になる。回す間に Hash を書き換えない
ので、読み戻した組は呼び出しの前の Hash の組そのもの。 -/
theorem hash_cons_find_break_add_pairs (kk pa : Nat) (es : List (Value × Value)) (d : Value) (vf : Nat → Int) (n t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table ahfMs (kk + 8) "hash_cons_find_break_add" [.ref "Hash" pa, .int n, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert es (.int t) (.int 0), d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length + 1 - n.toNat, negGtStop vf t j = false) ∨
          ∃ i < es.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ vf i < 0)) ∨
        ∃ i < es.length + 1 - n.toNat, (∀ j < i, negGtStop vf t j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          readPairs st'.heap r = some ((es.drop i).take n.toNat)) := by
  obtain ⟨r, st', hr, ho, hg, hs⟩ := hash_cons_find_break_add_call kk pa es d vf n t c st hh hv hn hn' hfuel
  refine ⟨r, st', hr, ho, hg, ?_⟩
  rcases hs with hs | ⟨i, hi, h1, h2, h3, h4⟩
  · exact .inl hs
  · exact .inr ⟨i, hi, h1, h2, h3, assocConsR_readPairs h4⟩

end SpinelSem.Specs.ArrHashSliceConsFindBreak
