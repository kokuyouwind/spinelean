import SpinelSem.ArrSliceGrowLemmas
import SpinelSem.BlockBuiltinLemmas
import SpinelSem.BuiltinLemmas
import SpinelSem.FromRuby.ArraySlicePadLast
import SpinelSem.RangeHashFindLemmas
import SpinelSem.SpecSupport

/-!
# tests/programs/array_slice_pad_last.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArraySlicePadLast.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArraySlicePadLast.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArraySlicePadLast.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArraySlicePadLast

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_slice_pad_last.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArraySlicePadLast.program =
      { stdout := "3\n[1, 2, 3, 4, 5, 0]\n2\n[1, 2, 3, 4]\n2\n[7, 8, 0, 0]\n2\n[1, 2, 3, 0, 0]\n0\n[]\n3\n[1, 2, 3, 4, 5, 6, 7, 0]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- array_slice_pad_last.rb のメソッド表。 -/
def plMs : Methods := [ArraySlicePadLast.«pad_last»]

/-!
### 満ちていない最後の区切りが受け手の配列を伸ばす

`pad_last(xs, k)` は `xs.each_slice(k) { |s| c += 1; xs << 0 if s.length < k }` のあと `c` を返す。要素が `k` 個以上の配列では
区切りの大きさは `k` のままで（`sliceCap`）、満ちた区切りのブロックは配列を書き換えない。長さが `k` で割り切れなければ、満ちて
いない最後の区切りのブロックが配列に 0 を足す。最後の区切りは `each` が終わってから渡るので、足した 0 はもう回らない
（`eachSliceO_growL`）。
-/

/-- 満ちていない最後の区切りが足す要素（長さが `K` で割り切れれば何も足さない）。 -/
def padZ (L K : Nat) : List Value := if L % K = 0 then [] else [.int 0]

theorem arr_length_run {a : Nat} {ys : List Value} {hp : Heap} {st : St} {mode : IntMode} (hh : st.heap = hp)
    (h : arrGet hp a = some ys) : arraySendO mode a "length" [] st = (.ok (.int ys.length), st) := by
  subst hh
  simp [arraySendO, h]

theorem sliceCap_of_le {a k : Nat} {xs : List Value} {st : St} (ha : arrGet st.heap a = some xs) (hk : k ≤ xs.length) :
    sliceCap a k st = k := by
  unfold sliceCap
  simp only [arrGetF, ha]
  split
  · omega
  · rfl

/-- **`pad_last` の仕様**: 番地 `aa` の配列の中身が `xs`（長さ `L`）で `0 < K ≤ L` のとき、`pad_last(xs, K)` は区切りの数
`sliceLen L K`（`L / K` の切り上げ）を返し、配列は `L` が `K` で割り切れればそのまま、割り切れなければ 0 を1つ足したもの
（`padZ`）になる。出力は変えない。前提は、`L < 2^62`（数が Integer に収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem pad_last_call (kk aa : Nat) (xs : List Value) (K : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hK : 0 < K) (hKL : K ≤ xs.length) (hL : xs.length < 2 ^ 62)
    (hfuel : xs.length < c.fuel) :
    ∃ st', table plMs (kk + 1) "pad_last" [.ref "Array" aa, .int K] c st =
      (.ok (.int (sliceLen xs.length K)), st') ∧ st'.out = st.out ∧ arrGet st'.heap aa = some (xs ++ padZ xs.length K) := by
  obtain ⟨L, hLx⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hLx] at hKL hL hfuel ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = L / K := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod L K
  rw [Nat.mul_comm, ← hN] at hdm
  have hmk := Nat.mod_lt L hK
  -- 回り終えたときの数
  let C := if L % K = 0 then N else N + 1
  have hC : C = sliceLen L K := by
    simp only [C, sliceLen]
    rw [hN]
    have hdm := Nat.div_add_mod L K
    rw [Nat.mul_comm] at hdm
    have hm1 : K * (L / K) = L / K * K := Nat.mul_comm _ _
    split <;> (symm; apply Nat.div_eq_of_lt_le) <;> (try simp only [Nat.succ_mul]) <;> omega
  let call := table plMs kk
  let Ei : Nat → Env := fun i => [("c", Value.int i), ("xs", Value.ref "Array" aa), ("k", Value.int K)]
  have hb : ∃ S2, denote call ArraySlicePadLast.«pad_last».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" aa, .int K] } =
        (.ok (.int C), S2) ∧ S2.out = st.out ∧ arrGet S2.heap aa = some (xs ++ padZ L K) := by
    rw [ArraySlicePadLast.Code.«pad_last_eq»]
    simp only [ArraySlicePadLast.Code.«pad_last», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set [("xs", Value.ref "Array" aa), ("k", Value.int K)] "c" (Value.int 0) = Ei 0 := by
      simp [Ei, Env.set]
    have hlx : ∀ i, (Ei i).lookup "xs" = .ref "Array" aa := fun i => by simp [Ei, Env.lookup, List.lookup]
    have hlk : ∀ i, (Ei i).lookup "k" = .int K := fun i => by simp [Ei, Env.lookup, List.lookup]
    simp only [hE0, hlx, hlk]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["s"] ["s"] _).run ws c s) = B
    -- 区切りのブロック: 数を1つ進め、区切りが K 個より少なければ 0 を足す
    have hblk : ∀ i (s : St) (sl : List Value), s.env = Ei i → arrGet s.heap aa = some xs → i < L → sl.length ≤ K →
        ∃ v s', B [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr sl] } = (.ok v, s') ∧
          s'.env = Ei (i + 1) ∧ s'.out = s.out ∧ s'.frames = s.frames ∧
          arrGet s'.heap aa = some (if sl.length < K then xs ++ [.int 0] else xs) := by
      intro i s sl he hag hiL hsl
      let H := s.heap ++ [HeapObj.arr sl]
      have hqg : arrGet H s.heap.length = some sl := arrGet_append_self _ _
      have hag' : arrGet H aa = some xs := arrGet_append_left hag
      have hal : aa < H.length := arrGet_lt hag'
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hqg hag' hal H ⊢
      subst he
      let Es := (Ei i).set "s" (.ref "Array" heap0.length)
      have hls : Es.lookup "s" = .ref "Array" heap0.length := by simp [Es, Ei, Env.set, Env.lookup]
      have hlc : Es.lookup "c" = .int i := by simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlk' : ∀ j : Int, (Es.set "c" (.int j)).lookup "k" = .int K := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hls' : ∀ j : Int, (Es.set "c" (.int j)).lookup "s" = .ref "Array" heap0.length := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlx' : ∀ j : Int, (Es.set "c" (.int j)).lookup "xs" = .ref "Array" aa := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run]
      simp only [show (Ei i).set "s" (.ref "Array" heap0.length) = Es from rfl, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, bindO_ok, assign_run, hls', dispatch_array]
      rw [arr_length_run rfl hqg]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h)]
      simp only [hlk', evalBinOp_lt, liftE, bindO_ok]
      by_cases hlt : sl.length < K
      · simp only [show ((sl.length : Nat) : Int) < (K : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlx', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_shovel_run rfl hag']
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · show arrGet (H.set aa (.arr (xs ++ [.int 0]))) aa = _
          rw [arrGet_set_self hal]; simp only [hlt, ite_true]
      · simp only [show ¬ (((sl.length : Nat) : Int) < (K : Int)) by omega, decide_false, Value.truthy,
          Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · simp only [hlt, ite_false]; exact hag'
    let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some xs
    let P : St → Prop := fun s => s.env = Ei C ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (xs ++ padZ L K)
    obtain ⟨s', h, he, ho, -, hag⟩ := eachSliceO_growL (blk := B) (recv := .ref "Array" aa) (bound := c.fuel)
      (st := { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames }) hK (sliceCap_of_le ha (by omega)) hK N I P
      (by
        intro i hi s ⟨he, ho, hfr, hag⟩
        have hiK : i * K + K ≤ L := by
          have h1 := (Nat.le_div_iff_mul_le hK).1 (show i + 1 ≤ L / K by omega)
          rw [Nat.succ_mul] at h1; exact h1
        refine ⟨_, hag, by omega, ?_⟩
        have hsl : ((xs.drop (i * K)).take K).length = K := by simp; omega
        obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk i s _ he hag (by
          have : i ≤ i * K := Nat.le_mul_of_pos_right i hK
          omega) (Nat.le_of_eq hsl)
        rw [ite_eq_right (by rw [hsl]; exact Nat.lt_irrefl K)] at hag'
        exact ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], hag'⟩)
      (by
        intro s ⟨he, ho, hfr, hag⟩
        refine ⟨_, hag, ?_⟩
        by_cases hz : L % K = 0
        · left
          refine ⟨by omega, ?_, ho, hfr, ?_⟩
          · rw [he]; simp [C, hz]
          · simp [padZ, hz, hag]
        · right
          refine ⟨by omega, by omega, ?_⟩
          have hsl : ((xs.drop (N * K)).take K).length < K := by simp; omega
          obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk N s ((xs.drop (N * K)).take K) he hag (by
            have : N ≤ N * K := Nat.le_mul_of_pos_right N hK
            omega) (Nat.le_of_lt hsl)
          simp only [hsl, ite_true] at hag'
          refine ⟨v, s', hy, ?_, by rw [ho', ho], by rw [hfr', hfr], ?_⟩
          · rw [he']; simp [C, hz]
          · simp [padZ, hz, hag'])
      (by have : N ≤ N * K := Nat.le_mul_of_pos_right N hK
          omega) ⟨rfl, rfl, rfl, ha⟩
    refine ⟨s', ?_, ho, hag⟩
    have h' : blockSendO c.mode B c.fuel (.ref "Array" aa) "each_slice" [.int K]
        { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" aa), s') := by
      simpa [blockSendO] using h
    rw [h']
    simp [bindO, he, Ei, Env.lookup]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  rw [hC] at hb
  exact ⟨_, table_call (m := ArraySlicePadLast.«pad_last») rfl rfl hb, ho, hag⟩

/-- 呼んだ時点の配列が `k` 個より少なければ（空でなければ）、区切りの大きさはその長さ。 -/
theorem sliceCap_of_lt {a k : Nat} {xs : List Value} {st : St} (ha : arrGet st.heap a = some xs) (h0 : 0 < xs.length)
    (hk : xs.length < k) : sliceCap a k st = xs.length := by
  unfold sliceCap
  simp only [arrGetF, ha]
  split
  · rfl
  · omega

/-!
### 要素が `k` 個より少ない配列

区切りの大きさは呼んだ時点の長さ `L` に抑えられる（`sliceCap`）。唯一の満ちた区切り（長さ `L`）は `each` の途中で渡り、その長さは
`k` より短いので 0 を足す。足した 0 は大きさ `L` の満ちていない最後の区切りとして `each` のあとで渡り、もう一度 0 を足してそこで
終わる（`eachSliceO_growL`）。`L = 1` だとどの区切りも満ちたまま 0 を足し続けるので終わらない（前提 `2 ≤ L` で除く。終わらないことは `pad_last_single_outOfFuel`）。
-/

/-- **`pad_last` の仕様（要素が `K` 個より少ない配列）**: 番地 `aa` の配列の中身が `xs`（長さ `L`）で `2 ≤ L < K` のとき、
`pad_last(xs, K)` は 2 を返し、配列は 0 を2つ足したものになる。出力は変えない。前提は、`K` が `long` に
収まることと、繰り返しの上限が 1 より大きいこと。 -/
theorem pad_last_short_call (kk aa : Nat) (xs : List Value) (K : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (h2 : 2 ≤ xs.length) (hLK : xs.length < K) (hfuel : 1 < c.fuel)
    (hkl : (K : Int) ≤ 9223372036854775807) :
    ∃ st', table plMs (kk + 1) "pad_last" [.ref "Array" aa, .int K] c st =
      (.ok (.int 2), st') ∧ st'.out = st.out ∧ arrGet st'.heap aa = some (xs ++ [.int 0, .int 0]) := by
  have hcap := sliceCap_of_lt (k := K) ha (by omega) hLK
  obtain ⟨L, hLx⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hLx] at h2 hLK hcap
  have hK : 0 < K := by omega
  let call := table plMs kk
  let Ei : Nat → Env := fun i => [("c", Value.int i), ("xs", Value.ref "Array" aa), ("k", Value.int K)]
  have hb : ∃ S2, denote call ArraySlicePadLast.«pad_last».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" aa, .int K] } =
        (.ok (.int 2), S2) ∧ S2.out = st.out ∧ arrGet S2.heap aa = some (xs ++ [.int 0, .int 0]) := by
    rw [ArraySlicePadLast.Code.«pad_last_eq»]
    simp only [ArraySlicePadLast.Code.«pad_last», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set [("xs", Value.ref "Array" aa), ("k", Value.int K)] "c" (Value.int 0) = Ei 0 := by
      simp [Ei, Env.set]
    have hlx : ∀ i, (Ei i).lookup "xs" = .ref "Array" aa := fun i => by simp [Ei, Env.lookup, List.lookup]
    have hlk : ∀ i, (Ei i).lookup "k" = .int K := fun i => by simp [Ei, Env.lookup, List.lookup]
    simp only [hE0, hlx, hlk]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["s"] ["s"] _).run ws c s) = B
    -- 区切りのブロック: 数を1つ進め、区切りが K 個より少なければ 0 を足す
    have hblk : ∀ i (s : St) (sl ys : List Value), s.env = Ei i → arrGet s.heap aa = some ys → i < 2 → sl.length ≤ K →
        ∃ v s', B [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr sl] } = (.ok v, s') ∧
          s'.env = Ei (i + 1) ∧ s'.out = s.out ∧ s'.frames = s.frames ∧
          arrGet s'.heap aa = some (if sl.length < K then ys ++ [.int 0] else ys) := by
      intro i s sl ys he hag hiL hsl
      let H := s.heap ++ [HeapObj.arr sl]
      have hqg : arrGet H s.heap.length = some sl := arrGet_append_self _ _
      have hag' : arrGet H aa = some ys := arrGet_append_left hag
      have hal : aa < H.length := arrGet_lt hag'
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hqg hag' hal H ⊢
      subst he
      let Es := (Ei i).set "s" (.ref "Array" heap0.length)
      have hls : Es.lookup "s" = .ref "Array" heap0.length := by simp [Es, Ei, Env.set, Env.lookup]
      have hlc : Es.lookup "c" = .int i := by simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlk' : ∀ j : Int, (Es.set "c" (.int j)).lookup "k" = .int K := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hls' : ∀ j : Int, (Es.set "c" (.int j)).lookup "s" = .ref "Array" heap0.length := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlx' : ∀ j : Int, (Es.set "c" (.int j)).lookup "xs" = .ref "Array" aa := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run]
      simp only [show (Ei i).set "s" (.ref "Array" heap0.length) = Es from rfl, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, bindO_ok, assign_run, hls', dispatch_array]
      rw [arr_length_run rfl hqg]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h)]
      simp only [hlk', evalBinOp_lt, liftE, bindO_ok]
      by_cases hlt : sl.length < K
      · simp only [show ((sl.length : Nat) : Int) < (K : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlx', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_shovel_run rfl hag']
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · show arrGet (H.set aa (.arr (ys ++ [.int 0]))) aa = _
          rw [arrGet_set_self hal]; simp only [hlt, ite_true]
      · simp only [show ¬ (((sl.length : Nat) : Int) < (K : Int)) by omega, decide_false, Value.truthy,
          Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · simp only [hlt, ite_false]; exact hag'
    let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (xs ++ List.replicate i (.int 0))
    let P : St → Prop := fun s => s.env = Ei 2 ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (xs ++ [.int 0, .int 0])
    obtain ⟨s', h, he, ho, -, hag⟩ := eachSliceO_growL (blk := B) (recv := .ref "Array" aa) (bound := c.fuel)
      (st := { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames }) hK hcap (by omega) 1 I P
      (by
        intro i hi s ⟨he, ho, hfr, hag⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.replicate, List.append_nil] at hag
        refine ⟨_, hag, by omega, ?_⟩
        have hsl : ((xs.drop (0 * L)).take L).length = L := by simp; omega
        obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk 0 s ((xs.drop (0 * L)).take L) xs he hag (by omega) (by rw [hsl]; omega)
        rw [hsl, ite_eq_left hLK] at hag'
        exact ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], by simpa using hag'⟩)
      (by
        intro s ⟨he, ho, hfr, hag⟩
        refine ⟨_, hag, .inr ⟨by simp; omega, by simp; omega, ?_⟩⟩
        have hsl : (((xs ++ List.replicate 1 (Value.int 0)).drop (1 * L)).take L) = [.int 0] := by
          simp only [← hLx, Nat.one_mul, List.replicate, List.drop_append_of_le_length (Nat.le_refl _),
            List.drop_length, List.nil_append]
          exact List.take_of_length_le (by simp; omega)
        rw [hsl]
        obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk 1 s [.int 0] _ he hag (by omega) (by simp; omega)
        rw [ite_eq_left (show [Value.int 0].length < K by simp; omega)] at hag'
        exact ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], by simpa using hag'⟩)
      hfuel ⟨rfl, rfl, rfl, by simpa using ha⟩
    refine ⟨s', ?_, ho, hag⟩
    have h' : blockSendO c.mode B c.fuel (.ref "Array" aa) "each_slice" [.int K]
        { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" aa), s') := by
      simpa [blockSendO] using h
    rw [h']
    simp [bindO, he, Ei, Env.lookup]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := ArraySlicePadLast.«pad_last») rfl rfl hb, ho, hag⟩

/-!
### 要素が1つの配列: 終わらない

区切りの大きさは 1 に抑えられ（`sliceCap_single`）、どの区切りも満ちたまま `each` の途中で渡る。その長さ 1 は `k`（2 以上）より
短いのでブロックが 0 を足し、足した 0 が次の満ちた区切りになる。だから繰り返しはどの上限でも尽きる（`eachSliceO_outOfFuel`）。
CRuby でも終わらない（メモリを使い切るまで配列を伸ばし続ける）。
-/

/-- **`pad_last` は要素1つの配列では終わらない**: 番地 `aa` の配列の中身が `[x]` で `2 ≤ K < 2^63` のとき、`pad_last(xs, K)` はどの繰り返しの
上限（`c.fuel`）でも、その上限で尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でもこの呼び出しは終わらない。前提の
`c.fuel < 2^62` は、数える `c` が Integer に収まる範囲（Spinel モードでは、それより先は数があふれて例外になる）。 -/
theorem pad_last_single_outOfFuel (kk aa : Nat) (x : Value) (K : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some [x]) (hK2 : 2 ≤ K) (hfuel : c.fuel < 2 ^ 62) (hkl : (K : Int) ≤ 9223372036854775807) :
    ∃ st', table plMs (kk + 1) "pad_last" [.ref "Array" aa, .int K] c st = (.error .outOfFuel, st') := by
  have hK : 0 < K := by omega
  have hcap := sliceCap_single (k := K) hK ha
  let call := table plMs kk
  let Ei : Nat → Env := fun i => [("c", Value.int i), ("xs", Value.ref "Array" aa), ("k", Value.int K)]
  have hb : ∃ S2, denote call ArraySlicePadLast.«pad_last».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" aa, .int K] } = (.error .outOfFuel, S2) := by
    rw [ArraySlicePadLast.Code.«pad_last_eq»]
    simp only [ArraySlicePadLast.Code.«pad_last», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set [("xs", Value.ref "Array" aa), ("k", Value.int K)] "c" (Value.int 0) = Ei 0 := by
      simp [Ei, Env.set]
    have hlx : ∀ i, (Ei i).lookup "xs" = .ref "Array" aa := fun i => by simp [Ei, Env.lookup, List.lookup]
    have hlk : ∀ i, (Ei i).lookup "k" = .int K := fun i => by simp [Ei, Env.lookup, List.lookup]
    simp only [hE0, hlx, hlk]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["s"] ["s"] _).run ws c s) = B
    -- 区切りのブロック: 数を1つ進め、区切りが K 個より少なければ 0 を足す
    have hblk : ∀ i (s : St) (sl ys : List Value), s.env = Ei i → arrGet s.heap aa = some ys → i < 2 ^ 62 → sl.length ≤ K →
        ∃ v s', B [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr sl] } = (.ok v, s') ∧
          s'.env = Ei (i + 1) ∧ s'.out = s.out ∧ s'.frames = s.frames ∧
          arrGet s'.heap aa = some (if sl.length < K then ys ++ [.int 0] else ys) := by
      intro i s sl ys he hag hiL hsl
      let H := s.heap ++ [HeapObj.arr sl]
      have hqg : arrGet H s.heap.length = some sl := arrGet_append_self _ _
      have hag' : arrGet H aa = some ys := arrGet_append_left hag
      have hal : aa < H.length := arrGet_lt hag'
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hqg hag' hal H ⊢
      subst he
      let Es := (Ei i).set "s" (.ref "Array" heap0.length)
      have hls : Es.lookup "s" = .ref "Array" heap0.length := by simp [Es, Ei, Env.set, Env.lookup]
      have hlc : Es.lookup "c" = .int i := by simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlk' : ∀ j : Int, (Es.set "c" (.int j)).lookup "k" = .int K := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hls' : ∀ j : Int, (Es.set "c" (.int j)).lookup "s" = .ref "Array" heap0.length := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlx' : ∀ j : Int, (Es.set "c" (.int j)).lookup "xs" = .ref "Array" aa := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run]
      simp only [show (Ei i).set "s" (.ref "Array" heap0.length) = Es from rfl, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, bindO_ok, assign_run, hls', dispatch_array]
      rw [arr_length_run rfl hqg]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h)]
      simp only [hlk', evalBinOp_lt, liftE, bindO_ok]
      by_cases hlt : sl.length < K
      · simp only [show ((sl.length : Nat) : Int) < (K : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlx', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_shovel_run rfl hag']
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · show arrGet (H.set aa (.arr (ys ++ [.int 0]))) aa = _
          rw [arrGet_set_self hal]; simp only [hlt, ite_true]
      · simp only [show ¬ (((sl.length : Nat) : Int) < (K : Int)) by omega, decide_false, Value.truthy,
          Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · simp only [hlt, ite_false]; exact hag'
    let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (x :: List.replicate i (.int 0))
    obtain ⟨s', h⟩ := eachSliceO_outOfFuel (blk := B) (recv := .ref "Array" aa) (bound := c.fuel)
      (st := { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames }) hK hcap (by omega) I
      (by
        intro i hi s ⟨he, ho, hfr, hag⟩
        refine ⟨_, hag, by simp, ?_⟩
        have hsl : (((x :: List.replicate i (Value.int 0)).drop (i * 1)).take 1).length = 1 := by simp
        obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ :=
          hblk i s _ _ he hag (by omega) (by rw [hsl]; omega)
        rw [hsl, ite_eq_left (by omega)] at hag'
        exact ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], by simpa [List.replicate_succ'] using hag'⟩)
      ⟨rfl, rfl, rfl, by simpa using ha⟩
    have h' : blockSendO c.mode B c.fuel (.ref "Array" aa) "each_slice" [.int K]
        { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames } = (.error .outOfFuel, s') := by
      simpa [blockSendO] using h
    rw [h']
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArraySlicePadLast.«pad_last») rfl rfl hb⟩

end SpinelSem.Specs.ArraySlicePadLast
