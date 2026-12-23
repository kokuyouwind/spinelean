import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayEachGrow
import SpinelSem.ArrEachGrowLemmas
import SpinelSem.Specs.ArrayConsGrow

/-!
# tests/programs/array_each_grow.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayEachGrow.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayEachGrow.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayEachGrow.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayEachGrow

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_each_grow.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayEachGrow.program =
      { stdout := "7\n[1, 2, 3, 1, 2, 3, 1]\n4\n[:x, :x, :x, :x]\n5\n[1, 2, 3, 4, 5]\n0\n[]\n0\n[]\n[1]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- array_each_grow.rb のメソッド表。 -/
def egMs : Methods := [ArrayEachGrow.«echo_upto», ArrayEachGrow.«echo_forever», ArrayEachGrow.«cons_forever»]

theorem egMs_nodef : NoDef egMs "Array#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### いつも足すと終わらない

`echo_forever(xs)` は `xs.each { |x| c += 1; xs << x }` のあと `c` を返す。`each` は毎回いまの長さを読み直す（`arrNext`）ので、
要素が1つ以上あれば、`i` 回目のあとの配列は `L + i + 1` 個で、まだ読んでいない要素がいつも残る。だから繰り返しはどの上限でも
尽きる（`each_arr_outOfFuel`）。CRuby・Spinel でも終わらない（メモリを使い切るまで配列を伸ばし続ける）。
-/

/-- **`echo_forever` は空でない配列では終わらない**: 番地 `aa` の配列の中身が `xs`（要素1つ以上）のとき、`echo_forever(xs)` は
どの繰り返しの上限（`c.fuel`）でも、その上限で尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でもこの呼び出しは終わらない。
前提の `c.fuel < 2^62` は、数える `c` が Integer に収まる範囲（Spinel モードでは、それより先は数があふれて例外になる）。 -/
theorem echo_forever_outOfFuel (kk aa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hne : xs ≠ []) (hfuel : c.fuel < 2 ^ 62) :
    ∃ st', table egMs (kk + 1) "echo_forever" [.ref "Array" aa] c st = (.error .outOfFuel, st') := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  let call := table egMs kk
  let Ei : Nat → Env := fun i => [("c", Value.int i), ("xs", Value.ref "Array" aa)]
  have hb : ∃ S2, denote call ArrayEachGrow.«echo_forever».body c
        { st with env := ["xs"].zip [Value.ref "Array" aa] } = (.error .outOfFuel, S2) := by
    rw [ArrayEachGrow.Code.«echo_forever_eq»]
    simp only [ArrayEachGrow.Code.«echo_forever», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set [("xs", Value.ref "Array" aa)] "c" (Value.int 0) = Ei 0 := by
      simp [Ei, Env.set]
    have hlx : ∀ i, (Ei i).lookup "xs" = .ref "Array" aa := fun i => by simp [Ei, Env.lookup, List.lookup]
    simp only [hE0, hlx]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
    -- ブロック1回: 数を1つ進め、渡った要素を配列の後ろに足す
    have hblk : ∀ i (s : St) (x : Value) (ys : List Value), s.env = Ei i → arrGet s.heap aa = some ys → i < 2 ^ 62 →
        ∃ v s', B [x] s = (.ok v, s') ∧
          s'.env = Ei (i + 1) ∧ s'.out = s.out ∧ s'.frames = s.frames ∧ arrGet s'.heap aa = some (ys ++ [x]) := by
      intro i s x ys he hag hiL
      have hal : aa < s.heap.length := arrGet_lt hag
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      let Es := (Ei i).set "x" x
      have hlc : Es.lookup "c" = .int i := by simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlx' : ∀ j : Int, (Es.set "c" (.int j)).lookup "xs" = .ref "Array" aa := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlxx : ∀ j : Int, (Es.set "c" (.int j)).lookup "x" = x := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run]
      simp only [show (Ei i).set "x" x = Es from rfl, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, bindO_ok, assign_run, hlx', hlxx, dispatch_array]
      rw [arr_shovel_run rfl hag]
      refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
      · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
      · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
        rw [arrGet_set_self hal]
    let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      ∃ zs, arrGet s.heap aa = some zs ∧ zs.length = xs.length + i
    obtain ⟨s', h⟩ := each_arr_outOfFuel (mode := c.mode) (blk := B) (b := aa) (bound := c.fuel)
      (st := { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames }) I
      (by
        intro i hi s ⟨he, ho, hfr, zs, hag, hzl⟩
        have hiz : i < zs.length := by omega
        refine ⟨zs, zs[i], hag, List.getElem?_eq_getElem hiz, ?_⟩
        obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk i s zs[i] zs he hag (by omega)
        exact ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], _, hag', by simp [hzl]; omega⟩)
      ⟨rfl, rfl, rfl, xs, ha, rfl⟩
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayEachGrow.«echo_forever») rfl rfl hb⟩

/-!
### m 個まで伸ばす

`echo_upto(xs, m)` は `xs.each { |x| c += 1; xs << x if xs.size < m }` のあと `c` を返す。`i` 回目に渡る要素は `i` 番目で、配列が
`m` 個より短ければそれを位置 `L + i`（`L` は呼んだ時点の長さ）に足す。だから配列ははじめの要素を繰り返して `m` 個まで伸び
（`cycleTo xs m`。`Specs.ArrayConsGrow` のもの）、ブロックは `m` 回呼ばれる（`each_arr_mut`）。
-/

/-- **`echo_upto` の仕様**: 番地 `aa` の配列 `xs`（長さ `L`）について、`0 < L ≤ m` なら、`echo_upto(xs, m)` は `m` を返し、配列を
`xs` を繰り返して長さ `m` にしたもの（`cycleTo xs m`）に伸ばす。出力は変えない。前提は、`m < 2^62` と、`m` が繰り返しの上限より
小さいこと。 -/
theorem echo_upto_call (kk aa : Nat) (xs : List Value) (m : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hL0 : 0 < xs.length) (hLm : xs.length ≤ m) (hm : m < 2 ^ 62)
    (hfuel : m < c.fuel) :
    ∃ st', table egMs (kk + 1) "echo_upto" [.ref "Array" aa, .int m] c st = (.ok (.int m), st') ∧
      st'.out = st.out ∧ arrGet st'.heap aa = some (Specs.ArrayConsGrow.cycleTo xs m) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hL0 hLm
  obtain ⟨F, hFd⟩ : ∃ F, Specs.ArrayConsGrow.cycleTo xs m = F := ⟨_, rfl⟩
  have hFl : F.length = m := by rw [← hFd, Specs.ArrayConsGrow.cycleTo_length]
  have hFx : F.take L = xs := by rw [← hFd, ← hL, Specs.ArrayConsGrow.cycleTo_take (by omega)]
  have hFs : ∀ i (h1 : L + i < m), F[L + i]'(by omega) = F[i]'(by omega) := by
    intro i h1; subst hFd; subst hL; exact Specs.ArrayConsGrow.cycleTo_shift h1
  rw [hFd]
  let call := table egMs kk
  let Ei : Nat → Env := fun i => [("c", Value.int i), ("xs", Value.ref "Array" aa), ("m", Value.int m)]
  have hb : ∃ S2, denote call ArrayEachGrow.«echo_upto».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" aa, .int m] } =
        (.ok (.int m), S2) ∧ S2.out = st.out ∧ arrGet S2.heap aa = some F := by
    rw [ArrayEachGrow.Code.«echo_upto_eq»]
    simp only [ArrayEachGrow.Code.«echo_upto», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set [("xs", Value.ref "Array" aa), ("m", Value.int m)] "c" (Value.int 0) = Ei 0 := by
      simp [Ei, Env.set]
    have hlx : ∀ i, (Ei i).lookup "xs" = .ref "Array" aa := fun i => by simp [Ei, Env.lookup, List.lookup]
    simp only [hE0, hlx]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
    -- ブロック1回: 数を1つ進め、配列が m 個より短ければ渡った要素を足す
    have hblk : ∀ i (s : St) (x : Value) (ys : List Value), s.env = Ei i → arrGet s.heap aa = some ys → i < 2 ^ 62 →
        ∃ v s', B [x] s = (.ok v, s') ∧
          s'.env = Ei (i + 1) ∧ s'.out = s.out ∧ s'.frames = s.frames ∧
          arrGet s'.heap aa = some (if ys.length < m then ys ++ [x] else ys) := by
      intro i s x ys he hag hiL
      have hal : aa < s.heap.length := arrGet_lt hag
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      let Es := (Ei i).set "x" x
      have hlc : Es.lookup "c" = .int i := by simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlx' : ∀ j : Int, (Es.set "c" (.int j)).lookup "xs" = .ref "Array" aa := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlm' : ∀ j : Int, (Es.set "c" (.int j)).lookup "m" = .int m := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      have hlxx : ∀ j : Int, (Es.set "c" (.int j)).lookup "x" = x := fun j => by
        simp [Es, Ei, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run]
      simp only [show (Ei i).set "x" x = Es from rfl, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1), bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, bindO_ok, assign_run, hlx', dispatch_array]
      rw [arr_size_run rfl hag]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h)]
      simp only [hlm', evalBinOp_lt, liftE, bindO_ok]
      by_cases hlt : ys.length < m
      · simp only [show ((ys.length : Nat) : Int) < (m : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlx', hlxx, bindO_ok, dispatch_array]
        rw [arr_shovel_run rfl hag]
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
          rw [arrGet_set_self hal]; simp only [hlt, ite_true]
      · simp only [show ¬ (((ys.length : Nat) : Int) < (m : Int)) by omega, decide_false, Value.truthy,
          Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
        refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
        · simp [restoreVars, Es, Ei, Env.set, List.filter, List.lookup]
        · simp only [hlt, ite_false]; exact hag
    let I : Nat → St → Prop := fun i s => s.env = Ei i ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (F.take (min m (L + i)))
    rcases each_arr_mut (mode := c.mode) (blk := B) (b := aa) (N := m) (bound := c.fuel)
      (st := { env := Ei 0, out := st.out, heap := st.heap, frames := st.frames }) I (fun _ _ => False)
      (by
        intro i hi s ⟨he, ho, hfr, hag⟩
        have hiF : i < F.length := by omega
        refine ⟨_, F[i], hag, ?_, .inl ?_⟩
        · rw [List.getElem?_take]
          simp only [show i < min m (L + i) by omega, ↓reduceIte]
          exact List.getElem?_eq_getElem hiF
        · obtain ⟨v, s', hy, he', ho', hfr', hag'⟩ := hblk i s F[i] _ he hag (by omega)
          refine ⟨v, s', hy, he', by rw [ho', ho], by rw [hfr', hfr], ?_⟩
          rw [hag']
          simp only [List.length_take, hFl]
          by_cases hlt : L + i < m
          · rw [ite_eq_left (by omega), show min m (L + (i + 1)) = L + i + 1 by omega,
              show min m (L + i) = L + i by omega, List.take_add_one, List.getElem?_eq_getElem (by omega), ← hFs i hlt]
            rfl
          · rw [ite_eq_right (by omega), show min m (L + (i + 1)) = min m (L + i) by omega])
      (by
        intro s ⟨_, _, _, hg⟩
        exact ⟨_, hg, by simp; omega⟩)
      hfuel ⟨rfl, rfl, rfl, by rw [Nat.add_zero, Nat.min_eq_right (by omega), hFx]; exact ha⟩
      with ⟨s', h, he, ho, hfr, hag⟩ | ⟨e, s', h, hf⟩
    · rw [h]
      refine ⟨s', ?_, ho, ?_⟩
      · simp [bindO, he, Ei, Env.lookup]
      · rw [hag, show min m (L + m) = m by omega, ← hFl, List.take_length]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := ArrayEachGrow.«echo_upto») rfl rfl hb, ho, hag⟩

/-!
### each_cons でも終わらない

`cons_forever(xs, k)` は `xs.each_cons(k) { |w| xs << w[0] }; xs`。配列の `each_cons` は Enumerable の本体で、窓を組み立てるブロックを
配列の `each` に渡す（`arr_each_cons_grow`）。`j` 番目の窓は `j` 番目の要素を位置 `L + j` に足すので、要素が `k` 個以上あれば読む要素が
いつも残り、呼び出しはどの上限でも尽きる（`arr_each_cons_outOfFuel`）。読む要素の列は `xs` を繰り返したもの（`cycleTo`）で、上限より長く
とる。CRuby・Spinel でも終わらない。
-/

/-- `cycleTo` の `j` 番目は `xs` の `j % xs.length` 番目。 -/
theorem cycleTo_getElem? {xs : List Value} {m j : Nat} (h : j < m) :
    (Specs.ArrayConsGrow.cycleTo xs m)[j]? = some (xs.getD (j % xs.length) .nil) := by
  simp [Specs.ArrayConsGrow.cycleTo, h]

/-- `cycleTo` を1つ伸ばすと、後ろに `xs` の `m % xs.length` 番目が足される。 -/
theorem cycleTo_succ (xs : List Value) (m : Nat) :
    Specs.ArrayConsGrow.cycleTo xs (m + 1) = Specs.ArrayConsGrow.cycleTo xs m ++ [xs.getD (m % xs.length) .nil] := by
  simp [Specs.ArrayConsGrow.cycleTo, List.range_succ]

/-- **`cons_forever` は要素が `k` 個以上の配列では終わらない**: 番地 `aa` の配列 `xs` について、`0 < k ≤ xs.length` のとき、
`cons_forever(xs, k)` はどの繰り返しの上限（`c.fuel`）でも、その上限で尽きる（`.outOfFuel`）。前提は、`k < 2^62` と、`k` が上限より
小さいこと（窓を組み立てる写しの繰り返しが上限の中に収まる）。 -/
theorem cons_forever_outOfFuel (kk aa : Nat) (xs : List Value) (K : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hK : 0 < K) (hKL : K ≤ xs.length) (hK' : K < 2 ^ 62) (hfuel : K < c.fuel) :
    ∃ st', table egMs (kk + 4) "cons_forever" [.ref "Array" aa, .int K] c st = (.error .outOfFuel, st') := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hKL
  obtain ⟨F, hFd⟩ : ∃ F, Specs.ArrayConsGrow.cycleTo xs (L + c.fuel) = F := ⟨_, rfl⟩
  have hFl : F.length = L + c.fuel := by rw [← hFd, Specs.ArrayConsGrow.cycleTo_length]
  have hFi : ∀ i (hi : i < F.length), F[i] = xs.getD (i % L) .nil := by
    intro i hi
    have := cycleTo_getElem? (xs := xs) (by rw [← hFl] at *; exact hi : i < L + c.fuel)
    rw [hFd, hL, List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  have hx0 : Specs.ArrayConsGrow.cycleTo xs L = xs := by
    have := Specs.ArrayConsGrow.cycleTo_take (xs := xs) (m := L) (by omega)
    rw [hL, List.take_of_length_le (by rw [Specs.ArrayConsGrow.cycleTo_length]; exact Nat.le_refl _)] at this
    exact this
  have hal : aa < st.heap.length := arrGet_lt ha
  let E0 : Env := [("xs", Value.ref "Array" aa), ("k", Value.int K)]
  have hb : ∃ S2, denote (table egMs (kk + 3)) ArrayEachGrow.«cons_forever».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" aa, .int K] } = (.error .outOfFuel, S2) := by
    rw [ArrayEachGrow.Code.«cons_forever_eq»]
    simp only [ArrayEachGrow.Code.«cons_forever», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa), ("k", Value.int K)] = E0 from rfl, hlx, hlk, bindO_ok]
    rw [sendBlock_array_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Array" ++ "#" ++ "each_cons") = "Array#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap aa = some (Specs.ArrayConsGrow.cycleTo xs (L + i))
    obtain ⟨s', hrun⟩ := arr_each_cons_outOfFuel (W := (· = aa)) (k := kk) (p := aa) (h := st.heap) (F := F)
      egMs_nodef hK hK' hfuel (by omega) (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, arrGet_append_list h.2.2 t⟩)
      ⟨rfl, rfl, by rw [Nat.add_zero, hx0]; exact ha⟩
      (by
        intro i hi s ⟨_, _, hg⟩
        refine ⟨_, hg, ?_⟩
        rw [cycleTo_getElem? (by omega), hL, hFi i hi])
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ hR
        obtain ⟨⟨q, rfl, hqg⟩, q', hq', hqle⟩ := hR
        cases hq'
        have hqa : q ≠ aa := by omega
        have hw0 : arrIndex ((F.drop i).take K) 0 = F[i]'(by omega) := by
          have h0 : 0 < min K (F.length - i) := by omega
          have hiF : i < F.length := by omega
          simp [arrIndex, normIndex, h0]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        have hlx' : (E0.set "w" (.ref "Array" q)).lookup "xs" = .ref "Array" aa := by
          simp [E0, Env.set, Env.lookup, List.lookup]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := by
          simp [E0, Env.set, Env.lookup]
        have hres : restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) = E0 := by
          simp [restoreVars, E0, Env.set, List.filter, List.lookup]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlx', hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := E0.set "w" (.ref "Array" q), out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp only [bindO_ok, hw0]
        rw [arr_shovel_run (st := { env := E0.set "w" (.ref "Array" q), out := s.out, heap := s.heap, frames := st.frames }) rfl hrs]
        simp only [retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = aa)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
          rw [hres]
        · show arrGet (s.heap.set aa (.arr (Specs.ArrayConsGrow.cycleTo xs (L + i) ++ [F[i]]))) aa = _
          rw [arrGet_set_self (arrGet_lt hrs), show L + (i + 1) = L + i + 1 by omega, cycleTo_succ, hL,
            hFi i (by omega), Nat.add_mod_left])
    have hcb : callBlockO (table egMs (kk + 3) (blockName "Array#each_cons") [Value.ref "Array" aa, Value.int K]
        { mode := c.mode, fuel := c.fuel, blk := some Y }) { env := E0, out := st.out, heap := st.heap, frames := st.frames } =
        (.error .outOfFuel, excFix (popFrameSt { env := E0, out := st.out, heap := st.heap, frames := st.frames }) .outOfFuel s') := by
      simp only [callBlockO]
      erw [hrun]
    rw [hcb]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayEachGrow.«cons_forever») rfl rfl hb⟩

end SpinelSem.Specs.ArrayEachGrow
