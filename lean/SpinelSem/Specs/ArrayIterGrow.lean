import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayIterGrow
import SpinelSem.ArrIterGrowLemmas
import SpinelSem.MapMutLemmas
import SpinelSem.Specs.ArrayConsGrow

/-!
# tests/programs/array_iter_grow.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayIterGrow.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayIterGrow.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayIterGrow.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayIterGrow

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_iter_grow.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayIterGrow.program =
      { stdout := "[1, 2, 1, 2, 1]\n[1, 2, 1, 2, 1]\n[:p, :q, :r]\n[:p, :q, :r]\n[]\n[]\n[]\n0\n[7, 7, 7]\n[7, 7, 7]\n[[1, 0], [2, 1]]\n[1, 2, 10, 20]\n[1, 2, 10, 20]\n20\n6\n[5, 5, 5, 5, 5, 5]\n3\n[3, 3, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- array_iter_grow.rb のメソッド表。 -/
def igMs : Methods := [ArrayIterGrow.«map_upto», ArrayIterGrow.«map_forever», ArrayIterGrow.«ewi_forever»,
  ArrayIterGrow.«ewo_forever», ArrayIterGrow.«inject_forever»]

/-!
### いつも足すと終わらない

`map_forever`・`ewi_forever`・`ewo_forever`・`inject_forever` は、どれもブロックが受け手の配列 `xs` の後ろに1つ足す。組み込みの
`map`・`each_with_index`・`each_with_object`・`inject` は毎回いまの長さを読み直す（`arrNext`）ので、要素が1つ以上あれば `i` 回目の
あとの配列は `L + i + 1` 個で、まだ読んでいない要素がいつも残る。だから繰り返しはどの上限でも尽きる（`ArrIterGrowLemmas`）。
CRuby・Spinel でも終わらない（メモリを使い切るまで配列を伸ばし続ける）。
-/

/-- **`map_forever` は空でない配列では終わらない**: 番地 `aa` の配列の中身が `xs`（要素1つ以上）のとき、`map_forever(xs)`
（`xs.map { |x| xs << x; x }`）はどの繰り返しの上限（`c.fuel`）でも、その上限で尽きる（`.outOfFuel`）。 -/
theorem map_forever_outOfFuel (kk aa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hne : xs ≠ []) :
    ∃ st', table igMs (kk + 1) "map_forever" [.ref "Array" aa] c st = (.error .outOfFuel, st') := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  let E0 : Env := [("xs", Value.ref "Array" aa)]
  have hb : ∃ S2, denote (table igMs kk) ArrayIterGrow.«map_forever».body c
        { st with env := ["xs"].zip [Value.ref "Array" aa] } = (.error .outOfFuel, S2) := by
    rw [ArrayIterGrow.Code.«map_forever_eq»]
    simp only [ArrayIterGrow.Code.«map_forever», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa)] = E0 from rfl, hlx, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
    have hblk : ∀ (s : St) (x : Value) (ys : List Value), s.env = E0 → arrGet s.heap aa = some ys →
        ∃ v s', B [x] s = (.ok v, s') ∧
          s'.env = E0 ∧ arrGet s'.heap aa = some (ys ++ [x]) := by
      intro s x ys he hag
      have hal : aa < s.heap.length := arrGet_lt hag
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      have hlx' : (E0.set "x" x).lookup "xs" = .ref "Array" aa := by simp [E0, Env.set, Env.lookup, List.lookup]
      have hlxx : (E0.set "x" x).lookup "x" = x := by simp [E0, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run, hlx', hlxx, bindO_ok, dispatch_array]
      rw [arr_shovel_run rfl hag]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
      · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
        rw [arrGet_set_self hal]
    let I : Nat → St → Prop := fun i s => s.env = E0 ∧ ∃ zs, arrGet s.heap aa = some zs ∧ zs.length = xs.length + i
    obtain ⟨s', h⟩ := arr_iter_outOfFuel (mode := c.mode) (blk := B) (b := aa) (bound := c.fuel)
      (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) (f := "map") (vs := [])
      (.inl ⟨by simp, rfl⟩) I
      (by
        intro i hi s ⟨he, zs, hag, hzl⟩
        have hiz : i < zs.length := by omega
        refine ⟨zs, zs[i], hag, List.getElem?_eq_getElem hiz, ?_⟩
        obtain ⟨v, s', hy, he', hag'⟩ := hblk s zs[i] zs he hag
        exact ⟨v, s', hy, he', _, hag', by simp [hzl]; omega⟩)
      ⟨rfl, xs, ha, rfl⟩
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayIterGrow.«map_forever») rfl rfl hb⟩

/-- **`ewi_forever` は空でない配列では終わらない**: `ewi_forever(xs)`（`xs.each_with_index { |x, i| xs << i }`）は、`xs` が
空でなければどの上限でも尽きる（`.outOfFuel`）。 -/
theorem ewi_forever_outOfFuel (kk aa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hne : xs ≠ []) :
    ∃ st', table igMs (kk + 1) "ewi_forever" [.ref "Array" aa] c st = (.error .outOfFuel, st') := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  let E0 : Env := [("xs", Value.ref "Array" aa)]
  have hb : ∃ S2, denote (table igMs kk) ArrayIterGrow.«ewi_forever».body c
        { st with env := ["xs"].zip [Value.ref "Array" aa] } = (.error .outOfFuel, S2) := by
    rw [ArrayIterGrow.Code.«ewi_forever_eq»]
    simp only [ArrayIterGrow.Code.«ewi_forever», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa)] = E0 from rfl, hlx, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x", "i"] ["x", "i"] _).run ws c s) = B
    have hblk : ∀ (s : St) (x : Value) (i : Nat) (ys : List Value), s.env = E0 → arrGet s.heap aa = some ys →
        ∃ v s', B [x, .int i] s = (.ok v, s') ∧
          s'.env = E0 ∧ arrGet s'.heap aa = some (ys ++ [.int i]) := by
      intro s x i ys he hag
      have hal : aa < s.heap.length := arrGet_lt hag
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      have hlx' : ((E0.set "x" x).set "i" (.int i)).lookup "xs" = .ref "Array" aa := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      have hli : ((E0.set "x" x).set "i" (.int i)).lookup "i" = .int i := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_cons, List.length_nil, true_and, or_true, ↓reduceIte,
        bindParams, List.headD_cons, List.tail_cons, RubyM.bind_run, var_run, hlx', hli, bindO_ok, dispatch_array]
      rw [arr_shovel_run rfl hag]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
      · show arrGet (heap0.set aa (.arr (ys ++ [.int i]))) aa = _
        rw [arrGet_set_self hal]
    let I : Nat → St → Prop := fun i s => s.env = E0 ∧ ∃ zs, arrGet s.heap aa = some zs ∧ zs.length = xs.length + i
    obtain ⟨s', h⟩ := arr_ewi_outOfFuel (mode := c.mode) (blk := B) (b := aa) (bound := c.fuel)
      (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I
      (by
        intro i hi s ⟨he, zs, hag, hzl⟩
        have hiz : i < zs.length := by omega
        refine ⟨zs, zs[i], hag, List.getElem?_eq_getElem hiz, ?_⟩
        obtain ⟨v, s', hy, he', hag'⟩ := hblk s zs[i] i zs he hag
        exact ⟨v, s', hy, he', _, hag', by simp [hzl]; omega⟩)
      ⟨rfl, xs, ha, rfl⟩
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayIterGrow.«ewi_forever») rfl rfl hb⟩

/-- **`ewo_forever` は空でない配列では終わらない**: `ewo_forever(xs)`（`xs.each_with_object(xs) { |x, ys| ys << x }`。memo は
受け手の配列そのもの）は、`xs` が空でなければどの上限でも尽きる（`.outOfFuel`）。 -/
theorem ewo_forever_outOfFuel (kk aa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hne : xs ≠ []) :
    ∃ st', table igMs (kk + 1) "ewo_forever" [.ref "Array" aa] c st = (.error .outOfFuel, st') := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  let E0 : Env := [("xs", Value.ref "Array" aa)]
  have hb : ∃ S2, denote (table igMs kk) ArrayIterGrow.«ewo_forever».body c
        { st with env := ["xs"].zip [Value.ref "Array" aa] } = (.error .outOfFuel, S2) := by
    rw [ArrayIterGrow.Code.«ewo_forever_eq»]
    simp only [ArrayIterGrow.Code.«ewo_forever», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa)] = E0 from rfl, hlx, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x", "ys"] ["x", "ys"] _).run ws c s) = B
    have hblk : ∀ (s : St) (x : Value) (ys : List Value), s.env = E0 → arrGet s.heap aa = some ys →
        ∃ v s', B [x, .ref "Array" aa] s = (.ok v, s') ∧
          s'.env = E0 ∧ arrGet s'.heap aa = some (ys ++ [x]) := by
      intro s x ys he hag
      have hal : aa < s.heap.length := arrGet_lt hag
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      have hly : ((E0.set "x" x).set "ys" (.ref "Array" aa)).lookup "ys" = .ref "Array" aa := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      have hlxx : ((E0.set "x" x).set "ys" (.ref "Array" aa)).lookup "x" = x := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_cons, List.length_nil, true_and, or_true, ↓reduceIte,
        bindParams, List.headD_cons, List.tail_cons, RubyM.bind_run, var_run, hly, hlxx, bindO_ok, dispatch_array]
      rw [arr_shovel_run rfl hag]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
      · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
        rw [arrGet_set_self hal]
    let I : Nat → St → Prop := fun i s => s.env = E0 ∧ ∃ zs, arrGet s.heap aa = some zs ∧ zs.length = xs.length + i
    obtain ⟨s', h⟩ := arr_ewo_outOfFuel (mode := c.mode) (blk := B) (b := aa) (bound := c.fuel)
      (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) (.ref "Array" aa) I
      (by
        intro i hi s ⟨he, zs, hag, hzl⟩
        have hiz : i < zs.length := by omega
        refine ⟨zs, zs[i], hag, List.getElem?_eq_getElem hiz, ?_⟩
        obtain ⟨v, s', hy, he', hag'⟩ := hblk s zs[i] zs he hag
        exact ⟨v, s', hy, he', _, hag', by simp [hzl]; omega⟩)
      ⟨rfl, xs, ha, rfl⟩
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayIterGrow.«ewo_forever») rfl rfl hb⟩

/-- **`inject_forever` は空でない配列では終わらない**: `inject_forever(xs)`（`xs.inject(0) { |n, x| xs << x; n + 1 }`）は、`xs` が
空でなければどの上限でも尽きる（`.outOfFuel`）。前提の `c.fuel < 2^62` は、数える累積値 `n` が Integer に収まる範囲。 -/
theorem inject_forever_outOfFuel (kk aa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hne : xs ≠ []) (hfuel : c.fuel < 2 ^ 62) :
    ∃ st', table igMs (kk + 1) "inject_forever" [.ref "Array" aa] c st = (.error .outOfFuel, st') := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  let E0 : Env := [("xs", Value.ref "Array" aa)]
  have hb : ∃ S2, denote (table igMs kk) ArrayIterGrow.«inject_forever».body c
        { st with env := ["xs"].zip [Value.ref "Array" aa] } = (.error .outOfFuel, S2) := by
    rw [ArrayIterGrow.Code.«inject_forever_eq»]
    simp only [ArrayIterGrow.Code.«inject_forever», RubyM.bind_run, var_run, List.zip, List.zipWith,
      lit_run (fits_zero' c.mode)]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa)] = E0 from rfl, hlx, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["n", "x"] ["n", "x"] _).run ws c s) = B
    have hblk : ∀ (s : St) (x : Value) (i : Nat) (ys : List Value), s.env = E0 → arrGet s.heap aa = some ys →
        i < 2 ^ 62 →
        ∃ s', B [.int i, x] s = (.ok (.int (i + 1)), s') ∧
          s'.env = E0 ∧ arrGet s'.heap aa = some (ys ++ [x]) := by
      intro s x i ys he hag hi
      have hal : aa < s.heap.length := arrGet_lt hag
      have hc1 : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      have hlx' : ((E0.set "n" (.int i)).set "x" x).lookup "xs" = .ref "Array" aa := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      have hlxx : ((E0.set "n" (.int i)).set "x" x).lookup "x" = x := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      have hln : ((E0.set "n" (.int i)).set "x" x).lookup "n" = .int i := by
        simp [E0, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_cons, List.length_nil, true_and, or_true, ↓reduceIte,
        bindParams, List.headD_cons, List.tail_cons, RubyM.bind_run, var_run, hlx', hlxx, bindO_ok, dispatch_array]
      rw [arr_shovel_run rfl hag]
      simp only [bindO_ok, St.setHeap, hln, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
      simp only [liftE, handleO, excO]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
      · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
        rw [arrGet_set_self hal]
    let I : Nat → Value → St → Prop := fun i acc s => acc = .int i ∧ s.env = E0 ∧
      ∃ zs, arrGet s.heap aa = some zs ∧ zs.length = xs.length + i
    obtain ⟨s', h⟩ := arr_inject_outOfFuel (mode := c.mode) (blk := B) (b := aa) (bound := c.fuel)
      (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) (.inl rfl) (.int 0) I
      (by
        intro i hi acc s ⟨hacc, he, zs, hag, hzl⟩
        subst hacc
        have hiz : i < zs.length := by omega
        refine ⟨zs, zs[i], hag, List.getElem?_eq_getElem hiz, ?_⟩
        obtain ⟨s', hy, he', hag'⟩ := hblk s zs[i] i zs he hag (by omega)
        exact ⟨_, s', hy, by push_cast; rfl, he', _, hag', by simp [hzl]; omega⟩)
      ⟨by simp, rfl, xs, ha, rfl⟩
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error (m := ArrayIterGrow.«inject_forever») rfl rfl hb⟩

/-!
### m 個まで伸ばす map

`map_upto(xs, m)` は `xs.map { |x| xs << x if xs.size < m; x }`。`i` 回目に渡る要素は `i` 番目で、配列が `m` 個より短ければそれを
位置 `L + i` に足す。だから配列は元の要素を繰り返して `m` 個まで伸び（`cycleTo xs m`）、`map` の結果も同じ `m` 個の配列になる
（`map_arr_valsD`）。
-/

/-- **`map_upto` の仕様**: 番地 `aa` の配列 `xs`（長さ `L`）について、`0 < L ≤ m` なら、`map_upto(xs, m)` は新しい配列 `q` を返し、
`q` と `xs` はどちらも `xs` を繰り返して長さ `m` にしたもの（`cycleTo xs m`）になる。出力は変えない。前提は、`m < 2^62` と、`m` が
繰り返しの上限より小さいこと。 -/
theorem map_upto_call (kk aa : Nat) (xs : List Value) (m : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hL0 : 0 < xs.length) (hLm : xs.length ≤ m) (hm : m < 2 ^ 62)
    (hfuel : m < c.fuel) :
    ∃ q st', table igMs (kk + 1) "map_upto" [.ref "Array" aa, .int m] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some (Specs.ArrayConsGrow.cycleTo xs m) ∧
      arrGet st'.heap aa = some (Specs.ArrayConsGrow.cycleTo xs m) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hL0 hLm
  obtain ⟨F, hFd⟩ : ∃ F, Specs.ArrayConsGrow.cycleTo xs m = F := ⟨_, rfl⟩
  have hFl : F.length = m := by rw [← hFd, Specs.ArrayConsGrow.cycleTo_length]
  have hFx : F.take L = xs := by rw [← hFd, ← hL, Specs.ArrayConsGrow.cycleTo_take (by omega)]
  have hFs : ∀ i (h1 : L + i < m), F[L + i]'(by omega) = F[i]'(by omega) := by
    intro i h1; subst hFd; subst hL; exact Specs.ArrayConsGrow.cycleTo_shift h1
  rw [hFd]
  let E0 : Env := [("xs", Value.ref "Array" aa), ("m", Value.int m)]
  have hb : ∃ q S2, denote (table igMs kk) ArrayIterGrow.«map_upto».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" aa, .int m] } = (.ok (.ref "Array" q), S2) ∧
        S2.out = st.out ∧ arrGet S2.heap q = some F ∧ arrGet S2.heap aa = some F := by
    rw [ArrayIterGrow.Code.«map_upto_eq»]
    simp only [ArrayIterGrow.Code.«map_upto», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa), ("m", Value.int m)] = E0 from rfl, hlx, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
    -- ブロック1回: 配列が m 個より短ければ渡った要素を足し、渡った要素を返す
    have hblk : ∀ (s : St) (x : Value) (ys : List Value), s.env = E0 → arrGet s.heap aa = some ys →
        ∃ s', B [x] s = (.ok x, s') ∧ s'.env = E0 ∧ s'.out = s.out ∧
          arrGet s'.heap aa = some (if ys.length < m then ys ++ [x] else ys) := by
      intro s x ys he hag
      have hal : aa < s.heap.length := arrGet_lt hag
      subst hB
      obtain ⟨env0, out0, heap0, fr0⟩ := s
      simp only at he hag hal ⊢
      subst he
      have hlx' : (E0.set "x" x).lookup "xs" = .ref "Array" aa := by simp [E0, Env.set, Env.lookup, List.lookup]
      have hlm' : (E0.set "x" x).lookup "m" = .int m := by simp [E0, Env.set, Env.lookup, List.lookup]
      have hlxx : (E0.set "x" x).lookup "x" = x := by simp [E0, Env.set, Env.lookup, List.lookup]
      simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
        bindParams, List.headD_cons, RubyM.bind_run, var_run, hlx', bindO_ok, dispatch_array]
      rw [arr_size_run rfl hag]
      simp only [bindO_ok]
      rw [binop_run _ _ _ (by intro _ _ h; cases h)]
      simp only [hlm', evalBinOp_lt, liftE, bindO_ok]
      by_cases hlt : ys.length < m
      · simp only [show ((ys.length : Nat) : Int) < (m : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
          RubyM.bind_run, var_run, hlx', hlxx, bindO_ok, dispatch_array]
        rw [arr_shovel_run rfl hag]
        simp only [bindO_ok, St.setHeap, var_run, hlxx, handleO, excO]
        refine ⟨_, rfl, ?_, rfl, ?_⟩
        · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
        · show arrGet (heap0.set aa (.arr (ys ++ [x]))) aa = _
          rw [arrGet_set_self hal]; simp only [hlt, ite_true]
      · simp only [show ¬ (((ys.length : Nat) : Int) < (m : Int)) by omega, decide_false, Value.truthy,
          Bool.false_eq_true, ↓reduceIte, RubyM.pure_run, bindO_ok, var_run, hlxx, handleO, excO]
        refine ⟨_, rfl, ?_, rfl, ?_⟩
        · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
        · simp only [hlt, ite_false]; exact hag
    let I : List Value → St → Prop := fun vs s => s.env = E0 ∧ s.out = st.out ∧ vs.length ≤ m ∧
      vs = F.take vs.length ∧ arrGet s.heap aa = some (F.take (min m (L + vs.length)))
    obtain ⟨vs, s', h, hvl, hnone, he, ho, -, hvF, hag⟩ := map_arr_valsD (mode := c.mode) (blk := B) (b := aa) (N := m)
      (bound := c.fuel) (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) I
      (by
        intro vs s ⟨he, ho, hvl, hvF, hag⟩
        by_cases hn : vs.length < m
        · refine .inr ⟨hn, ?_⟩
          intro v hv
          have hiF : vs.length < F.length := by omega
          rw [arrAt_of_arrGet hag, List.getElem?_take, if_pos (by omega), List.getElem?_eq_getElem hiF] at hv
          cases hv
          obtain ⟨s', hy, he', ho', hag'⟩ := hblk s F[vs.length] _ he hag
          refine ⟨_, s', hy, he', by rw [ho', ho], by simp; omega, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton]
            rw [List.take_add_one, List.getElem?_eq_getElem hiF, ← hvF]; rfl
          · rw [hag']
            simp only [List.length_take, hFl, List.length_append, List.length_singleton]
            by_cases hlt : L + vs.length < m
            · rw [ite_eq_left (by omega), show min m (L + (vs.length + 1)) = L + vs.length + 1 by omega,
                show min m (L + vs.length) = L + vs.length by omega, List.take_add_one,
                List.getElem?_eq_getElem (by omega), hFs _ hlt]
              rfl
            · rw [ite_eq_right (by omega), show min m (L + (vs.length + 1)) = min m (L + vs.length) by omega]
        · refine .inl ?_
          rw [arrAt_of_arrGet hag, List.getElem?_eq_none]
          simp only [List.length_take, hFl]; omega)
      hfuel ⟨rfl, rfl, by simp, by simp, by rw [List.length_nil, Nat.add_zero, Nat.min_eq_right hLm, hFx]; exact ha⟩
    have hvm : vs.length = m := by
      rw [arrAt_of_arrGet hag, List.getElem?_eq_none_iff] at hnone
      simp only [List.length_take, hFl] at hnone; omega
    have hvs : vs = F := by rw [hvF, hvm, ← hFl, List.take_length]
    rw [h]
    refine ⟨_, _, rfl, ho, by simp [hvs], ?_⟩
    rw [hvm, show min m (L + m) = m by omega, ← hFl, List.take_length] at hag
    exact arrGet_append_list hag _
  obtain ⟨q, S2, hb, ho, hq, hag⟩ := hb
  exact ⟨q, _, table_call (m := ArrayIterGrow.«map_upto») rfl rfl hb, ho, hq, hag⟩


end SpinelSem.Specs.ArrayIterGrow
