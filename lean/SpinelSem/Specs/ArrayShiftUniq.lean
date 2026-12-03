import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayShiftUniq
import SpinelSem.ShiftUniqLemmas
import SpinelSem.LogicLemmas

/-!
# tests/programs/array_shift_uniq.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayShiftUniq.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayShiftUniq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayShiftUniq.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayShiftUniq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_shift_uniq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayShiftUniq.program =
      { stdout := "3\n[1, 4, 1, 5]\nnil\n[]\n[1, 2]\n[3, 4]\n[3, 4]\n[]\n[]\n\"negative array size\"\n18\n[]\n0\n[3, 1, 5]\n[7]\n[]\n6\n[5, 7]\n-1\n[5, 7]\n1\n2\n3\ntrue\n{nil => 5, true => 2, false => 3}\n{nil => 2, true => 1, false => 1, 1 => 1}\n[1, nil, 2, true, false]\n{false => [1, 3], true => [2, 4]}\n[1, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階78: Array#shift、ブロックつきの uniq・delete

- `pop_front(xs)` は `xs.shift`、`take_front(xs, n)` は `xs.shift(n)`（`arr_shift_run`・`arr_shift_n_run`）
- `drain_sum(xs)` は `while !xs.empty?; s += xs.shift; end`: 要素の和を返し、配列を空にする（while の不変条件）
- `dedup_mod3(xs)` は `xs.uniq { |x| x % 3 }`: 3 で割った余りがはじめて出た要素だけを残した列 `uniqByL` の新しい配列
  （`arr_uniq_blk_call`）。余りには同じものが2度出ず、元のどの要素の余りも結果のどれかの余りと同じ
- `remove_or(xs, v)` は `xs.delete(v) { |x| -1 }`: `v` があれば取り除いて `v`、なければ -1（`arr_delete_blk_int_call`）
-/

/-- array_shift_uniq.rb のメソッド表。 -/
def asuMs : Methods := [ArrayShiftUniq.«pop_front», ArrayShiftUniq.«take_front», ArrayShiftUniq.«drain_sum»,
  ArrayShiftUniq.«dedup_mod3», ArrayShiftUniq.«remove_or»]

theorem asuMs_uniq : NoDef asuMs "Array#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem asuMs_delete : NoDef asuMs "Array#delete&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`pop_front` の仕様**: 配列 `xs`（番地 `b`）が空でなければ、`pop_front(xs)` は先頭の要素を返し、番地 `b` に残りの列を書く。
空なら状態を変えずに nil を返す。 -/
theorem pop_front_call (k b : Nat) (xs : List Value) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs) :
    table asuMs (k + 1) "pop_front" [.ref "Array" b] c st =
      match xs with
      | x :: ys => (.ok x, st.setHeap b (.arr ys))
      | [] => (.ok .nil, st) := by
  have hfb : enumFallback "Array" "shift" false = false := by decide
  have hs := arr_shift_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b)] }) ha
  have hb : denote (table asuMs k) ArrayShiftUniq.«pop_front».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } =
      arraySendO c.mode b "shift" [] { st with env := [("xs", .ref "Array" b)] } := by
    rw [ArrayShiftUniq.Code.«pop_front_eq»]
    simp only [ArrayShiftUniq.Code.«pop_front», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  cases xs with
  | nil =>
    simp only at hs; rw [hs] at hb
    rw [table_call (m := ArrayShiftUniq.«pop_front») rfl rfl hb]
  | cons x ys =>
    simp only at hs; rw [hs] at hb
    rw [table_call (m := ArrayShiftUniq.«pop_front») rfl rfl hb]
    simp [St.setHeap]

/-- **`take_front` の仕様**: 配列 `xs`（番地 `b`）と `n ≥ 0` について、`take_front(xs, n)` は先頭の `n` 個の新しい配列を返し、
番地 `b` に残りの列を書く。 -/
theorem take_front_call (k b n : Nat) (xs : List Value) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs) :
    table asuMs (k + 1) "take_front" [.ref "Array" b, .int n] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap.set b (.arr (xs.drop n)) ++ [.arr (xs.take n)] }) := by
  have hfb : enumFallback "Array" "shift" false = false := by decide
  have hs := arr_shift_n_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("n", .int n)] }) ha (n := n)
  have hb : denote (table asuMs k) ArrayShiftUniq.«take_front».body c
      { st with env := ["xs", "n"].zip [Value.ref "Array" b, Value.int n] } =
      arraySendO c.mode b "shift" [.int n] { st with env := [("xs", .ref "Array" b), ("n", .int n)] } := by
    rw [ArrayShiftUniq.Code.«take_front_eq»]
    simp only [ArrayShiftUniq.Code.«take_front», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  rw [hs] at hb
  simp only [allocO, St.setHeap] at hb
  rw [table_call (m := ArrayShiftUniq.«take_front») rfl rfl hb]
  simp

/-- **`drain_sum` の仕様**: Integer の配列 `ns`（番地 `b`）について、`drain_sum(xs)` は要素の和を返し、番地 `b` を空の配列にする。
途中の和（先頭から `i` 個の和）がどれも Integer の範囲に収まること（Spinel のモード）と、要素の数が繰り返しの上限より小さいことを
前提にする。 -/
theorem drain_sum_call (k b : Nat) (ns : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hfit : ∀ i, i ≤ ns.length → Fits c.mode (ns.take i).sum) :
    table asuMs (k + 1) "drain_sum" [.ref "Array" b] c st = (.ok (.int ns.sum), st.setHeap b (.arr [])) := by
  have hbl : b < st.heap.length := arrGet_lt ha
  have hfb1 : enumFallback "Array" "shift" false = false := by decide
  have hfb2 : enumFallback "Array" "empty?" false = false := by decide
  have hset0 : st.heap.set b (.arr (ns.map .int)) = st.heap := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    by_cases hj : b = j
    · subst hj
      simp only [arrGet] at ha
      split at ha <;> simp_all
    · simp [hj]
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let H : Nat → Heap := fun i => st.heap.set b (.arr ((ns.drop i).map .int))
  let E : Nat → Env := fun i => (Env.set [("xs", Value.ref "Array" b)] "s" (.int (ns.take i).sum))
  have hE : ∀ i, (E i).lookup "xs" = .ref "Array" b ∧ (E i).lookup "s" = .int (ns.take i).sum := by
    intro i; simp [E, Env.set, Env.lookup, List.lookup]
  have hEset : ∀ i v, (E i).set "s" v = Env.set [("xs", Value.ref "Array" b)] "s" v := by
    intro i v; simp [E, Env.set]
  have hHg : ∀ i, arrGet (H i) b = some ((ns.drop i).map .int) := fun i => arrGet_set_self hbl _
  have hb : ∃ S, denote (table asuMs k) ArrayShiftUniq.«drain_sum».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } = (.ok (.int ns.sum), S) ∧ S.heap = H ns.length ∧
      S.out = st.out ∧ S.frames = st.frames := by
    rw [ArrayShiftUniq.Code.«drain_sum_eq»]
    simp only [ArrayShiftUniq.Code.«drain_sum», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
    generalize hW : whileM _ _ _ _ = W
    let P : St → Prop := fun s => ∃ i, i ≤ ns.length ∧ s.env = E i ∧ s.heap = H i ∧ s.out = st.out ∧ s.frames = st.frames
    let Q : St → Prop := fun s => s.env = E ns.length ∧ s.heap = H ns.length ∧ s.out = st.out ∧ s.frames = st.frames
    let μ : St → Nat := fun s => match arrGet s.heap b with
      | some ys => ys.length
      | none => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 => exact ⟨0, by omega, by simp [E], by simp [H, hset0], rfl, rfl⟩
    case μ0 => simp [μ, ha]; omega
    case step =>
      clear hW
      rintro s ⟨i, hi, hse, hsh, hso, hsf⟩
      have hemp := arr_empty_run (mode := c.mode) (st := s) hsh (hHg i)
      refine ⟨.bool !(ns.drop i).isEmpty, s, ?_, ?_, ?_⟩
      · simp [RubyM.bind_run, var_run, hse, (hE i).1, dispatch, dispatchO, hfb2, hemp, notM_run, Value.truthy]
        rw [← List.map_drop]; cases (ns.drop i) <;> rfl
      · intro hc
        have hlt : i < ns.length := by
          rcases Nat.lt_or_ge i ns.length with h | hge
          · exact h
          · have : ns.drop i = [] := List.drop_eq_nil_of_le (by omega)
            simp [this, Value.truthy] at hc
        have hd : ns.drop i = ns[i] :: ns.drop (i + 1) := (List.drop_eq_getElem_cons hlt)
        have hsh' := arr_shift_run (mode := c.mode) (st := s) (xs := .int ns[i] :: (ns.drop (i + 1)).map .int)
          (by rw [hsh, ← List.map_cons, ← hd]; exact hHg i)
        simp only at hsh'
        have hsum : (ns.take (i + 1)).sum = (ns.take i).sum + ns[i] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append]; simp
        have hf := hfit (i + 1) hlt
        rw [hsum] at hf
        refine ⟨.int ((ns.take (i + 1)).sum), { s with env := E (i + 1), heap := H (i + 1) }, ?_, ⟨i + 1, hlt, rfl, rfl, hso, hsf⟩, ?_⟩
        · simp [RubyM.bind_run, var_run, hse, (hE i).1, (hE i).2, dispatch, dispatchO, hfb1, hsh', binop_int, evalBinOp_add hf,
            liftE, assign_run, St.setHeap, hsh, hsum, H, List.set_set]
          simp [E, Env.set]
          try exact hsum.symm
        · simp [μ, hsh, hHg]; omega
      · intro hc
        have hge : ns.length ≤ i := by
          rcases Nat.lt_or_ge i ns.length with hlt | h
          · have hd : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hlt
            have he : (ns.drop i).isEmpty = false := by rw [hd]; rfl
            simp [he, Value.truthy] at hc
          · exact h
        have hi' : i = ns.length := by omega
        subst hi'
        exact ⟨hse, hsh, hso, hsf⟩
    obtain ⟨s', rfl, hse, hsh, hso, hsf⟩ := hres
    refine ⟨s', ?_, hsh, hso, hsf⟩
    simp [bindO_ok, var_run, hse, (hE ns.length).2]
  obtain ⟨S, hb, hSh, hSo, hSf⟩ := hb
  rw [table_call (m := ArrayShiftUniq.«drain_sum») rfl rfl hb]
  cases S; simp_all [St.setHeap, H]
  rw [List.drop_eq_nil_of_le (by simp)]

/-- `x % 3` の値（Integer の `x`）。 -/
def mod3v : Value → Value
  | .int n => .int (n.fmod 3)
  | v => v

/-- `{ |x| x % 3 }` のブロック: Integer `n` を渡すと、状態を変えずに `n.fmod 3` を返す。 -/
theorem mod3_block (E : Env) (F : List Env) (n : Int) (s : St) (c : Ctx)
    (hx : List.lookup "x" E = none) (hs : s.frames = E :: F) :
    yieldBlkO ["x"] ["x"] ((do binop .mod (← var "x") (← lit 3)) c) [.int n] s = (.ok (mod3v (.int n)), s) := by
  rw [yieldBlkO_cons hs]
  have h3 : Fits c.mode 3 := fits_of_le (by decide) (by decide)
  have hm : Fits c.mode (n.fmod 3) := by
    have h0 : 0 ≤ n.fmod 3 := Int.fmod_nonneg_of_pos _ (by decide)
    have h1 : n.fmod 3 < 3 := Int.fmod_lt_of_pos _ (by decide)
    exact fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  simp [bindParams, yieldArgs_one, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, lit_run h3, binop, binopO,
    evalBinOp_mod (by decide : (3 : Int) ≠ 0) hm, liftE, retToO, handleO, excO, mod3v, restore_set_of_none hx]
  rw [← hs]

/-- **`dedup_mod3` の仕様**: Integer の配列 `ns` について、`dedup_mod3(xs)`（`xs.uniq { |x| x % 3 }`）は、3 で割った余り
（`Int.fmod n 3`）がはじめて出た要素だけを残した列 `uniqByL (·.fmod 3) ns` の新しい配列を返す。その列の余りには同じものが2度出ず、
元のどの要素についても余りの同じ要素が結果にある。出力は変えず、ヒープは末尾が伸びるだけ。 -/
theorem dedup_mod3_call (k b : Nat) (ns : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    ∃ t a, table asuMs (k + 2) "dedup_mod3" [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) a = some ((uniqByL (fun n : Int => n.fmod 3) ns).map .int) ∧
      ((uniqByL (fun n : Int => n.fmod 3) ns).map (fun n : Int => n.fmod 3)).Nodup ∧
      ∀ n ∈ ns, ∃ m ∈ uniqByL (fun n : Int => n.fmod 3) ns, m.fmod 3 = n.fmod 3 := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .mod (← var "x") (← lit 3)) c)) }
  obtain ⟨t, a, hcall, hag⟩ := arr_uniq_blk_call (ms := asuMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := mod3v) asuMs_uniq rfl ha (by simpa using hfuel)
    (fun x hx s hs => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact mod3_block S.env S.frames n s c rfl hs)
    (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; rfl)
  have hmap : uniqByL mod3v (ns.map .int) = (uniqByL (fun n : Int => n.fmod 3) ns).map .int := by
    rw [uniqByL_map]
    have hc : (mod3v ∘ Value.int) = Value.int ∘ (fun n : Int => n.fmod 3) := by funext n; rfl
    rw [hc, uniqByL_comp_inj Value.int (fun a b h => by cases h; rfl)]
  have hfb : enumFallback "Array" "uniq" true = true := by decide
  have hb : denote (table asuMs (k + 1)) ArrayShiftUniq.«dedup_mod3».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } = (.ok (.ref "Array" a), { S with heap := st.heap ++ t }) := by
    rw [ArrayShiftUniq.Code.«dedup_mod3_eq»]
    simp only [ArrayShiftUniq.Code.«dedup_mod3», RubyM.bind_run, var_run, bindO_ok]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table asuMs (k + 1) (blockName (methodKey "Array" "uniq")) [.ref "Array" b] c' s)
      (st := S) hcall rfl]
  refine ⟨t, a, ?_, hmap ▸ hag, uniqByL_keys_nodup _ _, uniqByL_covers _ _⟩
  rw [table_call (m := ArrayShiftUniq.«dedup_mod3») (f := "dedup_mod3") (k := k + 1) rfl rfl hb]

/-- **`remove_or` の仕様**: Integer の配列 `ns`（番地 `b`）と Integer `v` について、`remove_or(xs, v)`（`xs.delete(v) { |x| -1 }`）は、
`v` が要素にあれば `v` に等しい要素を全部取り除いた列を番地 `b` に書いて `v` を返し、なければ状態を変えずに -1 を返す。 -/
theorem remove_or_call (k b : Nat) (ns : List Int) (v : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) :
    table asuMs (k + 2) "remove_or" [.ref "Array" b, .int v] c st =
      if v ∈ ns then (.ok (.int v), st.setHeap b (.arr ((ns.filter (fun n => decide (n ≠ v))).map .int)))
      else (.ok (.int (-1)), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("v", .int v)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do lit (-1)) c)) }
  have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have hblk : ∀ s : St, s.frames = S.env :: S.frames →
      yieldBlkO ["x"] ["x"] ((do lit (-1)) c) [.int v] s = (.ok (.int (-1)), s) := by
    intro s hs
    rw [yieldBlkO_cons hs]
    simp [bindParams, yieldArgs_one, lit_run hm1, retToO, handleO, excO, restore_set_of_none (E := S.env) (x := "x") (by simp [S])]
    rw [← hs]
  have hcall := arr_delete_blk_int_call (ms := asuMs) (k := k) (b := b) (ns := ns) (n := v) (c := c')
    (st := { S with frames := S.env :: S.frames }) asuMs_delete rfl ha hblk
  have hfb : enumFallback "Array" "delete" true = true := by decide
  by_cases hv : v ∈ ns
  · simp only [hv, ite_true] at hcall ⊢
    have hb : denote (table asuMs (k + 1)) ArrayShiftUniq.«remove_or».body c
        { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } =
        (.ok (.int v), S.setHeap b (.arr ((ns.filter (fun n => decide (n ≠ v))).map .int))) := by
      rw [ArrayShiftUniq.Code.«remove_or_eq»]
      simp only [ArrayShiftUniq.Code.«remove_or», RubyM.bind_run, var_run, bindO_ok]
      simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
      simp only [blockM]
      rw [callBlockO_ok (inv := fun s => table asuMs (k + 1) (blockName (methodKey "Array" "delete")) [.ref "Array" b, .int v] c' s)
        (st := S) hcall rfl]
      simp [S, St.setHeap]
    rw [table_call (m := ArrayShiftUniq.«remove_or») (f := "remove_or") (k := k + 1) rfl rfl hb]
    simp [S, St.setHeap]
  · simp only [hv, ite_false] at hcall ⊢
    have hb : denote (table asuMs (k + 1)) ArrayShiftUniq.«remove_or».body c
        { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } = (.ok (.int (-1)), S) := by
      rw [ArrayShiftUniq.Code.«remove_or_eq»]
      simp only [ArrayShiftUniq.Code.«remove_or», RubyM.bind_run, var_run, bindO_ok]
      simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
      simp only [blockM]
      rw [callBlockO_ok (inv := fun s => table asuMs (k + 1) (blockName (methodKey "Array" "delete")) [.ref "Array" b, .int v] c' s)
        (st := S) hcall rfl]
    rw [table_call (m := ArrayShiftUniq.«remove_or») (f := "remove_or") (k := k + 1) rfl rfl hb]

end SpinelSem.Specs.ArrayShiftUniq
