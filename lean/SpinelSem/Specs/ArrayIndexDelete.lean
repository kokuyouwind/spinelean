import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayIndexDelete
import SpinelSem.ArrayIndexLemmas
import SpinelSem.Specs.AllNoneIndex

/-!
# tests/programs/array_index_delete.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayIndexDelete.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayIndexDelete.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayIndexDelete.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayIndexDelete

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_index_delete.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayIndexDelete.program =
      { stdout := "1\nnil\n4\nnil\nnil\n1\n[2, 3]\nnil\n[2, 3]\n\"a\"\n[\"b\"]\n:b\n[1, 2]\n18\n6\n[5, 7]\n[3, 1, 4, 5, 9, 2, 6]\n[\"b\"]\n[]\n[nil]\n[3, 1, 5]\n[7]\n[3, 4]\n[\"y\"]\n[1, 2]\n[]\n[1, true]\n[1]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

open SpinelSem.Specs.ArrFindAny (gtv gt_block)
open SpinelSem.Specs.AllNoneIndex (gtv_comp)

/-!
### 段階77: Array#index・Array#delete・Array#uniq・Array#-

- `pos(xs, v)` は `xs.index(v)`: Integer の配列なら `v` に等しい最初の添字（`arr_index_int_call`）
- `first_above(xs, t)` は `xs.index { |x| x > t }`: `t` より大きい最初の要素の添字（`arr_index_call`）
- `remove(xs, v)` は `xs.delete(v)`: `v` を全部取り除いた列をその番地に書き、`v` があれば `v`、なければ nil（`arr_delete_int_run`）
- `dedup(xs)` は `xs.uniq`: はじめて出た要素だけを残した列 `uniqL` の新しい配列（`arr_uniq_call`）。`uniqL` には同じ要素が2度出ず
  （`uniqL_nodup`）、要素は元の配列と同じ（`mem_uniqL`）
- `without(a, b)` は `a - b`: `b` にない `a` の要素を順に並べた新しい配列（`arr_diff_ints`）
-/

/-- array_index_delete.rb のメソッド表。 -/
def aidMs : Methods := [ArrayIndexDelete.«pos», ArrayIndexDelete.«first_above», ArrayIndexDelete.«remove»,
  ArrayIndexDelete.«dedup», ArrayIndexDelete.«without»]

theorem aidMs_idx : NoDef aidMs "Array#index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aidMs_idxb : NoDef aidMs "Array#index&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem aidMs_uniq : NoDef aidMs "Array#uniq" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`pos` の仕様**: Integer の配列 `ns` と Integer `v` について、`pos(xs, v)` は `v` に等しい最初の要素の添字（なければ nil）を返し、
状態を変えない。Spinel のモードでは要素の数が `2^63 - 1` より小さいことも前提にする。 -/
theorem pos_call (k b : Nat) (ns : List Int) (v : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    table aidMs (k + 3) "pos" [.ref "Array" b, .int v] c st = (.ok (idxVal (ns.findIdx? (fun n => decide (n = v)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("v", .int v)] }
  have hcall := arr_index_int_call (ms := aidMs) (k := k) (b := b) (n := v) (c := c) (st := S) aidMs_idx ha hfuel hmode
  have hfb : enumFallback "Array" "index" false = true := by decide
  have hb : denote (table aidMs (k + 2)) ArrayIndexDelete.«pos».body c
      { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } =
      (.ok (idxVal (ns.findIdx? (fun n => decide (n = v)))), S) := by
    rw [ArrayIndexDelete.Code.«pos_eq»]
    simp only [ArrayIndexDelete.Code.«pos», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey]
    simpa [methodKey, S] using hcall
  rw [table_call (m := ArrayIndexDelete.«pos») rfl rfl hb]

/-- **`first_above` の仕様**: Integer の配列 `ns` と `t` について、`first_above(xs, t)`（`xs.index { |x| x > t }`）は `t` より
大きい最初の要素の添字（なければ nil）を返し、状態を変えない。 -/
theorem first_above_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    table aidMs (k + 3) "first_above" [.ref "Array" b, .int t] c st =
      (.ok (idxVal (ns.findIdx? (fun n => decide (n > t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_index_call (ms := aidMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) aidMs_idxb rfl ha (by simpa using hfuel) (by simpa [c'] using hmode)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table aidMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table aidMs (k + 2)) ArrayIndexDelete.«first_above».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (idxVal (ns.findIdx? (fun n => decide (n > t)))), S) := by
    rw [ArrayIndexDelete.Code.«first_above_eq»]
    simp only [ArrayIndexDelete.Code.«first_above», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "index" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table aidMs (k + 2) (blockName (methodKey "Array" "index")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.findIdx?_map, gtv_comp]
  rw [table_call (m := ArrayIndexDelete.«first_above») (f := "first_above") (k := k + 2) rfl rfl hb]

/-- **`remove` の仕様**: Integer の配列 `ns`（番地 `b`）と Integer `v` について、`remove(xs, v)`（`xs.delete(v)`）は、`v` が要素に
あれば `v` に等しい要素を全部取り除いた列を番地 `b` に書いて `v` を返し、なければ状態を変えずに nil を返す。 -/
theorem remove_call (k b : Nat) (ns : List Int) (v : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) :
    table aidMs (k + 1) "remove" [.ref "Array" b, .int v] c st =
      if v ∈ ns then (.ok (.int v), st.setHeap b (.arr ((ns.filter (fun n => decide (n ≠ v))).map .int)))
      else (.ok .nil, st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("v", .int v)] }
  have hfb : enumFallback "Array" "delete" false = false := by decide
  have hd := arr_delete_int_run (mode := c.mode) (st := S) (hp := st.heap) rfl ha v
  by_cases hv : v ∈ ns
  · have hb : denote (table aidMs k) ArrayIndexDelete.«remove».body c
        { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } =
        (.ok (.int v), S.setHeap b (.arr ((ns.filter (fun n => decide (n ≠ v))).map .int))) := by
      rw [ArrayIndexDelete.Code.«remove_eq»]
      simp only [ArrayIndexDelete.Code.«remove», RubyM.bind_run, var_run, bindO_ok]
      simp only [hv, ite_true] at hd
      simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
      simpa [S] using hd
    rw [table_call (m := ArrayIndexDelete.«remove») rfl rfl hb]
    simp [hv, S, St.setHeap]
  · have hb : denote (table aidMs k) ArrayIndexDelete.«remove».body c
        { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } = (.ok .nil, S) := by
      rw [ArrayIndexDelete.Code.«remove_eq»]
      simp only [ArrayIndexDelete.Code.«remove», RubyM.bind_run, var_run, bindO_ok]
      simp only [hv, ite_false] at hd
      simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
      simpa [S] using hd
    rw [table_call (m := ArrayIndexDelete.«remove») rfl rfl hb]
    simp [hv, S]

/-- **`dedup` の仕様**: Integer の配列 `ns` について、`dedup(xs)`（`xs.uniq`）は、前から見てはじめて出た要素だけを残した列
`uniqL ns` の新しい配列を返す。その列には同じ要素が2度出ず、要素は `ns` の要素と同じ（`uniqL_nodup`・`mem_uniqL`）。
出力は変えず、ヒープは末尾が伸びるだけ。 -/
theorem dedup_call (k b : Nat) (ns : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    ∃ t a, table aidMs (k + 2) "dedup" [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) a = some ((uniqL ns).map .int) ∧ (uniqL ns).Nodup ∧ ∀ n, n ∈ uniqL ns ↔ n ∈ ns := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  obtain ⟨t, a, hcall, hag⟩ := arr_uniq_call (ms := aidMs) (k := k) (b := b) (xs := ns.map .int) (c := c) (st := S)
    aidMs_uniq ha (by simpa using hfuel) (by intro x hx; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; rfl)
  have hfb : enumFallback "Array" "uniq" false = true := by decide
  have hb : denote (table aidMs (k + 1)) ArrayIndexDelete.«dedup».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } = (.ok (.ref "Array" a), { S with heap := st.heap ++ t }) := by
    rw [ArrayIndexDelete.Code.«dedup_eq»]
    simp only [ArrayIndexDelete.Code.«dedup», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey]
    simpa [methodKey, S] using hcall
  refine ⟨t, a, ?_, by simpa [uniqL_map_int] using hag, uniqL_nodup ns, fun n => mem_uniqL⟩
  rw [table_call (m := ArrayIndexDelete.«dedup») rfl rfl hb]

/-- **`without` の仕様**: Integer の配列 `ns`（番地 `a`）と `ms`（番地 `b`）について、`without(a, b)`（`a - b`）は、`ms` にない
`ns` の要素を順に並べた新しい配列をヒープの末尾に作って返す。 -/
theorem without_call (k a b : Nat) (ns ms : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ns.map .int)) (hb : arrGet st.heap b = some (ms.map .int)) :
    table aidMs (k + 1) "without" [.ref "Array" a, .ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((ns.filter (fun n => decide (n ∉ ms))).map .int)] }) := by
  let S : St := { st with env := [("a", .ref "Array" a), ("b", .ref "Array" b)] }
  have hd := arr_diff_ints (mode := c.mode) (st := S) ha hb
  have hbody : denote (table aidMs k) ArrayIndexDelete.«without».body c
      { st with env := ["a", "b"].zip [Value.ref "Array" a, Value.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr ((ns.filter (fun n => decide (n ∉ ms))).map .int)] }) := by
    rw [ArrayIndexDelete.Code.«without_eq»]
    simp only [ArrayIndexDelete.Code.«without», RubyM.bind_run, var_run, bindO_ok]
    simp [Env.lookup, List.lookup, binop]
    simpa [S, allocO] using hd
  rw [table_call (m := ArrayIndexDelete.«without») rfl rfl hbody]

end SpinelSem.Specs.ArrayIndexDelete
