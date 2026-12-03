import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayEq
import SpinelSem.ArrayEqLemmas

/-!
# tests/programs/array_eq.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayEq.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayEq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayEq.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayEq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_eq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayEq.program =
      { stdout := "true\nfalse\nfalse\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\nfalse\n1\n2\n0\n0\ntrue\nfalse\n1\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階75: 配列どうしの `==` と、Hash の `find_index([k, v])`

`same_items?(a, b)` は `a == b`。別の番地の Integer の配列どうしなら、中身の並びが等しいかどうか（`binop_arr_eq`）。
`pair_index(h, k, v)` は `h.find_index([k, v])`。組がどれも Integer の Hash なら、`(k, v)` に等しい最初の組の添字
（`hash_find_index_pair_call`）。
-/

/-- array_eq.rb のメソッド表。 -/
def aeMs : Methods := [ArrayEq.«same_items?», ArrayEq.«pair_index»]

theorem aeMs_fi : NoDef aeMs "Hash#find_index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem plain_ints (xs : List Int) : ∀ x ∈ xs.map Value.int, PlainV x := by
  intro x hx; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; trivial

/-- **`same_items?` の仕様**: 別の番地にある Integer の配列 `xs`・`ys` について、`same_items?(a, b)` は `xs = ys` かどうかを返し、
状態を変えない。前提は、ヒープが配列を配列として扱えること（`ArrOk`: `Array` という名前の Struct や Comparable の include がない）。 -/
theorem same_items_call (k pa pb : Nat) (xs ys : List Int) (c : Ctx) (st : St) (hok : ArrOk st.heap)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hb : arrGet st.heap pb = some (ys.map .int)) (hab : pa ≠ pb) :
    table aeMs (k + 1) "same_items?" [.ref "Array" pa, .ref "Array" pb] c st = (.ok (.bool (decide (xs = ys))), st) := by
  have hb' : denote (table aeMs k) ArrayEq.«same_items?».body c
      { st with env := ["a", "b"].zip [Value.ref "Array" pa, .ref "Array" pb] } =
      (.ok (.bool (decide (xs = ys))), { st with env := [("a", .ref "Array" pa), ("b", .ref "Array" pb)] }) := by
    rw [ArrayEq.Code.«same_items?_eq»]
    simp only [ArrayEq.Code.«same_items?», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip_cons_cons, List.zip_nil_right, Env.lookup, List.lookup]
    simp
    rw [binop_arr_eq (st := { st with env := [("a", .ref "Array" pa), ("b", .ref "Array" pb)] }) hok ha hb hab
      (plain_ints xs) (plain_ints ys)]
    simp [List.map_inj_right (fun _ _ h => Value.int.inj h)]
  rw [table_call (m := ArrayEq.«same_items?») rfl rfl hb']

/-- **`pair_index` の仕様**: Integer の組の列 `ps` を持つ Hash（番地 `pa`）と Integer `k`・`v` について、`pair_index(h, k, v)` は
`(k, v)` に等しい最初の組の添字（なければ nil）を返す。出力は変えず、ヒープは末尾が伸びる（`[k, v]` と組の配列）だけ。
前提は、組の数が繰り返しの上限より小さいこと（Spinel のモードでは `2^63 - 1` より小さいことも）と `ArrOk`。 -/
theorem pair_index_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (n : Nat) (k0 v0 : Int) (c : Ctx) (st : St)
    (hok : ArrOk st.heap) (ha : hashGet st.heap pa = some (ps.map (fun p => (.int p.1, .int p.2)), d, n))
    (hfuel : ps.length < c.fuel) (hm : c.mode = .cruby ∨ ps.length < 9223372036854775807) :
    ∃ ys, table aeMs (k + 4) "pair_index" [.ref "Hash" pa, .int k0, .int v0] c st =
      (.ok (idxVal (ps.findIdx? (fun p => decide (p = (k0, v0))))), { st with heap := st.heap ++ ys }) := by
  let H := st.heap ++ [HeapObj.arr [.int k0, .int v0]]
  let S : St := { st with env := [("h", .ref "Hash" pa), ("k", .int k0), ("v", .int v0)], heap := H }
  have hokH : ArrOk H := hok.append (by simp [HeapObj.noMark])
  have haH : hashGet H pa = some (ps.map (fun p => (.int p.1, .int p.2)), d, n) := hashGet_append_left ha
  have hoH : arrGet H st.heap.length = some [.int k0, .int v0] := arrGet_append_self _ _
  obtain ⟨ys, hfi⟩ := hash_find_index_pair_call (ms := aeMs) (k := k + 1) (k0 := .int k0) (v0 := .int v0) (c := c) (st := S)
    aeMs_fi haH (by simpa using hfuel) (by simpa using hm) hokH hoH trivial trivial
    (by intro kv hkv; obtain ⟨p, -, rfl⟩ := List.mem_map.1 hkv; exact ⟨trivial, trivial⟩)
  have hidx : (ps.map (fun p => ((Value.int p.1, Value.int p.2) : Value × Value))).findIdx? (fun kv => decide (kv = (.int k0, .int v0))) =
      ps.findIdx? (fun p => decide (p = (k0, v0))) := by
    rw [List.findIdx?_map]; congr 1
  rw [hidx] at hfi
  have hfb : enumFallback "Hash" "find_index" false = true := by decide
  have hb : denote (table aeMs (k + 3)) ArrayEq.«pair_index».body c
      { st with env := ["h", "k", "v"].zip [Value.ref "Hash" pa, .int k0, .int v0] } =
      (.ok (idxVal (ps.findIdx? (fun p => decide (p = (k0, v0))))), { S with heap := H ++ ys }) := by
    rw [ArrayEq.Code.«pair_index_eq»]
    simp only [ArrayEq.Code.«pair_index», RubyM.bind_run, var_run, bindO_ok]
    simp [arrLit, allocO, dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey]
    simpa [methodKey, S, H] using hfi
  refine ⟨[HeapObj.arr [.int k0, .int v0]] ++ ys, ?_⟩
  rw [table_call (m := ArrayEq.«pair_index») rfl rfl hb]
  simp [S, H]

end SpinelSem.Specs.ArrayEq
