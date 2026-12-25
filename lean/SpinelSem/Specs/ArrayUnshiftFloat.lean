import SpinelSem.FromRuby.ArrayUnshiftFloat
import SpinelSem.ShiftUniqLemmas
import SpinelSem.SpecSupport
import SpinelSem.UnshiftInsertLemmas

/-!
# tests/programs/array_unshift_float.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayUnshiftFloat.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayUnshiftFloat.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayUnshiftFloat.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayUnshiftFloat

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_unshift_float.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayUnshiftFloat.program =
      { stdout := "[0, 1, 2, 3]\n[0, 1, 2, 3]\n[7, 8, 0, 1, 2, 3]\n[7, 8, 0, 1, 2, 3]\n7\n[1, 9, 2, 3]\n[1, 9, 2, 5, 3]\n[1, 9, 2, 5, 3, 6]\n[1, 9, 2, 5, 3, 6, nil, nil, 4]\n[1, 9, 2, 5, 3, 6, nil, nil, 4]\n[10, 11, 1, 9, 2, 5, 3, 6, nil, nil, 4]\nindex -4 too small for array; minimum: -3\n[1, 3, 4, 5, 7]\n[0, 1, 3, 4, 5, 7]\n[0, 1, 3, 4, 5, 7, 9]\n[2]\n[1.5, 2.0, 0.25]\n[1.5, 1.5, 0.25]\n[1.0, 2.0]\n[1, 3]\n1.5\n[2.0, 0.25, 2.0]\n1.0\nnil\n[1, 1.0, 2.5]\n[0.30000000000000004, 0.3]\n{1.5 => 11, 2.0 => 2, 1 => 3}\n2\nfalse\n{1.5 => 2, 2.5 => 1}\n{false => [1.25], true => [2.5, 3.75]}\n{0.5 => [1], 1.0 => [2], 1.5 => [3], 2.0 => [4]}\n[1.5, 2.5, 3.5]\n[1, 2, 3]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### Array#unshift・insert と、Float を含む uniq・-・delete

- `push_front(xs, v)` は `xs.unshift(v)`: `v` を先頭に足した列をその番地に書き、配列そのものを返す（`arr_unshift_run`）
- `insert_at(xs, i, v)` は `xs.insert(i, v)`: `0 ≤ i ≤ 長さ` なら `take i ++ [v] ++ drop i`（`arr_insert_run`・`arrInsertPos_nonneg`）、
  `i < -(長さ) - 1` なら IndexError
- `insert_sorted(xs, v)` は `while i < xs.length && xs[i] < v; i += 1; end; xs.insert(i, v)`: 小さい順に並んだ Integer の配列に
  `v` を入れた列 `insertSortedL` を書く。並びは小さい順のままで、元の列に `v` を足した並べ替え（while の不変条件）
- `dedup_f(xs)` は `xs.uniq`: NaN でも -0.0 でもない Float の配列なら `uniqL` の新しい配列（`arr_uniq_call`）
- `drop_f(xs, ys)` は `xs - ys`: NaN でも -0.0 でもない Float の配列どうしなら、`ys` にない `xs` の要素の新しい配列（`arr_diff_run`）
- `remove_f(xs, v)` は `xs.delete(v)`: NaN を含まない Float の配列から、`v` に `==` で等しい要素を取り除き、最後に取り除いた要素を
  返す（`arr_delete_float_run`）
-/

/-- array_unshift_float.rb のメソッド表。 -/
def aufMs : Methods := [ArrayUnshiftFloat.«push_front», ArrayUnshiftFloat.«insert_at», ArrayUnshiftFloat.«insert_sorted»,
  ArrayUnshiftFloat.«dedup_f», ArrayUnshiftFloat.«drop_f», ArrayUnshiftFloat.«remove_f»]

theorem aufMs_uniq : NoDef aufMs "Array#uniq" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`push_front` の仕様**: 配列 `xs`（番地 `b`）について、`push_front(xs, v)` は番地 `b` に `v :: xs` を書き、配列そのものを返す。 -/
theorem push_front_call (k b : Nat) (xs : List Value) (v : Value) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs) :
    table aufMs (k + 1) "push_front" [.ref "Array" b, v] c st = (.ok (.ref "Array" b), st.setHeap b (.arr (v :: xs))) := by
  have hfb : enumFallback "Array" "unshift" false = false := by decide
  have hs := arr_unshift_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("v", v)] }) ha [v]
  have hb : denote (table aufMs k) ArrayUnshiftFloat.«push_front».body c
      { st with env := ["xs", "v"].zip [Value.ref "Array" b, v] } =
      arraySendO c.mode b "unshift" [v] { st with env := [("xs", .ref "Array" b), ("v", v)] } := by
    rw [ArrayUnshiftFloat.Code.«push_front_eq»]
    simp only [ArrayUnshiftFloat.Code.«push_front», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  rw [hs] at hb
  rw [table_call (m := ArrayUnshiftFloat.«push_front») rfl rfl hb]
  simp [St.setHeap]

/-- **`insert_at` の仕様**: 配列 `xs`（番地 `b`）と `0 ≤ i ≤ 長さ` について、`insert_at(xs, i, v)` は番地 `b` に
`xs.take i ++ [v] ++ xs.drop i` を書き、配列そのものを返す。 -/
theorem insert_at_call (k b i : Nat) (xs : List Value) (v : Value) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs)
    (hi : i ≤ xs.length) (hi30 : i ≤ 2 ^ 30) :
    table aufMs (k + 1) "insert_at" [.ref "Array" b, .int i, v] c st =
      (.ok (.ref "Array" b), st.setHeap b (.arr (xs.take i ++ [v] ++ xs.drop i))) := by
  have hfb : enumFallback "Array" "insert" false = false := by decide
  have hs := arr_insert_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("i", .int i), ("v", v)] }) ha i v []
  rw [arrInsertPos_nonneg (by omega) (by exact_mod_cast hi30)] at hs
  simp only [Int.toNat_natCast, arrInsertAt_le hi] at hs
  have hb : denote (table aufMs k) ArrayUnshiftFloat.«insert_at».body c
      { st with env := ["xs", "i", "v"].zip [Value.ref "Array" b, Value.int i, v] } =
      arraySendO c.mode b "insert" [.int i, v] { st with env := [("xs", .ref "Array" b), ("i", .int i), ("v", v)] } := by
    rw [ArrayUnshiftFloat.Code.«insert_at_eq»]
    simp only [ArrayUnshiftFloat.Code.«insert_at», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  rw [hs] at hb
  rw [table_call (m := ArrayUnshiftFloat.«insert_at») rfl rfl hb]
  simp [St.setHeap]

/-- **`insert_at` が IndexError で止まる**: `long` に収まる `i < -(長さ) - 1` なら状態を変えずに IndexError（メッセージは CRuby と同じ）。 -/
theorem insert_at_small_call (k b : Nat) (i : Int) (xs : List Value) (v : Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some xs) (hi : i < -(xs.length : Int) - 1) (hlo : -9223372036854775808 ≤ i) :
    table aufMs (k + 1) "insert_at" [.ref "Array" b, .int i, v] c st =
      (.error (.exc "IndexError" ("index " ++ toString i ++ " too small for array; minimum: " ++ toString (-(xs.length : Int) - 1))), st) := by
  have hfb : enumFallback "Array" "insert" false = false := by decide
  have hs := arr_insert_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("i", .int i), ("v", v)] }) ha i v []
  rw [arrInsertPos_small hi hlo] at hs
  have hb : denote (table aufMs k) ArrayUnshiftFloat.«insert_at».body c
      { st with env := ["xs", "i", "v"].zip [Value.ref "Array" b, Value.int i, v] } =
      arraySendO c.mode b "insert" [.int i, v] { st with env := [("xs", .ref "Array" b), ("i", .int i), ("v", v)] } := by
    rw [ArrayUnshiftFloat.Code.«insert_at_eq»]
    simp only [ArrayUnshiftFloat.Code.«insert_at», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  simp only at hs
  rw [hs] at hb
  rw [table_call_error (m := ArrayUnshiftFloat.«insert_at») rfl rfl hb]
  simp [excFix, aryHugeIdx]

/-- **`dedup_f` の仕様**: NaN でも -0.0 でもない Float の配列 `fs` について、`dedup_f(xs)`（`xs.uniq`）は、前から見てはじめて出た
要素だけを残した列 `uniqL fs` の新しい配列を返す。その列には同じ要素が2度出ず、要素は `fs` の要素と同じ。 -/
theorem dedup_f_call (k b : Nat) (fs : List Float.Model) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (fs.map .float)) (hfuel : fs.length < c.fuel) (hok : ∀ f ∈ fs, floatKeyOk f = true) :
    ∃ t a, table aufMs (k + 2) "dedup_f" [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) a = some ((uniqL fs).map .float) ∧ (uniqL fs).Nodup ∧ ∀ f, f ∈ uniqL fs ↔ f ∈ fs := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  obtain ⟨t, a, hcall, hag⟩ := arr_uniq_call (ms := aufMs) (k := k) (b := b) (xs := fs.map .float) (c := c) (st := S)
    aufMs_uniq ha (by simpa using hfuel) (by intro x hx; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx; simpa using hok f hf)
  have hfb : enumFallback "Array" "uniq" false = true := by decide
  have hb : denote (table aufMs (k + 1)) ArrayUnshiftFloat.«dedup_f».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } = (.ok (.ref "Array" a), { S with heap := st.heap ++ t }) := by
    rw [ArrayUnshiftFloat.Code.«dedup_f_eq»]
    simp only [ArrayUnshiftFloat.Code.«dedup_f», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, methodKey]
    simpa [methodKey, S] using hcall
  have hmap : uniqL (fs.map Value.float) = (uniqL fs).map Value.float :=
    uniqAux_map Value.float (fun a b h => by cases h; rfl) fs []
  refine ⟨t, a, ?_, by simpa [hmap] using hag, uniqL_nodup fs, fun f => mem_uniqL⟩
  rw [table_call (m := ArrayUnshiftFloat.«dedup_f») rfl rfl hb]

/-- **`drop_f` の仕様**: NaN でも -0.0 でもない Float の配列 `fs`（番地 `a`）と `gs`（番地 `b`）について、`drop_f(xs, ys)`
（`xs - ys`）は、`gs` にない `fs` の要素を順に並べた新しい配列をヒープの末尾に作って返す。 -/
theorem drop_f_call (k a b : Nat) (fs gs : List Float.Model) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (fs.map .float)) (hb : arrGet st.heap b = some (gs.map .float))
    (hfs : ∀ f ∈ fs, floatKeyOk f = true) (hgs : ∀ g ∈ gs, floatKeyOk g = true) :
    table aufMs (k + 1) "drop_f" [.ref "Array" a, .ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((fs.filter (fun f => !gs.any (fun g => decide (g = f)))).map .float)] }) := by
  let S : St := { st with env := [("xs", .ref "Array" a), ("ys", .ref "Array" b)] }
  have hd := arr_diff_run (mode := c.mode) (st := S) ha hb (by simpa [List.all_map] using hfs)
    (by simpa [List.all_map] using hgs)
  rw [List.filter_map] at hd
  have hf : ((fun x => !(List.map Value.float gs).contains x) ∘ Value.float) = (fun f : Float.Model => !gs.any (fun g => decide (g = f))) := by
    funext x; simp only [Function.comp, contains_map_float]
  rw [hf] at hd
  have hbody : denote (table aufMs k) ArrayUnshiftFloat.«drop_f».body c
      { st with env := ["xs", "ys"].zip [Value.ref "Array" a, Value.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), { S with heap := st.heap ++ [.arr ((fs.filter (fun f => !gs.any (fun g => decide (g = f)))).map .float)] }) := by
    rw [ArrayUnshiftFloat.Code.«drop_f_eq»]
    simp only [ArrayUnshiftFloat.Code.«drop_f», RubyM.bind_run, var_run, bindO_ok]
    simp [Env.lookup, List.lookup, binop]
    simpa [S, allocO] using hd
  rw [table_call (m := ArrayUnshiftFloat.«drop_f») rfl rfl hbody]

/-- **`remove_f` の仕様**: NaN を含まない Float の配列 `fs`（番地 `b`）と NaN でない `v` について、`remove_f(xs, v)`
（`xs.delete(v)`）は、`v` に `==` で等しい要素があれば、それを全部取り除いた列を番地 `b` に書いて最後に取り除いた要素を返し、
なければ状態を変えずに nil を返す。 -/
theorem remove_f_call (k b : Nat) (fs : List Float.Model) (v : Float.Model) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (fs.map .float)) (hn : ∀ f ∈ fs, f.isNaN = false) (hv : v.isNaN = false) :
    table aufMs (k + 1) "remove_f" [.ref "Array" b, .float v] c st =
      match (fs.filter (fun f => fEq f v)).getLast? with
      | some r => (.ok (.float r), st.setHeap b (.arr ((fs.filter (fun f => !fEq f v)).map .float)))
      | none => (.ok .nil, st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("v", .float v)] }
  have hfb : enumFallback "Array" "delete" false = false := by decide
  have hd := arr_delete_float_run (mode := c.mode) (st := S) ha hn hv
  have hb : denote (table aufMs k) ArrayUnshiftFloat.«remove_f».body c
      { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.float v] } = arraySendO c.mode b "delete" [.float v] S := by
    rw [ArrayUnshiftFloat.Code.«remove_f_eq»]
    have hr : arrSearchRoute S.heap b "delete" [.float v] = none := by
      have hS : arrGet S.heap b = some (fs.map .float) := ha
      simp [arrSearchRoute, arrGetF, hS, arrSearchCands, eqMayCall]
    simp only [ArrayUnshiftFloat.Code.«remove_f», RubyM.bind_run, var_run, bindO_ok]
    exact dispatch_array_search _ b (by simp) _ hr
  rw [hd] at hb
  cases hl : (fs.filter (fun f => fEq f v)).getLast? with
  | none =>
    rw [hl] at hb
    rw [table_call (m := ArrayUnshiftFloat.«remove_f») rfl rfl hb]
  | some r =>
    rw [hl] at hb
    rw [table_call (m := ArrayUnshiftFloat.«remove_f») rfl rfl hb]
    simp [S, St.setHeap]

/-- 先頭から `j` 個のあとが `p` で落とした残りと同じなら、先頭の `j` 個は `p` で取った列。 -/
theorem take_eq_takeWhile_of_drop {α : Type} {p : α → Bool} {xs : List α} {j : Nat}
    (h : xs.drop j = xs.dropWhile p) : xs.take j = xs.takeWhile p := by
  have e2 := List.takeWhile_append_dropWhile (p := p) (l := xs)
  have e3 : xs.take j ++ xs.dropWhile p = xs.takeWhile p ++ xs.dropWhile p := by
    calc xs.take j ++ xs.dropWhile p = xs.take j ++ xs.drop j := by rw [h]
      _ = xs := List.take_append_drop j xs
      _ = _ := e2.symm
  exact List.append_inj_left' e3 rfl

/-- **`insert_sorted` の仕様**: Integer の配列 `ns`（番地 `b`）について、`insert_sorted(xs, v)` は番地 `b` に
`insertSortedL ns v`（`v` より小さい先頭の部分のあとに `v` を入れた列）を書き、配列そのものを返す。`ns` が小さい順に並んでいれば
結果も小さい順で（`insertSortedL_sorted`）、どの場合も結果は `v :: ns` の並べ替え（`insertSortedL_perm`）。
要素の数が Integer の範囲（Spinel のモード）と繰り返しの上限に収まることを前提にする。 -/
theorem insert_sorted_call (k b : Nat) (ns : List Int) (v : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) (hlen : ns.length < 2 ^ 30) :
    table aufMs (k + 1) "insert_sorted" [.ref "Array" b, .int v] c st =
      (.ok (.ref "Array" b), st.setHeap b (.arr ((insertSortedL ns v).map .int))) := by
  have hfbl : enumFallback "Array" "length" false = false := by decide
  have hfbi : enumFallback "Array" "[]" false = false := by decide
  have hfbn : enumFallback "Array" "insert" false = false := by decide
  have hfz : ∀ n : Int, 0 ≤ n → n ≤ ns.length → Fits c.mode n := fun n h0 h1 =>
    fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  let pv : Int → Bool := fun x => decide (x < v)
  let D := ns.dropWhile pv
  have hb : ∃ S, denote (table aufMs k) ArrayUnshiftFloat.«insert_sorted».body c
      { st with env := ["xs", "v"].zip [Value.ref "Array" b, Value.int v] } =
      (.ok (.ref "Array" b), S) ∧ S.out = st.out ∧ S.heap = st.heap.set b (.arr ((insertSortedL ns v).map .int)) := by
    rw [ArrayUnshiftFloat.Code.«insert_sorted_eq»]
    simp only [ArrayUnshiftFloat.Code.«insert_sorted», RubyM.bind_run, bindO_ok, lit_run (hfz 0 (by omega) (by omega)),
      assign_run]
    generalize hW : whileM _ _ c _ = W
    let P : St → Prop := fun t => t.out = st.out ∧ t.heap = st.heap ∧ t.env.lookup "xs" = .ref "Array" b ∧
      t.env.lookup "v" = .int v ∧ ∃ j : Nat, j ≤ ns.length ∧ t.env.lookup "i" = .int j ∧ (ns.drop j).dropWhile pv = D
    let Q : St → Prop := fun t => t.out = st.out ∧ t.heap = st.heap ∧ t.env.lookup "xs" = .ref "Array" b ∧
      t.env.lookup "v" = .int v ∧ ∃ j : Nat, j ≤ ns.length ∧ t.env.lookup "i" = .int j ∧ ns.drop j = D
    let μ : St → Nat := fun t => match t.env.lookup "i" with
      | .int j => ns.length - j.toNat
      | _ => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 => exact ⟨rfl, rfl, by simp [rubym], by simp [rubym], 0, by omega, by simp [rubym], rfl⟩
    case μ0 => simp [μ, rubym]; omega
    case step =>
      clear hW
      rintro t ⟨hout, hh, hx, hv, j, hjL, hi, hD⟩
      have hlenr : arraySendO c.mode b "length" [] t = (.ok (.int (ns.map Value.int).length), t) := by
        simp [arraySendO, hh, ha]
      by_cases hj : j < ns.length
      · have hidx := arr_index_run (mode := c.mode) (st := t) hh ha j
        have hix : arrIndexE (ns.map Value.int) j = .ok (.int ns[j]) := by
          rw [arrIndexE_natCast (by simpa using hj), List.getElem_map]
        refine ⟨.bool (pv ns[j]), t, ?_, ?_, ?_⟩
        · simp [rubym, hi, hx, hv, andM_run, dispatch, dispatchO, hfbl, hfbi, hlenr, hidx, hix, binop_int, evalBinOp_lt,
            liftE, show (j : Int) < ns.length by omega, pv]
        · intro hc
          simp only [truthy_bool] at hc
          refine ⟨.int (j + 1), { t with env := t.env.set "i" (.int ((j : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp [rubym, hi, evalBinOp_add (hfz ((j : Int) + 1) (by omega) (by omega)), liftE,
              lit_run (hfz 1 (by omega) (by omega))]
          · refine ⟨hout, hh, by simp [rubym, hx], by simp [rubym, hv], j + 1, by omega, by simp [rubym], ?_⟩
            rw [← hD, List.drop_eq_getElem_cons hj, List.dropWhile_cons_of_pos hc]
          · simp only [μ, hi, Env.lookup_set_self]; omega
        · intro hc
          simp only [truthy_bool] at hc
          refine ⟨hout, hh, hx, hv, j, hjL, hi, ?_⟩
          rw [← hD, List.drop_eq_getElem_cons hj, List.dropWhile_cons_of_neg (by simp [hc])]
      · have hjL' : j = ns.length := by omega
        refine ⟨.bool false, t, ?_, by simp, ?_⟩
        · simp [rubym, hi, hx, andM_run, dispatch, dispatchO, hfbl, hlenr, binop_int, evalBinOp_lt, liftE,
            show ¬ (j : Int) < ns.length by omega]
        · intro _
          refine ⟨hout, hh, hx, hv, j, hjL, hi, ?_⟩
          rw [← hD, hjL', List.drop_length]; rfl
    obtain ⟨t, rfl, hout, hh, hx, hv, j, hjL, hi, hjD⟩ := hres
    have htake := take_eq_takeWhile_of_drop hjD
    have hins := arr_insert_run (mode := c.mode) (st := t) (by rw [hh]; exact ha) j (.int v) []
    have hjL2 : j ≤ (ns.map Value.int).length := by simpa using hjL
    rw [arrInsertPos_nonneg (by omega) (by omega)] at hins
    simp only [Int.toNat_natCast, arrInsertAt_le hjL2] at hins
    refine ⟨t.setHeap b (.arr ((ns.map Value.int).take j ++ [.int v] ++ (ns.map Value.int).drop j)), ?_, by
      simp [St.setHeap, hout], ?_⟩
    · simp [rubym, hi, hx, hv, dispatch, dispatchO, hfbn, hins]
    · simp [St.setHeap, hh, insertSortedL, ← List.map_take, ← List.map_drop, htake, hjD, D, pv]
  obtain ⟨S, hb, hSo, hSh⟩ := hb
  rw [table_call (m := ArrayUnshiftFloat.«insert_sorted») rfl rfl hb]
  cases st; simp_all [St.setHeap]

end SpinelSem.Specs.ArrayUnshiftFloat
