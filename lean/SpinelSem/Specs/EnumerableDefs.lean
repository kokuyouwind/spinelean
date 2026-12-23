import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumerableDefs
import SpinelSem.ArrFindLemmas
import SpinelSem.PredIndexLemmas
import SpinelSem.DropWhileLemmas
import SpinelSem.EnumMoreLemmas
import SpinelSem.NumMixLemmas
import SpinelSem.ComparableLemmas
import SpinelSem.EnumerableLemmas
import SpinelSem.ArrFilterGrepLemmas
import SpinelSem.TallyGroupLemmas
import SpinelSem.ArrMinmaxFlatLemmas

/-!
# tests/programs/enumerable_defs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumerableDefs.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumerableDefs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumerableDefs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumerableDefs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerable_defs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumerableDefs.program =
      { stdout := "[[3, 1, 1, 5, 9], [4, 2, 6]]\n{0 => [3, 9, 6], 1 => [1, 4, 1], 2 => [5, 2]}\n4\n1\n[4, 3]\n[1, 9]\n[9, 1]\n[nil, nil]\n[40, 20, 60]\n[3, 1, 4, 1, 5, 5, 9, 9, 2, 6, 6]\n5\n8\ntrue\ntrue\ntrue\ntrue\nfalse\n5\n4\n[3, 1, 4, 1]\n[5, 9, 2, 6]\n{3 => 1, 1 => 2, 4 => 1, 5 => 1, 9 => 1, 2 => 1, 6 => 1}\n{1 => 12, 3 => 1, 4 => 1, 5 => 1, 9 => 1, 2 => 1, 6 => 1}\n[3, 4, 2]\n[300, 400, 200]\n[1, 1, 5, 9, 6]\n\"a\"\ncomparison of String with 1 failed\ncomparison of Integer with :a failed\nno implicit conversion of false into Hash\ntrue\ntrue\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! Spinel の builtins/enumerable.rb の定義（`__enum_<名前>(recv)`）を、Array の受け手で組み込みのメソッドと比べる。
ブロックは状態を変えずに `q x` を返すものとする（`hq`）。

- `any?`・`all?`・`none?`・`find`・`find_index`・`take_while`・`drop_while`・`count`: 結果がちょうど一致する（`*_eq_builtin`）
- `min_by`・`max_by`: ブロックの値が Integer のとき一致する
- `partition`: 返す組の中身は同じ。新しい配列を作る順だけが違う（`partition_vs_builtin`）
- `filter_map`・`one?`・`group_by`・`grep`・`grep_v`（ブロックつきとなし）・`tally`（Hash を渡さない）: 結果がちょうど一致する
  （`group_by`・`tally` は値が Hash のキーにできる種類の値のとき、`grep`・`grep_v` は `pat === x` が状態を変えないとき）

`<名前>_call` が Spinel の定義の結果、`arr_<名前>_call` が組み込みの結果を具体的に書いた定理。 -/

theorem any_call (ms : Methods) (hn : ms.find? (blockName "__enum_any?") = none)
    (ht : blockTarget? ms (blockName "__enum_any?") = some "__enum_any?")
    (hf : ms.find? "__enum_any?" = some EnumerableDefs.«__enum_any?») {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_any?") [.ref "Array" b] c st =
      (.ok (.bool (xs.any (fun x => (q x).truthy))), st) := by
  let p : Value → Bool := fun x => (q x).truthy
  let ans : Value := .bool (xs.any p)
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_any?».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_any?».params.zip [.ref "Array" b] } =
      (.ok ans, S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_any?_eq»]
    simp [EnumerableDefs.Code.«__enum_any?», EnumerableDefs.«__enum_any?», rubym, blockGivenM_run, var, Env.set, List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("found", Value.bool false), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "found" s.env = some (.bool false) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "x" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "found" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp -implicitDefEqProofs only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp -implicitDefEqProofs only [ans, hany, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp -implicitDefEqProofs only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp [bindO, hr, hany, hsh, hso, hsf, ans]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [ans, p]

theorem all_call (ms : Methods) (hn : ms.find? (blockName "__enum_all?") = none)
    (ht : blockTarget? ms (blockName "__enum_all?") = some "__enum_all?")
    (hf : ms.find? "__enum_all?" = some EnumerableDefs.«__enum_all?») {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_all?") [.ref "Array" b] c st =
      (.ok (.bool (xs.all (fun x => (q x).truthy))), st) := by
  let p : Value → Bool := fun x => (q x).truthy
  let ans : Value := .bool (xs.all p)
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_all?».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_all?».params.zip [.ref "Array" b] } =
      (.ok ans, S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_all?_eq»]
    simp [EnumerableDefs.Code.«__enum_all?», EnumerableDefs.«__enum_all?», rubym, blockGivenM_run, var, Env.set, List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("result", Value.bool true), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "result" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "x" s.env = none ∧ (xs.take i).find? (fun x => !p x) = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "result" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = false
      · right
        simp -implicitDefEqProofs only [hp, Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hall : xs.all p = false := all_false_of_mem hxi hp
        simp -implicitDefEqProofs only [ans, hall, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = true := by simpa using hp
        simp -implicitDefEqProofs only [hp', ite_true]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf (by simp [p, hp'])⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hnone : xs.find? (fun x => !p x) = none := by simpa [List.take_of_length_le] using hnf
      have hall : xs.all p = true := all_of_find_not_none hnone
      simp [bindO, hr, hall, hsh, hso, hsf, ans]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [ans, p]

theorem none_call (ms : Methods) (hn : ms.find? (blockName "__enum_none?") = none)
    (ht : blockTarget? ms (blockName "__enum_none?") = some "__enum_none?")
    (hf : ms.find? "__enum_none?" = some EnumerableDefs.«__enum_none?») {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_none?") [.ref "Array" b] c st =
      (.ok (.bool (!xs.any (fun x => (q x).truthy))), st) := by
  let p : Value → Bool := fun x => (q x).truthy
  let ans : Value := .bool (!xs.any p)
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_none?».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_none?».params.zip [.ref "Array" b] } =
      (.ok ans, S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_none?_eq»]
    simp [EnumerableDefs.Code.«__enum_none?», EnumerableDefs.«__enum_none?», rubym, blockGivenM_run, var, Env.set, List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("result", Value.bool true), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "result" s.env = some (.bool true) ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "x" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "result" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp -implicitDefEqProofs only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp -implicitDefEqProofs only [ans, hany, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]; rfl
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp -implicitDefEqProofs only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp [bindO, hr, hany, hsh, hso, hsf, ans]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [ans, p]

theorem find_call (ms : Methods) (hn : ms.find? (blockName "__enum_find") = none)
    (ht : blockTarget? ms (blockName "__enum_find") = some "__enum_find")
    (hf : ms.find? "__enum_find" = some EnumerableDefs.«__enum_find») {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_find") [.ref "Array" b] c st =
      (.ok ((xs.find? (fun x => (q x).truthy)).getD .nil), st) := by
  let p : Value → Bool := fun x => (q x).truthy
  let ans : Value := (xs.find? p).getD .nil
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_find».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_find».params.zip [.ref "Array" b] } =
      (.ok ans, S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_find_eq»]
    simp [EnumerableDefs.Code.«__enum_find», EnumerableDefs.«__enum_find», rubym, blockGivenM_run, var, Env.set, List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("found", Value.nil), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "found" s.env = some .nil ∧ List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup "x" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "found" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, Env.lookup_set_self, yieldM, yieldO, hm1, hc, hq', var]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp -implicitDefEqProofs only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hfind : xs.find? p = some xs[i] := find?_of_take_none hi hnf hp
        simp -implicitDefEqProofs only [ans, hfind, Option.getD_some, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp -implicitDefEqProofs only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      simp [bindO, hr, hnone, hsh, hso, hsf, ans]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [ans, p]

theorem find_index_call (ms : Methods) (hn : ms.find? (blockName "__enum_find_index") = none)
    (ht : blockTarget? ms (blockName "__enum_find_index") = some "__enum_find_index")
    (hf : ms.find? "__enum_find_index" = some EnumerableDefs.«__enum_find_index») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_find_index") [.ref "Array" b] c st =
      (.ok (idxVal (xs.findIdx? (fun x => (q x).truthy))), st) := by
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let p : Value → Bool := fun x => (q x).truthy
  let ans : Value := idxVal (xs.findIdx? p)
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_find_index».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_find_index».params.zip [.ref "Array" b] } =
      (.ok ans, S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_find_index_eq»]
    simp [EnumerableDefs.Code.«__enum_find_index», EnumerableDefs.«__enum_find_index», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("i", Value.int 0), ("idx", Value.nil), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "idx" s.env = some .nil ∧ List.lookup "i" s.env = some (.int i) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧ (xs.take i).find? p = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "idx" s.env = some ans
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hI, hm, hx, hnf⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hI1 : List.lookup "i" (s.env.set "x" xs[i]) = some (.int i) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hI
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hfi : Fits c.mode ((i : Int) + 1) := by have := hfits (i + 1) (by omega); simpa using this
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
        hI1, binop, binopO, lit_run hf1, evalBinOp_add hfi]
      by_cases hp : (q xs[i]).truthy = true
      · right
        simp -implicitDefEqProofs only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp -implicitDefEqProofs only [ans, findIdx?_of_take_none hi hnf hp, idxVal, restoreVars, hx]
        simp -implicitDefEqProofs only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp -implicitDefEqProofs only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx] <;>
          simp -implicitDefEqProofs only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, blockMarker] <;> simp [blockMarker] at hm <;> exact hm
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf, ans]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf, ans]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [ans, p]

theorem set_last (h : Heap) (o o' : HeapObj) : (h ++ [o]).set h.length o' = h ++ [o'] := by
  simp [List.set_append_right]

theorem takeWhile_of_all {xs : List α} {p : α → Bool} (h : xs.all p = true) : xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp at h; simp [List.takeWhile, h.1, ih (List.all_eq_true.2 h.2)]

theorem takeWhile_of_take_all {xs : List α} {p : α → Bool} {i : Nat} (hi : i < xs.length)
    (hall : (xs.take i).all p = true) (hp : p xs[i] = false) : xs.takeWhile p = xs.take i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => simp at hp; simp [List.takeWhile, hp]
    | succ i =>
      simp at hall hp
      simp [List.takeWhile, hall.1, ih (by simpa using hi) (List.all_eq_true.2 hall.2) hp]

theorem take_while_call (ms : Methods) (hn : ms.find? (blockName "__enum_take_while") = none)
    (ht : blockTarget? ms (blockName "__enum_take_while") = some "__enum_take_while")
    (hf : ms.find? "__enum_take_while" = some EnumerableDefs.«__enum_take_while») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_take_while") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (xs.takeWhile (fun x => (q x).truthy))] }) := by
  let p : Value → Bool := fun x => (q x).truthy
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_take_while».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_take_while».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.takeWhile p)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_take_while_eq»]
    simp [EnumerableDefs.Code.«__enum_take_while», EnumerableDefs.«__enum_take_while», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr (xs.take i)] ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧ (xs.take i).all p
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ++ [.arr (xs.takeWhile p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H)
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx, hall⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hm hx
      subst hsh hso hsf
      change List.lookup "out" se = _ at hr
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr (xs.take i)], st.frames⟩ = (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr (xs.take i)], st.frames⟩) := fun e => hq _ hxi _ rfl
      simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self, hr1]
      by_cases hp : (q xs[i]).truthy = true
      · left
        simp -implicitDefEqProofs only [hp, ite_true]
        rw [dispatch_array]
        have hH : arrGet (st.heap ++ [.arr (xs.take i)]) H = some (xs.take i) := arrGet_append_self _ _
        rw [arr_shovel_run rfl hH]
        simp [handleO, excO, St.setHeap]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?heap, rfl, rfl, ?o, ?m, ?x, ?all⟩
        case heap => rw [set_last, List.take_add_one, List.getElem?_eq_getElem hi]
        case o => simp -implicitDefEqProofs only [restoreVars, hx]; rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        case m => simp -implicitDefEqProofs only [restoreVars, hx]; rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        case x => simp -implicitDefEqProofs only [restoreVars, hx]; rw [lookup_filter_self]
        case all =>
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hall]
          simp -implicitDefEqProofs only [List.all_cons, List.all_nil, p, hp, Bool.and_true]
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp -implicitDefEqProofs only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ?_, rfl, rfl, ?_⟩
        · rw [takeWhile_of_take_all hi hall hp']
        · simp -implicitDefEqProofs only [restoreVars, hx]
          rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1, arrGet_append hbl]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hall⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      have hall' : xs.all p := by simpa [List.take_of_length_le] using hall
      have htw : xs.takeWhile p = xs := takeWhile_of_all hall'
      simp [bindO, hr, hsh, hso, hsf, htw, List.take_of_length_le]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hr, hsh, hso, hsf]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [p, H]

theorem dropWhile_snoc {l : List α} {p : α → Bool} (x : α) :
    (l ++ [x]).dropWhile p = if l.all p then (if p x then [] else [x]) else l.dropWhile p ++ [x] := by
  induction l with
  | nil => by_cases h : p x <;> simp [List.dropWhile, h]
  | cons y ys ih => by_cases h : p y <;> simp [List.dropWhile, h, ih]

theorem dropWhile_nil_of_all {l : List α} {p : α → Bool} (h : l.all p = true) : l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp at h; simp [List.dropWhile, h.1, ih (List.all_eq_true.2 h.2)]

theorem drop_while_call (ms : Methods) (hn : ms.find? (blockName "__enum_drop_while") = none)
    (ht : blockTarget? ms (blockName "__enum_drop_while") = some "__enum_drop_while")
    (hf : ms.find? "__enum_drop_while" = some EnumerableDefs.«__enum_drop_while») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_drop_while") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (xs.dropWhile (fun x => (q x).truthy))] }) := by
  let p : Value → Bool := fun x => (q x).truthy
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_drop_while».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_drop_while».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.dropWhile p)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_drop_while_eq»]
    simp [EnumerableDefs.Code.«__enum_drop_while», EnumerableDefs.«__enum_drop_while», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("dropping", Value.bool true), ("out", Value.ref "Array" H), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr ((xs.take i).dropWhile p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup "dropping" s.env = some (.bool ((xs.take i).all p)) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hd, hm, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hd hm hx
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hd1 : List.lookup "dropping" (se.set "x" xs[i]) = some (.bool ((xs.take i).all p)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hd
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((xs.take i).dropWhile p)], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((xs.take i).dropWhile p)], st.frames⟩) := fun e => hq _ hxi _ rfl
      have hH : arrGet (st.heap ++ [.arr ((xs.take i).dropWhile p)]) H = some ((xs.take i).dropWhile p) :=
        arrGet_append_self _ _
      have htk : xs.take (i + 1) = xs.take i ++ [xs[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
      have hpush : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).dropWhile p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).dropWhile p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl hH]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hall1 : (xs.take (i + 1)).all p = ((xs.take i).all p && (q xs[i]).truthy) := by
        rw [htk, List.all_append]; simp [p]
      have hdw1 : (xs.take (i + 1)).dropWhile p = if (xs.take i).all p then (if (q xs[i]).truthy then [] else [xs[i]])
          else (xs.take i).dropWhile p ++ [xs[i]] := by rw [htk, dropWhile_snoc]
      have hr2 : List.lookup "out" ((se.set "x" xs[i]).set "dropping" (.bool false)) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr1
      have hx2 : List.lookup "x" ((se.set "x" xs[i]).set "dropping" (.bool false)) = some xs[i] := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_self]
      cases hA : (xs.take i).all p <;> cases hp : (q xs[i]).truthy <;> rw [hA] at hd1 hall1 hdw1 <;> rw [hp] at hall1 hdw1 <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hr1, hd1, andM_run, notM_run, hp, hpush, handleO, excO, hr2, hx2] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hdw1]; done)
        | (dsimp only; rw [hdw1]; simp [dropWhile_nil_of_all hA]; done)
        | (dsimp only; rw [hdw1]; rfl)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp -implicitDefEqProofs only [show ("dropping" = "x") = False by decide, ite_false, ite_true]; rw [hall1]; first | (rw [hd, hA]; rfl) | rfl)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1, arrGet_append hbl]; exact ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [p, H]

/-- **`__enum_any?` と組み込みの `Array#any?`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem any_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_any?") = none)
    (ht : blockTarget? ms (blockName "__enum_any?") = some "__enum_any?")
    (hf : ms.find? "__enum_any?" = some EnumerableDefs.«__enum_any?») (hms : NoDef ms "Array#any?&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_any?") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "any?")) [.ref "Array" b] c st := by
  rw [any_call ms hn ht hf hc ha hfuel hq, arr_any_call hms hc ha hfuel hq]

/-- **`__enum_all?` と組み込みの `Array#all?`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem all_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_all?") = none)
    (ht : blockTarget? ms (blockName "__enum_all?") = some "__enum_all?")
    (hf : ms.find? "__enum_all?" = some EnumerableDefs.«__enum_all?») (hms : NoDef ms "Array#all?&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_all?") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "all?")) [.ref "Array" b] c st := by
  rw [all_call ms hn ht hf hc ha hfuel hq, arr_all_call hms hc ha hfuel hq]

/-- **`__enum_none?` と組み込みの `Array#none?`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem none_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_none?") = none)
    (ht : blockTarget? ms (blockName "__enum_none?") = some "__enum_none?")
    (hf : ms.find? "__enum_none?" = some EnumerableDefs.«__enum_none?») (hms : NoDef ms "Array#none?&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_none?") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "none?")) [.ref "Array" b] c st := by
  rw [none_call ms hn ht hf hc ha hfuel hq, arr_none_call hms hc ha hfuel hq]

/-- **`__enum_find` と組み込みの `Array#find`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem find_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_find") = none)
    (ht : blockTarget? ms (blockName "__enum_find") = some "__enum_find")
    (hf : ms.find? "__enum_find" = some EnumerableDefs.«__enum_find») (hms : NoDef ms "Array#find&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_find") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "find")) [.ref "Array" b] c st := by
  rw [find_call ms hn ht hf hc ha hfuel hq, arr_find_call hms hc ha hfuel hq]

/-- **`__enum_find_index` と組み込みの `Array#find_index`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem find_index_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_find_index") = none)
    (ht : blockTarget? ms (blockName "__enum_find_index") = some "__enum_find_index")
    (hf : ms.find? "__enum_find_index" = some EnumerableDefs.«__enum_find_index») (hms : NoDef ms "Array#find_index&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_find_index") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "find_index")) [.ref "Array" b] c st := by
  rw [find_index_call ms hn ht hf hc ha hfuel hmode hq, arr_find_index_call hms hc ha hfuel hmode hq]

/-- **`__enum_take_while` と組み込みの `Array#take_while`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem take_while_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_take_while") = none)
    (ht : blockTarget? ms (blockName "__enum_take_while") = some "__enum_take_while")
    (hf : ms.find? "__enum_take_while" = some EnumerableDefs.«__enum_take_while») (hms : NoDef ms "Array#take_while&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_take_while") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "take_while")) [.ref "Array" b] c st := by
  rw [take_while_call ms hn ht hf hc ha hfuel hq, arr_take_while_call hms hc ha hfuel hmode (fun x hx s hs _ => hq x hx s hs)]

/-- **`__enum_drop_while` と組み込みの `Array#drop_while`**: 同じ関数 `q` のようにふるまうブロックなら、結果がちょうど一致する。 -/
theorem drop_while_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_drop_while") = none)
    (ht : blockTarget? ms (blockName "__enum_drop_while") = some "__enum_drop_while")
    (hf : ms.find? "__enum_drop_while" = some EnumerableDefs.«__enum_drop_while») (hms : NoDef ms "Array#drop_while&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_drop_while") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "drop_while")) [.ref "Array" b] c st := by
  rw [drop_while_call ms hn ht hf hc ha hfuel hq, arr_drop_while_call hms hc ha hfuel hmode (fun x hx s hs _ => hq x hx s hs)]


/-- `min_by`・`max_by` の1歩: まだなければ要素 `x` とそのキー、あればキーが `better` なら入れ替える。 -/
def byPick (better : Int → Int → Bool) (kf : Value → Int) : Option (Value × Int) → Value → Option (Value × Int)
  | none, x => some (x, kf x)
  | some (b, bk), x => if better (kf x) bk then some (x, kf x) else some (b, bk)

/-- `min_by`・`max_by` の値: キーが `better` な最初の要素（同じキーなら先のもの）。空なら nil。 -/
def byVal (better : Int → Int → Bool) (kf : Value → Int) (xs : List Value) : Value :=
  ((xs.foldl (byPick better kf) none).map Prod.fst).getD .nil

theorem min_by_call (ms : Methods) (hn : ms.find? (blockName "__enum_min_by") = none)
    (ht : blockTarget? ms (blockName "__enum_min_by") = some "__enum_min_by")
    (hf : ms.find? "__enum_min_by" = some EnumerableDefs.«__enum_min_by») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_min_by") [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (a < b)) kf xs), st) := by
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (a < b)) kf) none
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_min_by».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_min_by».params.zip [.ref "Array" b] } =
      (.ok (byVal (fun a b => decide (a < b)) kf xs), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_min_by_eq»]
    simp [EnumerableDefs.Code.«__enum_min_by», EnumerableDefs.«__enum_min_by», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "key", "c"] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "best" s.env = some (((P i).map Prod.fst).getD .nil) ∧
      List.lookup "best_key" s.env = some (((P i).map (fun e => Value.int e.2)).getD .nil) ∧
      List.lookup "found" s.env = some (.bool (P i).isSome) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧
      List.lookup "key" s.env = none ∧ List.lookup "c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hm, hx, hkey, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hm hx hkey hcv
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      have hP1 : P (i + 1) = byPick (fun a b => decide (a < b)) kf (P i) xs[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      simp -implicitDefEqProofs only [blockMarker] at hm
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, blockMarker]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_lt, lit_run, blockMarker]
        by_cases hlt : cmpI (kf xs[i]) bk < 0
        · have hlt' : kf xs[i] < bk := cmpI_neg.mp hlt
          simp -implicitDefEqProofs only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd, blockMarker]
        · have hlt' : ¬ kf xs[i] < bk := fun h => hlt (cmpI_neg.mpr h)
          simp -implicitDefEqProofs only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd, blockMarker]
    let E0 : Env := [("found", Value.bool false), ("best_key", Value.nil), ("best", Value.nil), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hb, hsh, hso, hsf, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all

theorem max_by_call (ms : Methods) (hn : ms.find? (blockName "__enum_max_by") = none)
    (ht : blockTarget? ms (blockName "__enum_max_by") = some "__enum_max_by")
    (hf : ms.find? "__enum_max_by" = some EnumerableDefs.«__enum_max_by») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_max_by") [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (b < a)) kf xs), st) := by
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (b < a)) kf) none
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_max_by».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_max_by».params.zip [.ref "Array" b] } =
      (.ok (byVal (fun a b => decide (b < a)) kf xs), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_max_by_eq»]
    simp [EnumerableDefs.Code.«__enum_max_by», EnumerableDefs.«__enum_max_by», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "key", "c"] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "best" s.env = some (((P i).map Prod.fst).getD .nil) ∧
      List.lookup "best_key" s.env = some (((P i).map (fun e => Value.int e.2)).getD .nil) ∧
      List.lookup "found" s.env = some (.bool (P i).isSome) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧
      List.lookup "key" s.env = none ∧ List.lookup "c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hm, hx, hkey, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hm hx hkey hcv
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      have hP1 : P (i + 1) = byPick (fun a b => decide (b < a)) kf (P i) xs[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      simp -implicitDefEqProofs only [blockMarker] at hm
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, blockMarker]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_gt, lit_run, blockMarker]
        by_cases hlt : 0 < cmpI (kf xs[i]) bk
        · have hlt' : bk < kf xs[i] := cmpI_pos.mp hlt
          simp -implicitDefEqProofs only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd, blockMarker]
        · have hlt' : ¬ bk < kf xs[i] := fun h => hlt (cmpI_pos.mpr h)
          simp -implicitDefEqProofs only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd, blockMarker]
    let E0 : Env := [("found", Value.bool false), ("best_key", Value.nil), ("best", Value.nil), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hb, hsh, hso, hsf, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all


theorem builtinEnumTarget_arrMinBy :
    builtinEnumTarget? "Array#min_by&" = some (enumrWrapM "Array" (enumByM "Array" "min_by" .lt), true) := by
  kernel_rfl

theorem arr_min_by_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int}
    (hms : NoDef ms "Array#min_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "min_by")) [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (a < b)) kf xs), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp -implicitDefEqProofs only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMinBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumByM, enumByE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, cmpChkE, cmpIntE]
  have hpr : ((cmpClassE "Array" (Expr.var enumY)).hasProcRet || (cmpReprE "Array" (Expr.var enumK)).hasProcRet ||
      (enumByNE "min_by" (BinOp.lt == BinOp.gt)).hasProcRet || (enumrNewE "min_by" (Expr.var cmpA)).hasProcRet) = false := by
    decide
  simp -implicitDefEqProofs only [hpr]
  generalize hB : Expr.seq _ _ = B
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (a < b)) kf) none
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (byVal (fun a b => decide (a < b)) kf xs), S) ∧
      S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumF,
      denoteArgs_nil, blockGivenM_run, blockMarker, orM_run]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (((P i).map Prod.fst).getD .nil) ∧
      List.lookup "%k" s.env = (P i).map (fun e => Value.int e.2) ∧
      List.lookup "%f" s.env = some (.bool (P i).isNone) ∧
      List.lookup "%block" s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hm, hx, hkey, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hm hx hkey hcv
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      have hP1 : P (i + 1) = byPick (fun a b => decide (a < b)) kf (P i) xs[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote, denoteArgs_cons, denoteArgs_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, hk]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, hii,
          binop, binopO, evalBinOp_lt, lit_run, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote,
          denoteArgs_cons, denoteArgs_nil]
        by_cases hlt : cmpI (kf xs[i]) bk < 0
        · have hlt' : kf xs[i] < bk := cmpI_neg.mp hlt
          simp -implicitDefEqProofs only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd]
        · have hlt' : ¬ kf xs[i] < bk := fun h => hlt (cmpI_neg.mpr h)
          simp -implicitDefEqProofs only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd]
    let E0 : Env := [("%r", Value.nil), ("%f", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    refine ⟨s', ?_, hso, hsh, hsf⟩
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hb, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_arrMaxBy :
    builtinEnumTarget? "Array#max_by&" = some (enumrWrapM "Array" (enumByM "Array" "max_by" .gt), true) := by
  kernel_rfl

theorem arr_max_by_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int}
    (hms : NoDef ms "Array#max_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "max_by")) [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (b < a)) kf xs), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp -implicitDefEqProofs only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMaxBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumByM, enumByE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, cmpChkE, cmpIntE]
  have hpr : ((cmpClassE "Array" (Expr.var enumY)).hasProcRet || (cmpReprE "Array" (Expr.var enumK)).hasProcRet ||
      (enumByNE "max_by" true).hasProcRet || (enumrNewE "max_by" (Expr.var cmpA)).hasProcRet) = false := by
    decide
  simp -implicitDefEqProofs only [hpr]
  generalize hB : Expr.seq _ _ = B
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (b < a)) kf) none
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (byVal (fun a b => decide (b < a)) kf xs), S) ∧
      S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, enumF,
      denoteArgs_nil, blockGivenM_run, blockMarker, orM_run]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (((P i).map Prod.fst).getD .nil) ∧
      List.lookup "%k" s.env = (P i).map (fun e => Value.int e.2) ∧
      List.lookup "%f" s.env = some (.bool (P i).isNone) ∧
      List.lookup "%block" s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hm, hx, hkey, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hm hx hkey hcv
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      have hP1 : P (i + 1) = byPick (fun a b => decide (b < a)) kf (P i) xs[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote, denoteArgs_cons, denoteArgs_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, hk]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, hii,
          binop, binopO, evalBinOp_gt, lit_run, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote,
          denoteArgs_cons, denoteArgs_nil]
        by_cases hlt : 0 < cmpI (kf xs[i]) bk
        · have hlt' : bk < kf xs[i] := cmpI_pos.mp hlt
          simp -implicitDefEqProofs only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd]
        · have hlt' : ¬ bk < kf xs[i] := fun h => hlt (cmpI_pos.mpr h)
          simp -implicitDefEqProofs only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd]
    let E0 : Env := [("%r", Value.nil), ("%f", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    refine ⟨s', ?_, hso, hsh, hsf⟩
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hb, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- **`__enum_min_by` と組み込みの `Array#min_by`**: 整数のキー `kf x` を返し状態を変えないブロックなら、結果がちょうど一致する
（どちらもキーが最小の最初の要素。空なら nil）。 -/
theorem min_by_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_min_by") = none)
    (ht : blockTarget? ms (blockName "__enum_min_by") = some "__enum_min_by")
    (hf : ms.find? "__enum_min_by" = some EnumerableDefs.«__enum_min_by») (hms : NoDef ms "Array#min_by&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_min_by") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "min_by")) [.ref "Array" b] c st := by
  rw [min_by_call ms hn ht hf hc ha hfuel hq, arr_min_by_call hms hc ha hfuel hq]

/-- **`__enum_max_by` と組み込みの `Array#max_by`**（`min_by_eq_builtin` と同じ形。キーが最大の最初の要素）。 -/
theorem max_by_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_max_by") = none)
    (ht : blockTarget? ms (blockName "__enum_max_by") = some "__enum_max_by")
    (hf : ms.find? "__enum_max_by" = some EnumerableDefs.«__enum_max_by») (hms : NoDef ms "Array#max_by&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_max_by") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "max_by")) [.ref "Array" b] c st := by
  rw [max_by_call ms hn ht hf hc ha hfuel hq, arr_max_by_call hms hc ha hfuel hq]

/-! ## partition と count -/

theorem arrGet_two_fst (h : Heap) (A B : List Value) : arrGet (h ++ [.arr A, .arr B]) h.length = some A := by
  simp [arrGet]
theorem arrGet_two_snd (h : Heap) (A B : List Value) : arrGet (h ++ [.arr A, .arr B]) (h.length + 1) = some B := by
  simp [arrGet]
theorem set_two_fst (h : Heap) (o1 o2 o : HeapObj) : (h ++ [o1, o2]).set h.length o = h ++ [o, o2] := by
  simp [List.set_append_right]
theorem set_two_snd (h : Heap) (o1 o2 o : HeapObj) : (h ++ [o1, o2]).set (h.length + 1) o = h ++ [o1, o] := by
  simp [List.set_append_right]

/-- **Spinel の `__enum_partition`**: 状態を変えずに `q x` を返すブロックなら、真の要素の配列・偽の要素の配列・その2つの組の
配列をこの順にヒープの末尾に置き、組の配列を返す。 -/
theorem partition_call (ms : Methods) (hn : ms.find? (blockName "__enum_partition") = none)
    (ht : blockTarget? ms (blockName "__enum_partition") = some "__enum_partition")
    (hf : ms.find? "__enum_partition" = some EnumerableDefs.«__enum_partition») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_partition") [.ref "Array" b] c st =
      (.ok (.ref "Array" (st.heap.length + 2)),
        { st with heap := st.heap ++ [.arr (xs.filter (fun x => (q x).truthy)), .arr (xs.filter (fun x => !(q x).truthy)),
          .arr [.ref "Array" st.heap.length, .ref "Array" (st.heap.length + 1)]] }) := by
  let p : Value → Bool := fun x => (q x).truthy
  let np : Value → Bool := fun x => !(q x).truthy
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_partition».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_partition».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" (H + 2)), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ [.arr (xs.filter p), .arr (xs.filter np), .arr [.ref "Array" H, .ref "Array" (H + 1)]] ∧
      S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_partition_eq»]
    simp [EnumerableDefs.Code.«__enum_partition», EnumerableDefs.«__enum_partition», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("no", Value.ref "Array" (H + 1)), ("yes", Value.ref "Array" H), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "yes" s.env = some (.ref "Array" H) ∧
      List.lookup "no" s.env = some (.ref "Array" (H + 1)) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hno, hm, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hno hm hx
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hy1 : List.lookup "yes" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hy
      have hno1 : List.lookup "no" (se.set "x" xs[i]) = some (.ref "Array" (H + 1)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hno
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p ++ [xs[i]]), .arr ((xs.take i).filter np)], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_fst _ _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_two_fst]
      have hpN : ∀ E, dispatch (table ms k) (.ref "Array" (H + 1)) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)], st.frames⟩ =
          (.ok (.ref "Array" (H + 1)), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_snd _ _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_two_snd]
      have hfp := filter_take_succ' p xs hi
      have hfn := filter_take_succ' np xs hi
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hy1, hno1, hp, hpY, hpN, handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp, hfn]; simp [p, np, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hno]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr [], .arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, hno, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hno, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [p, np, H]


theorem builtinEnumTarget_arrPartition :
    builtinEnumTarget? "Array#partition&" = some (enumMethod "Array" "partition" [] [] (enumNeedBlockE "partition"
     (.seq (.assign enumS (.arr [])) (.seq (enumFoldE (.arr [])
       (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (enumPushE enumS (.var enumX))))
       (.arr [.var enumR, .var enumS])))), true) := by
  kernel_rfl

/-- **組み込みの Array の `partition`**: 偽の要素の配列（`%s`）を先に、真の要素の配列（`%r`）を後に作り、組の配列を返す。 -/
theorem arr_partition_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value}
    (hms : NoDef ms "Array#partition&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "partition")) [.ref "Array" b] c st =
      (.ok (.ref "Array" (st.heap.length + 2)),
        { st with heap := st.heap ++ [.arr (xs.filter (fun x => !(q x).truthy)), .arr (xs.filter (fun x => (q x).truthy)),
          .arr [.ref "Array" (st.heap.length + 1), .ref "Array" st.heap.length]] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp -implicitDefEqProofs only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrPartition, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE, enumNeedBlockE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  let p : Value → Bool := fun x => (q x).truthy
  let np : Value → Bool := fun x => !(q x).truthy
  let H := st.heap.length
  have hbl := arrGet_lt ha
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" (H + 2)), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.filter np), .arr (xs.filter p), .arr [.ref "Array" (H + 1), .ref "Array" H]] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumS, denoteArgs_nil,
      blockMarker, blockGivenM_run, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let E0 : Env := [("%r", Value.ref "Array" (H + 1)), ("%s", Value.ref "Array" H), ("%block", Value.bool true),
      ("self", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" (H + 1)) ∧
      List.lookup "%s" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hs, hm, hx, hy, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hr hs hm hx hy hcv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "%x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hr1 : List.lookup "%r" (se.set "%x" xs[i]) = some (.ref "Array" (H + 1)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hs1 : List.lookup "%s" (se.set "%x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hs
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hpS : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np ++ [xs[i]]), .arr ((xs.take i).filter p)], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_fst _ _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_two_fst]
      have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" (H + 1)) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" (H + 1)), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_snd _ _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_two_snd]
      have hfp := filter_take_succ' p xs hi
      have hfn := filter_take_succ' np xs hi
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hr1, hs1, hp, hpS, hpR, handleO, excO, enumX, enumY, cmpVar, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp, hfn]; simp [p, np, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hs]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr [], .arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, hs, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hr, hs, hsh, hso, hsf, List.take_of_length_le, H, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, Env.lookup, List.lookup, blockMarker, selfKey] at h1 ⊢
  rw [h1]; cases st; simp_all [p, np, H]


/-- **Spinel の `__enum_count`**: 状態を変えずに `q x` を返すブロックなら、`q x` が真の要素の数を返し、状態を変えない
（Spinel モードでは数えた値が int64 に収まる長さを前提にする）。 -/
theorem count_call (ms : Methods) (hn : ms.find? (blockName "__enum_count") = none)
    (ht : blockTarget? ms (blockName "__enum_count") = some "__enum_count")
    (hf : ms.find? "__enum_count" = some EnumerableDefs.«__enum_count») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_count") [.ref "Array" b] c st =
      (.ok (.int (xs.countP (fun x => (q x).truthy))), st) := by
  have hfits := fits_of_n hmode
  have hf0 : Fits c.mode 0 := by have := hfits 0 (by omega); simpa using this
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let p : Value → Bool := fun x => (q x).truthy
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_count».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_count».params.zip [.ref "Array" b] } =
      (.ok (.int (xs.countP p)), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_count_eq»]
    simp [EnumerableDefs.Code.«__enum_count», EnumerableDefs.«__enum_count», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("n", Value.int 0), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "n" s.env = some (.int ((xs.take i).countP p)) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hN, hm, hx⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hN1 : List.lookup "n" (s.env.set "x" xs[i]) = some (.int ((xs.take i).countP p)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hN
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hle : (xs.take i).countP p ≤ i := by
        have := List.countP_le_length (p := p) (l := xs.take i); simp at this; omega
      have hfi : Fits c.mode (((xs.take i).countP p : Nat) + 1 : Int) := by
        have := hfits ((xs.take i).countP p + 1) (by omega); simpa using this
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      have hc1 := countP_take_succ p xs hi
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hN1, binop, binopO, lit_run hf1, evalBinOp_add hfi, hp, handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_⟩ <;>
        simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite] <;>
        first
        | (simp [hN, hc1, p, hp]; done)
        | (simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, by simp [E0], rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hN, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hN, hsh, hso, hsf, List.take_of_length_le]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [p]


/-- **`__enum_count` と組み込みの `Array#count`**（`map_eq_builtin` と同じ形）: 状態を変えないブロックなら、どちらもブロックの値が
真の要素の数を返し、状態を変えない。 -/
theorem count_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_count") = none)
    (ht : blockTarget? ms (blockName "__enum_count") = some "__enum_count")
    (hf : ms.find? "__enum_count" = some EnumerableDefs.«__enum_count») {k n b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub blk : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel) (hn' : xs.length < n) (hmode : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s))
    (hb : ∀ x ∈ xs, blk [x] st = (.ok (q x), st)) :
    table ms (k + 1) (blockName "__enum_count") [.ref "Array" b] c st =
      blockSendO c.mode blk n (.ref "Array" b) "count" [] st := by
  rw [count_call ms hn ht hf hc ha hfuel hmode hq, count_arr_pure ha hb hn']

/-- **`__enum_partition` と組み込みの `Array#partition`**: 同じ関数 `q` のようにふるまうブロックなら、どちらも新しい配列を3つ
ヒープの末尾に置き、3つ目の `[真の要素の配列, 偽の要素の配列]` を返す。違うのは先に作る配列だけ（Spinel の定義は真の要素の配列を、
組み込みは偽の要素の配列を先に作る）なので、返した配列から読む中身は同じ。 -/
theorem partition_vs_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_partition") = none)
    (ht : blockTarget? ms (blockName "__enum_partition") = some "__enum_partition")
    (hf : ms.find? "__enum_partition" = some EnumerableDefs.«__enum_partition») (hms : NoDef ms "Array#partition&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    let H := st.heap.length
    let P := xs.filter (fun x => (q x).truthy)
    let N := xs.filter (fun x => !(q x).truthy)
    table ms (k + 1) (blockName "__enum_partition") [.ref "Array" b] c st =
      (.ok (.ref "Array" (H + 2)), { st with heap := st.heap ++ [.arr P, .arr N, .arr [.ref "Array" H, .ref "Array" (H + 1)]] }) ∧
    table ms (k' + 2) (blockName (methodKey "Array" "partition")) [.ref "Array" b] c st =
      (.ok (.ref "Array" (H + 2)), { st with heap := st.heap ++ [.arr N, .arr P, .arr [.ref "Array" (H + 1), .ref "Array" H]] }) :=
  ⟨partition_call ms hn ht hf hc ha hfuel hq, arr_partition_call hms hc ha hfuel hq⟩

/-! ## filter_map・one?・tally・group_by・grep・grep_v

docs/decisions/2026-12-15-enumerable-defs-more.md。どれも組み込みのメソッドと結果（値と状態）がちょうど一致する（`*_eq_builtin`）。
組み込みの側の具体的な結果は `ArrFilterGrepLemmas.lean`（`filter_map`・`one?`・`grep`・`grep_v`）と `TallyGroupLemmas.lean`
（`tally`・`group_by`）にある。 -/

/-- **Spinel の `__enum_filter_map`**: 状態を変えずに `q x` を返すブロックなら、`q x` のうち真のものを集めた新しい配列を
ヒープの末尾に置いて返す。 -/
theorem filter_map_call (ms : Methods) (hn : ms.find? (blockName "__enum_filter_map") = none)
    (ht : blockTarget? ms (blockName "__enum_filter_map") = some "__enum_filter_map")
    (hf : ms.find? "__enum_filter_map" = some EnumerableDefs.«__enum_filter_map») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_filter_map") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((xs.map q).filter Value.truthy)] }) := by
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_filter_map».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_filter_map».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ [.arr ((xs.map q).filter Value.truthy)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_filter_map_eq»]
    simp [EnumerableDefs.Code.«__enum_filter_map», EnumerableDefs.«__enum_filter_map», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "v"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧ List.lookup "v" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hm, hx, hv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hm hx hv
      subst hsh hso hsf
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hy1 : List.lookup "out" ((se.set "x" xs[i]).set "v" (q xs[i])) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hy
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.map q).take i).filter Value.truthy ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hfp : ((xs.map q).take (i + 1)).filter Value.truthy =
          ((xs.map q).take i).filter Value.truthy ++ (if (q xs[i]).truthy then [q xs[i]] else []) := by
        rw [take_succ_snoc (by simpa using hi), List.filter_append]
        by_cases h : (q xs[i]).truthy <;> simp [h]
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hy1, hp, hpY, handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hv, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, hv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [H]

theorem dec_cast_eq_one (n : Nat) : decide ((n : Int) = 1) = (n == 1) := by
  cases h : n == 1 <;> simp_all <;> omega

/-- **Spinel の `__enum_one?`（ブロックつき）**: 状態を変えずに `q x` を返すブロックなら、`q x` が真の要素がちょうど1つかを返し、
状態を変えない（数えた値が 2 になったところで `break` する）。 -/
theorem one_call (ms : Methods) (hn : ms.find? (blockName "__enum_one?") = none)
    (ht : blockTarget? ms (blockName "__enum_one?") = some "__enum_one?")
    (hf : ms.find? "__enum_one?" = some EnumerableDefs.«__enum_one?») {k b : Nat} {xs : List Value} {c : Ctx} {st : St}
    {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_one?") [.ref "Array" b] c st =
      (.ok (.bool (xs.countP (fun x => (q x).truthy) == 1)), st) := by
  let p : Value → Bool := fun x => (q x).truthy
  have hf0 : Fits c.mode 0 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hf2 : Fits c.mode (1 + 1) := fits_of_or (.inr ⟨by decide, by decide⟩)
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_one?».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_one?».params.zip [.ref "Array" b] } =
      (.ok (.bool (xs.countP p == 1)), S) ∧ S.out = st.out ∧ S.heap = st.heap ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_one?_eq»]
    simp [EnumerableDefs.Code.«__enum_one?», EnumerableDefs.«__enum_one?», rubym, blockGivenM_run, var, Env.set, List.lookup,
      Env.lookup, blockMarker, lit_run hf0]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("n", Value.int 0), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "n" s.env = some (.int ((xs.take i).countP p)) ∧ (xs.take i).countP p ≤ 1 ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "n" s.env = some (.int 2) ∧ (xs.countP p == 1) = false
    have hstep : ∀ i (hi : i < xs.length) s, I i s →
        (∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [xs[i]] c s = (.error e, s') ∧ Q e s') := by
      intro i hi s ⟨hsh, hso, hsf, hN, hle, hm, hx⟩
      subst hBK
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hN1 : List.lookup "n" (s.env.set "x" xs[i]) = some (.int ((xs.take i).countP p)) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hN
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf hsh
      have hc1 := countP_take_succ p xs hi
      have hfi : Fits c.mode (((xs.take i).countP p : Nat) + 1 : Int) := fits_of_or (.inr ⟨by omega, by omega⟩)
      cases hp : (q xs[i]).truthy <;> have hpi : p xs[i] = (q xs[i]).truthy := rfl <;> rw [hp] at hpi
      · left
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hN1, binop, binopO, lit_run hf1, hp, handleO, excO]
        have hgt : ¬ (1 : Int) < ((xs.take i).countP p : Int) := by omega
        simp [hgt]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_⟩
        · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hN, hc1, p, hp]
        · rw [hc1, hpi]; simp -implicitDefEqProofs only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm
        · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp
      · simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hN1, binop, binopO, lit_run hf1, evalBinOp_add hfi, hp, handleO, excO]
        rcases Nat.lt_or_ge ((xs.take i).countP p) 1 with h0 | h1
        · left
          have hgt : ¬ (1 : Int) < ((xs.take i).countP p : Int) + 1 := by omega
          simp [hgt]
          refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_⟩
          · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; rw [hc1]; simp [hpi]
          · rw [hc1, hpi]; simp -implicitDefEqProofs only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
          · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm
          · simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp
        · right
          have hgt : (1 : Int) < ((xs.take i).countP p : Int) + 1 := by omega
          simp [hgt, breakM, RubyM.throw]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_, countP_take_le_one (i := i + 1) (by rw [hc1, hpi]; simp -implicitDefEqProofs only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega)⟩
          simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp; omega
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, by simp [E0], by simp, rfl, rfl⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hN, hle, -⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hN, hne⟩
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, hN, hsh, hso, hsf, List.take_of_length_le, binop, binopO, lit_run hf1, evalBinOp_eq, liftE, dec_cast_eq_one]
    · simp -implicitDefEqProofs only [Block.run] at h ⊢
      simp -implicitDefEqProofs only [E0] at h
      rw [h]
      simp [bindO, brkResult, hN, hsh, hso, hsf, binop, binopO, lit_run hf1, evalBinOp_eq, liftE, hne]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [p]

/-- **`__enum_one?` と組み込みの `Array#one?`**: 状態を変えないブロックなら結果がちょうど一致する。 -/
theorem one_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_one?") = none)
    (ht : blockTarget? ms (blockName "__enum_one?") = some "__enum_one?")
    (hf : ms.find? "__enum_one?" = some EnumerableDefs.«__enum_one?») (hms : NoDef ms "Array#one?&") {k k' b : Nat}
    {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_one?") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "one?")) [.ref "Array" b] c st := by
  rw [one_call ms hn ht hf hc ha hfuel hq, arr_one_call hms hc ha hfuel hq]

/-- **`__enum_filter_map` と組み込みの `Array#filter_map`**: 状態を変えないブロックなら、どちらも新しい配列を1つ作り、
結果がちょうど一致する。 -/
theorem filter_map_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_filter_map") = none)
    (ht : blockTarget? ms (blockName "__enum_filter_map") = some "__enum_filter_map")
    (hf : ms.find? "__enum_filter_map" = some EnumerableDefs.«__enum_filter_map») (hms : NoDef ms "Array#filter_map&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_filter_map") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "filter_map")) [.ref "Array" b] c st := by
  rw [filter_map_call ms hn ht hf hc ha hfuel hq, arr_filter_map_call hms hc ha hfuel hq]

/-- `__enum___no_false(recv, nil, "Hash")` は何もせずに nil を返す（`tally` の省略した引数）。 -/
theorem no_false_nil (ms : Methods) (hf : ms.find? "__enum___no_false" = some EnumerableDefs.«__enum___no_false»)
    {k : Nat} {r : Value} {c : Ctx} {st : St} :
    table ms (k + 1) "__enum___no_false" [r, .nil, .str "Hash"] c st = (.ok .nil, st) := by
  have hnil : "NilClass" ∈ classAncestors Value.nil.className := by decide
  rw [table_succ]
  simp [invokeO, invokeDefO, hf, EnumerableDefs.«__enum___no_false», denote, rubym, var, Env.lookup, List.lookup, withHomeO,
    catchRetO, Expr.hasProcRet, Expr.hasProcRetList, isAVH, isAV, reservedClassNames, hnil]

/-- **Spinel の `__enum_tally`（Hash を渡さない）**: 要素がどれも Hash のキーにできる種類の値で NaN が多くても1つなら、
組 `tallyEql xs`・既定値 nil の新しい Hash をヒープの末尾に置いて返す（組み込みの `arr_tally_eql_call` と同じ形）。 -/
theorem tally_call (ms : Methods) (hf : ms.find? "__enum_tally" = some EnumerableDefs.«__enum_tally»)
    (hnf : ms.find? "__enum___no_false" = some EnumerableDefs.«__enum___no_false») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) "__enum_tally" [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) := by
  have hf0 : Fits c.mode 0 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hf1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms (k + 1)) (.seq (.assign "hash" .nil) EnumerableDefs.«__enum_tally».body) c
      { st with env := [("recv", .ref "Array" b)] } =
      (.ok (.ref "Hash" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.hash (tallyEql xs) .nil 0] ∧ S.frames = st.frames := by
    have hseq : ∀ (call : Callee) (a e : Expr), denote call (.seq a e) = (do let _ ← denote call a; denote call e) :=
      fun _ _ _ => rfl
    rw [hseq, EnumerableDefs.Code.«__enum_tally_eq»]
    simp [EnumerableDefs.Code.«__enum_tally», rubym, denote, var, Env.set, List.lookup, Env.lookup, strLit, evalStr, liftE, no_false_nil ms hnf,
      hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("counts", Value.ref "Hash" H), ("hash", Value.nil), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.hash (tallyEql (xs.take i)) .nil 0] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "counts" s.env = some (.ref "Hash" H) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hx⟩
      subst hBK
      have hcnt : keyCnt (xs.take i) (keyNorm xs[i]) ≤ i := by
        have := keyCnt_le (xs.take i) (keyNorm xs[i]); simp at this; omega
      have hfit' : Fits c.mode ((keyCnt (xs.take i) (keyNorm xs[i]) : Int) + 1) := by exact_mod_cast hfit _ (by omega)
      have hin := tally_hin hkey hnan hi
      have hr1 : List.lookup "counts" (s.env.set "x" xs[i]) = some (.ref "Hash" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hr
      have hhg : hashGet (st.heap ++ [.hash (tallyEql (xs.take i)) .nil 0]) H = some (tallyEql (xs.take i), .nil, 0) := by
        simp [hashGet, H]
      obtain ⟨e0, o0, h0, f0⟩ := s
      simp only at hsh hso hsf hr hx hr1
      subst hsh hso hsf
      simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, dispatch, dispatchO, enumFallback,
        builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hr1, tallyEql_fetch, evalBinOp_add hfit', lit_run hf0, lit_run hf1, binop,
        binopO, handleO, excO]
      simp -implicitDefEqProofs only [St.setHeap, H, heap_set_last, ← tallyEql_snoc, ← take_succ_snoc hi]
      refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
      all_goals simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]
      all_goals simp [hr]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
      ⟨by simp [tallyEql, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_succ]
  simp -implicitDefEqProofs only [invokeO, invokeDefO, hf]
  simp [EnumerableDefs.«__enum_tally», MethodDef.optOk, MethodDef.withDefaults, defaultsPrefix, withHomeO, catchRetO,
    Expr.hasProcRet, Expr.hasProcRetList]
  simp -implicitDefEqProofs only [EnumerableDefs.«__enum_tally»] at h1
  rw [h1]; cases st; simp_all [H]

/-- **`__enum_tally` と組み込みの `Array#tally`**: 結果がちょうど一致する。 -/
theorem tally_eq_builtin (ms : Methods) (hf : ms.find? "__enum_tally" = some EnumerableDefs.«__enum_tally»)
    (hnf : ms.find? "__enum___no_false" = some EnumerableDefs.«__enum___no_false») (hms : NoDef ms "Array#tally")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) "__enum_tally" [.ref "Array" b] c st =
      table ms (k' + 1) (methodKey "Array" "tally") [.ref "Array" b] c st := by
  rw [tally_call ms hf hnf ha hfuel hkey hnan hfit, arr_tally_eql_call hms ha hfuel hkey hnan hfit]

theorem set_set_last {h : Heap} {o o' : HeapObj} {j : Nat} (hj : j < h.length) (o2 : HeapObj) :
    ((h ++ [o]).set j o2).set h.length o' = (h ++ [o']).set j o2 := by
  rw [List.set_comm _ _ (by omega), heap_set_last]

set_option maxHeartbeats 800000 in
/-- **Spinel の `__enum_group_by`**: 状態を変えずに Hash のキーにできる値 `q x` を返すブロックなら、新しい Hash を返し、その後ろに
キーがはじめて出た順の値の配列を置く（`groupHeap`）。`(groups[k] ||= []) << x` は、キーがはじめて出たときに空の配列を作ってから
`x` を足すので、組み込みの `[x]` を作る形と同じヒープになる。 -/
theorem group_by_call (ms : Methods) (hn : ms.find? (blockName "__enum_group_by") = none)
    (ht : blockTarget? ms (blockName "__enum_group_by") = some "__enum_group_by")
    (hf : ms.find? "__enum_group_by" = some EnumerableDefs.«__enum_group_by») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hkey : ∀ x ∈ xs, hashKeyLike (q x) = true) (hnan : (xs.map q).countP isNaNKey ≤ 1) :
    table ms (k + 1) (blockName "__enum_group_by") [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ groupHeap st.heap.length xs (xs.map q) }) := by
  let L := st.heap.length
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_group_by».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_group_by».params.zip [.ref "Array" b] } =
      (.ok (.ref "Hash" L), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ groupHeap L xs (xs.map q) ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_group_by_eq»]
    simp [EnumerableDefs.Code.«__enum_group_by», EnumerableDefs.«__enum_group_by», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ groupHeap L (xs.take i) ((xs.take i).map q) ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "groups" s.env = some (.ref "Hash" L) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hr, hm, hx⟩
      subst hBK
      let l := xs.take i
      let kl := (xs.take i).map q
      let K := uniqByL keyNorm kl
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hll : l.length = kl.length := by simp [l, kl]
      have hin : hashKeyIn (groupEntries L K) (q xs[i]) = true := by
        have := hashKeyIn_of_prefix (ks := xs.map q) (fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hkey x hx) hnan (i := i) (by simpa using hi) (Z := groupEntries L K)
          (fun p hp => by
            have h1 : p.1 ∈ (groupEntries L K).map Prod.fst := List.mem_map_of_mem hp
            rw [groupEntries, mapIdx_fst] at h1
            have h2 := (uniqByL_sublist _ _).subset h1
            simpa [kl, List.map_take] using h2)
        simpa using this
      have hm1 : List.lookup blockMarker (s.env.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hq' : ∀ e, ub [xs[i]] { s with env := e } = (.ok (q xs[i]), { s with env := e }) := fun e => hq _ hxi _ hsf
      have hr2 : List.lookup "groups" ((s.env.set "x" xs[i]).set "%ik0" (q xs[i])) = some (.ref "Hash" L) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hr
      have hhg : hashGet s.heap L = some (groupEntries L K, .nil, 0) := by
        rw [hsh]; simp [hashGet, L, groupHeap, K, kl]
      have hm' : List.lookup "%block" s.env = some (.bool true) := hm
      have hsnoc : xs.take (i + 1) = l ++ [xs[i]] := take_succ_snoc hi
      rcases hashLookup_mapIdx K (fun j => .ref "Array" (L + 1 + j)) (q xs[i]) with ⟨j, hj, hk, hv⟩ | ⟨hn, hv⟩
      · have hv' : hashLookup (groupEntries L K) (q xs[i]) = some (.ref "Array" (L + 1 + j)) := hv
        have harr : arrGet s.heap (L + 1 + j) = some (groupOf l kl (keyNorm K[j])) := by
          rw [hsh]
          simp -implicitDefEqProofs only [groupHeap, arrGet, L]
          rw [List.getElem?_append_right (by omega), show st.heap.length + 1 + j - st.heap.length = j + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj]
          rfl
        simp [Block.run, blockM, blockO, bindParams, rubym, denote, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq,
          lookup_set_self, dispatch, dispatchO, orM_run, enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hv',
          arraySendO, harr, St.setHeap, handleO, excO, lookup_set_ite, hr, Value.truthy]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_⟩
        · rw [hsh, hsnoc, List.map_append]
          exact groupHeap_found hll hj hk
        all_goals simp -implicitDefEqProofs only [restoreVars, hx]
        all_goals simp -implicitDefEqProofs only [lookup_filter_ite, lookup_set_ite]
        all_goals simp [hr, hm', blockMarker]
      · have hv' : hashLookup (groupEntries L K) (q xs[i]) = none := hv
        have hkm : keyNorm (q xs[i]) ∉ K.map keyNorm := hn
        have hlen : s.heap.length = L + 1 + K.length := by
          rw [hsh]; simp [groupHeap, L, K, kl]; omega
        have hhg2 : hashGet (s.heap ++ [.arr []]) L = some (groupEntries L K, .nil, 0) := by
          rw [hsh]; simp [hashGet, L, groupHeap, K, kl]
        have hins : hashInsert (groupEntries L K) (q xs[i]) (.ref "Array" s.heap.length) =
            groupEntries L K ++ [(q xs[i], .ref "Array" (L + 1 + K.length))] := by
          rw [hlen]; simp [hashInsert, hv']
        simp [Block.run, blockM, blockO, bindParams, rubym, denote, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq,
          lookup_set_self, dispatch, dispatchO, orM_run, enumFallback, builtinEnumPlainNames, -ownKeyArg, ownKeyArg_keyIn hin, hashSendO, hhg, hin, hr2, hv',
          arrLit, allocO, hhg2, hins, arraySendO, St.setHeap, handleO, excO, lookup_set_ite, hr]
        have hL : L < s.heap.length := by omega
        have hget : ∀ X, arrGet ((s.heap ++ [HeapObj.arr []]).set L X) s.heap.length = some [] := by
          intro X; unfold arrGet; rw [List.getElem?_set_ne (by omega)]; simp
        simp -implicitDefEqProofs only [hget, set_set_last hL, List.nil_append]
        refine ⟨_, _, rfl, ?_, hso, hsf, ?_, ?_, ?_⟩
        · show List.set (s.heap ++ _) L _ = _
          rw [hsh, hsnoc, List.map_append]
          exact groupHeap_new hll hkm
        all_goals simp -implicitDefEqProofs only [restoreVars, hx]
        all_goals simp -implicitDefEqProofs only [lookup_filter_ite, lookup_set_ite]
        all_goals simp [hr, hm', blockMarker]
    let E0 : Env := [("groups", Value.ref "Hash" L), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.hash [] .nil 0], frames := st.frames } :=
      ⟨by simp [groupHeap, groupEntries, uniqByL, uniqByAcc], rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact arrGet_append_left ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0, L] at h
    rw [h]
    simp [bindO, hr, hsh, hso, hsf, List.take_of_length_le, L]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [L]

/-- **`__enum_group_by` と組み込みの `Array#group_by`**: 結果がちょうど一致する。 -/
theorem group_by_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_group_by") = none)
    (ht : blockTarget? ms (blockName "__enum_group_by") = some "__enum_group_by")
    (hf : ms.find? "__enum_group_by" = some EnumerableDefs.«__enum_group_by») (hms : NoDef ms "Array#group_by&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hkey : ∀ x ∈ xs, hashKeyLike (q x) = true) (hnan : (xs.map q).countP isNaNKey ≤ 1) :
    table ms (k + 1) (blockName "__enum_group_by") [.ref "Array" b] c st =
      table ms (k' + 1) (blockName (methodKey "Array" "group_by")) [.ref "Array" b] c st := by
  rw [group_by_call ms hn ht hf hc ha hfuel hq hkey hnan, arr_group_by_eql_call hms hc ha hfuel hq hkey hnan]

/-- **Spinel の `__enum_grep(recv, pat)`（ブロックなし）**: `pat === x` が状態を変えずにどの呼び出し先でも `g x` を返すなら、
`g x` が真の要素を集めた新しい配列をヒープの末尾に置いて返す。 -/
theorem grep_call (ms : Methods) (hf : ms.find? "__enum_grep" = some EnumerableDefs.«__enum_grep») {k b : Nat}
    {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) "__enum_grep" [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.filter (fun x => (g x).truthy))] }) := by
  let H := st.heap.length
  let p : Value → Bool := fun x => (g x).truthy
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_grep».body c
      { st with env := EnumerableDefs.«__enum_grep».params.zip [.ref "Array" b, pat] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.filter p)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_grep_eq»]
    simp [EnumerableDefs.Code.«__enum_grep», EnumerableDefs.«__enum_grep», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("recv", Value.ref "Array" b), ("pattern", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup "pattern" s.env = some pat ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hpt, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hpt hx
      subst hsh hso hsf
      have hy1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hy
      have hpt1 : List.lookup "pattern" (se.set "x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hfp := filter_take_succ' p xs hi
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hy1, hpt1, hg, hp, hpY,
          handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp; done)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_call hf rfl h1]
  cases st; simp_all [H, p]

/-- **Spinel の `__enum_grep(recv, pat) { }`**: さらにブロックが状態を変えずに `q x` を返すなら、`g x` が真の要素の `q x` を集める。 -/
theorem grep_blk_call (ms : Methods) (hn : ms.find? (blockName "__enum_grep") = none)
    (ht : blockTarget? ms (blockName "__enum_grep") = some "__enum_grep")
    (hf : ms.find? "__enum_grep" = some EnumerableDefs.«__enum_grep») {k b : Nat} {ub : Blk} {q : Value → Value}
    {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_grep") [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((xs.filter (fun x => (g x).truthy)).map q)] }) := by
  let H := st.heap.length
  let p : Value → Bool := fun x => (g x).truthy
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_grep».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_grep».params.zip [.ref "Array" b, pat] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr ((xs.filter p).map q)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_grep_eq»]
    simp [EnumerableDefs.Code.«__enum_grep», EnumerableDefs.«__enum_grep», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("%block", Value.bool true), ("recv", Value.ref "Array" b), ("pattern", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.take i).filter p).map q)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup "pattern" s.env = some pat ∧ List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hpt, hm, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hpt hm hx
      subst hsh hso hsf
      have hy1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hy
      have hpt1 : List.lookup "pattern" (se.set "x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hfp : (((xs.take (i + 1)).filter p).map q) = (((xs.take i).filter p).map q) ++
          (if p xs[i] then [q xs[i]] else []) := by
        rw [filter_take_succ' p xs hi, List.map_append]; by_cases h : p xs[i] <;> simp [h]
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hy1, hpt1, hg, hp, hpY,
          handleO, excO, yieldM, yieldO, hm1, hc, hq'] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [H, p]

/-- **Spinel の `__enum_grep_v(recv, pat)`（ブロックなし）**: `g x` が偽の要素を集める。 -/
theorem grep_v_call (ms : Methods) (hf : ms.find? "__enum_grep_v" = some EnumerableDefs.«__enum_grep_v») {k b : Nat}
    {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) "__enum_grep_v" [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.filter (fun x => !(g x).truthy))] }) := by
  let H := st.heap.length
  let p : Value → Bool := fun x => !(g x).truthy
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_grep_v».body c
      { st with env := EnumerableDefs.«__enum_grep_v».params.zip [.ref "Array" b, pat] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (xs.filter p)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_grep_v_eq»]
    simp [EnumerableDefs.Code.«__enum_grep_v», EnumerableDefs.«__enum_grep_v», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("recv", Value.ref "Array" b), ("pattern", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.take i).filter p)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup "pattern" s.env = some pat ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hpt, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hpt hx
      subst hsh hso hsf
      have hy1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hy
      have hpt1 : List.lookup "pattern" (se.set "x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hfp := filter_take_succ' p xs hi
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hy1, hpt1, hg, hp, hpY,
          handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp; done)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_call hf rfl h1]
  cases st; simp_all [H, p]

/-- **Spinel の `__enum_grep_v(recv, pat) { }`**: `g x` が偽の要素の `q x` を集める。 -/
theorem grep_v_blk_call (ms : Methods) (hn : ms.find? (blockName "__enum_grep_v") = none)
    (ht : blockTarget? ms (blockName "__enum_grep_v") = some "__enum_grep_v")
    (hf : ms.find? "__enum_grep_v" = some EnumerableDefs.«__enum_grep_v») {k b : Nat} {ub : Blk} {q : Value → Value}
    {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St} (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_grep_v") [.ref "Array" b, pat] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((xs.filter (fun x => !(g x).truthy)).map q)] }) := by
  let H := st.heap.length
  let p : Value → Bool := fun x => !(g x).truthy
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_grep_v».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_grep_v».params.zip [.ref "Array" b, pat] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr ((xs.filter p).map q)] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_grep_v_eq»]
    simp [EnumerableDefs.Code.«__enum_grep_v», EnumerableDefs.«__enum_grep_v», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("%block", Value.bool true), ("recv", Value.ref "Array" b), ("pattern", pat)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr (((xs.take i).filter p).map q)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup "pattern" s.env = some pat ∧ List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hpt, hm, hx⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hpt hm hx
      subst hsh hso hsf
      have hy1 : List.lookup "out" (se.set "x" xs[i]) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hy
      have hpt1 : List.lookup "pattern" (se.set "x" xs[i]) = some pat := by
        rw [lookup_set_ne _ _ (by decide)]; exact hpt
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩ =
          (.ok (q xs[i]), ⟨e, st.out, st.heap ++ [.arr ((((xs.take i).filter p).map q))], st.frames⟩) :=
        fun e => hq _ hxi _ rfl
      have hg : ∀ E, dispatch (table ms k) pat "===" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (g xs[i]), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩) := fun E => hpat _ hxi _ _
      have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [q xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q)], st.frames⟩ =
          (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ [.arr (((xs.take i).filter p).map q ++ [q xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_last _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, set_last]
      have hfp : (((xs.take (i + 1)).filter p).map q) = (((xs.take i).filter p).map q) ++
          (if p xs[i] then [q xs[i]] else []) := by
        rw [filter_take_succ' p xs hi, List.map_append]; by_cases h : p xs[i] <;> simp [h]
      cases hp : (g xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_self, hy1, hpt1, hg, hp, hpY,
          handleO, excO, yieldM, yieldO, hm1, hc, hq'] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp]; simp [p, hp]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hpt]; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp -implicitDefEqProofs only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [H, p]

/-- **`__enum_grep` と組み込みの `Array#grep`（ブロックなし）**: 結果がちょうど一致する。 -/
theorem grep_eq_builtin (ms : Methods) (hf : ms.find? "__enum_grep" = some EnumerableDefs.«__enum_grep»)
    (hms : NoDef ms "Array#grep") {k k' b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) "__enum_grep" [.ref "Array" b, pat] c st =
      table ms (k' + 1) (methodKey "Array" "grep") [.ref "Array" b, pat] c st := by
  rw [grep_call ms hf ha hfuel hpat, arr_grep_call hms ha hfuel hpat]

/-- **`__enum_grep_v` と組み込みの `Array#grep_v`（ブロックなし）**: 結果がちょうど一致する。 -/
theorem grep_v_eq_builtin (ms : Methods) (hf : ms.find? "__enum_grep_v" = some EnumerableDefs.«__enum_grep_v»)
    (hms : NoDef ms "Array#grep_v") {k k' b : Nat} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s)) :
    table ms (k + 1) "__enum_grep_v" [.ref "Array" b, pat] c st =
      table ms (k' + 1) (methodKey "Array" "grep_v") [.ref "Array" b, pat] c st := by
  rw [grep_v_call ms hf ha hfuel hpat, arr_grep_v_call hms ha hfuel hpat]

/-- **`__enum_grep` と組み込みの `Array#grep`（ブロックつき）**: 結果がちょうど一致する。 -/
theorem grep_blk_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_grep") = none)
    (ht : blockTarget? ms (blockName "__enum_grep") = some "__enum_grep")
    (hf : ms.find? "__enum_grep" = some EnumerableDefs.«__enum_grep») (hms : NoDef ms "Array#grep&") {k k' b : Nat}
    {ub : Blk} {q : Value → Value} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_grep") [.ref "Array" b, pat] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "grep")) [.ref "Array" b, pat] c st := by
  rw [grep_blk_call ms hn ht hf ha hfuel hpat hc hq, arr_grep_blk_call hms ha hfuel hpat hc hq]

/-- **`__enum_grep_v` と組み込みの `Array#grep_v`（ブロックつき）**: 結果がちょうど一致する。 -/
theorem grep_v_blk_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_grep_v") = none)
    (ht : blockTarget? ms (blockName "__enum_grep_v") = some "__enum_grep_v")
    (hf : ms.find? "__enum_grep_v" = some EnumerableDefs.«__enum_grep_v») (hms : NoDef ms "Array#grep_v&") {k k' b : Nat}
    {ub : Blk} {q : Value → Value} {xs : List Value} {pat : Value} {g : Value → Value} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hpat : ∀ x ∈ xs, ∀ (call : Callee) s, dispatch call pat "===" [x] c s = (.ok (g x), s))
    (hc : c.blk = some ub) (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s)) :
    table ms (k + 1) (blockName "__enum_grep_v") [.ref "Array" b, pat] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "grep_v")) [.ref "Array" b, pat] c st := by
  rw [grep_v_blk_call ms hn ht hf ha hfuel hpat hc hq, arr_grep_v_blk_call hms ha hfuel hpat hc hq]


/-! ## minmax・minmax_by・flat_map

docs/decisions/2026-12-16-enumerable-defs-minmax.md・2026-12-16-flat-map-grow.md。`minmax` は整数か文字列の配列でブロックなし、
`minmax_by` は整数のキーを返す状態を変えないブロック、`flat_map` はヒープの後ろに足すだけのブロック（足さない場合が系）。 -/

/-- `minmax` の1歩（整数）: まだなければ `(n, n)`、あれば小さい方と大きい方に入れ替える。 -/
def mmPick : Option (Int × Int) → Int → Option (Int × Int)
  | none, n => some (n, n)
  | some (a, b), n => some (if n < a then n else a, if b < n then n else b)

theorem mmPick_fold (ns : List Int) (a b : Int) :
    ns.foldl mmPick (some (a, b)) = some (ns.foldl min a, ns.foldl max b) := by
  induction ns generalizing a b with
  | nil => rfl
  | cons n ns ih =>
    simp -implicitDefEqProofs only [List.foldl_cons, mmPick]
    rw [show (if n < a then n else a) = min a n by split <;> omega,
      show (if b < n then n else b) = max b n by split <;> omega, ih]

set_option maxHeartbeats 20000000 in
theorem minmax_call (ms : Methods) (hf : ms.find? "__enum_minmax" = some EnumerableDefs.«__enum_minmax») {k b : Nat}
    {ns : List Int} {c : Ctx} {st : St} (ha : arrGet st.heap b = some (ints ns))
    (hfuel : ns.length < c.fuel) :
    table ms (k + 1) "__enum_minmax" [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [intsMin ns, intsMax ns]] }) := by
  let xs := ints ns
  let P : Nat → Option (Int × Int) := fun i => (ns.take i).foldl mmPick none
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_minmax».body c
      { st with env := EnumerableDefs.«__enum_minmax».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr [intsMin ns, intsMax ns]] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_minmax_eq»]
    simp [EnumerableDefs.Code.«__enum_minmax», EnumerableDefs.«__enum_minmax», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "c"] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "min" s.env = some (((P i).map (fun e => Value.int e.1)).getD .nil) ∧
      List.lookup "max" s.env = some (((P i).map (fun e => Value.int e.2)).getD .nil) ∧
      List.lookup "found" s.env = some (.bool (P i).isSome) ∧
      List.lookup "x" s.env = none ∧ List.lookup "c" s.env = none
    have hlen : xs.length = ns.length := by simp [xs, ints]
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hx, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hx hcv
      subst hsh hso hsf
      have hi' : i < ns.length := by omega
      have hxi : xs[i] = .int ns[i] := by simp [xs, ints]
      have hP1 : P (i + 1) = mmPick (P i) ns[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      rw [hxi]
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp (config := {maxSteps := 2000000}) [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_ite, hfd, handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, mmPick] <;> simp
      | some e =>
        obtain ⟨mn, mx⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_ite,
          hfd, handleO, excO, hb, hk, dispatch_cmp _ (.int ns[i]) (.int mn) rfl, dispatch_cmp _ (.int ns[i]) (.int mx) rfl,
          spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_lt, evalBinOp_gt, lit_run]
        simp -implicitDefEqProofs only [cmpI_neg, cmpI_pos]
        by_cases h1 : ns[i] < mn <;> by_cases h2 : mx < ns[i] <;> simp -implicitDefEqProofs only [h1, h2, ite_true, ite_false] <;>
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, mmPick] <;>
          simp [h1, h2, hb, hk, hfd]
    let E0 : Env := [("found", Value.bool false), ("max", Value.nil), ("min", Value.nil), ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, hk, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep (by rw [hlen]; exact hfuel) h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    have hfin : P xs.length = (match ns with | [] => none | n :: r => some (r.foldl min n, r.foldl max n)) := by
      simp -implicitDefEqProofs only [P, hlen, List.take_length]
      cases ns with
      | nil => rfl
      | cons n r => simp -implicitDefEqProofs only [List.foldl_cons, mmPick]; exact mmPick_fold r n n
    rw [hfin] at hb hk
    clear hstep h
    cases ns <;> simp [bindO, hb, hk, hsh, hso, hsf, arrLit, allocO, intsMin, intsMax]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_call hf rfl h1]
  cases st; simp_all

/-- **`__enum_minmax` と組み込みの `Array#minmax`（整数の配列、ブロックなし）**: どちらも `[min, max]` の新しい配列を1つ作り、
結果とヒープがちょうど一致する。 -/
theorem minmax_eq_builtin (ms : Methods) (hf : ms.find? "__enum_minmax" = some EnumerableDefs.«__enum_minmax»)
    (hms : NoDef ms "Array#minmax") {k k' b : Nat} {ns : List Int} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some (ints ns)) (hfuel : ns.length < c.fuel) :
    table ms (k + 1) "__enum_minmax" [.ref "Array" b] c st =
      table ms (k' + 2) (methodKey "Array" "minmax") [.ref "Array" b] c st := by
  rw [minmax_call ms hf ha hfuel, arr_minmax_call hms ha]

/-- `minmax` の1歩（文字列）: まだなければ `(s, s)`、あれば辞書順で小さい方と大きい方に入れ替える。 -/
def mmPickS : Option (String × String) → String → Option (String × String)
  | none, s => some (s, s)
  | some (a, b), s => some (if strBefore s a then s else a, if strBefore b s then s else b)

theorem mmPickS_fold (ss : List String) (a b : String) :
    ss.foldl mmPickS (some (a, b)) = some (ss.foldl (fun m t => if strBefore t m then t else m) a,
      ss.foldl (fun m t => if strBefore m t then t else m) b) := by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih => simp -implicitDefEqProofs only [List.foldl_cons, mmPickS]; exact ih _ _

set_option maxHeartbeats 20000000 in
theorem minmax_strs_call (ms : Methods) (hf : ms.find? "__enum_minmax" = some EnumerableDefs.«__enum_minmax») {k b : Nat}
    {s0 : String} {ss : List String} {c : Ctx} {st : St} (ha : arrGet st.heap b = some (strVals (s0 :: ss)))
    (hfuel : ss.length + 1 < c.fuel) :
    table ms (k + 1) "__enum_minmax" [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr [strsMin (s0 :: ss), strsMax (s0 :: ss)]] }) := by
  let ns := s0 :: ss
  let xs := strVals ns
  let P : Nat → Option (String × String) := fun i => (ns.take i).foldl mmPickS none
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_minmax».body c
      { st with env := EnumerableDefs.«__enum_minmax».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr [strsMin (s0 :: ss), strsMax (s0 :: ss)]] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_minmax_eq»]
    simp [EnumerableDefs.Code.«__enum_minmax», EnumerableDefs.«__enum_minmax», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "c"] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "min" s.env = some (((P i).map (fun e => Value.str e.1)).getD .nil) ∧
      List.lookup "max" s.env = some (((P i).map (fun e => Value.str e.2)).getD .nil) ∧
      List.lookup "found" s.env = some (.bool (P i).isSome) ∧
      List.lookup "x" s.env = none ∧ List.lookup "c" s.env = none
    have hlen : xs.length = ns.length := by simp [xs, strVals]
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hfd, hx, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hfd hx hcv
      subst hsh hso hsf
      have hi' : i < ns.length := by omega
      have hxi : xs[i] = .str ns[i] := by simp [xs, strVals]
      have hP1 : P (i + 1) = mmPickS (P i) ns[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : String), isAVH h (.str n) "NilClass" = false := fun _ _ => rfl
      rw [hxi]
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp (config := {maxSteps := 2000000}) [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_ite, hfd, handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, mmPickS] <;> simp
      | some e =>
        obtain ⟨mn, mx⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, var, env_lookup_eq, lookup_set_ite,
          hfd, handleO, excO, hb, hk, dispatch_cmp _ (.str ns[i]) (.str mn) rfl, dispatch_cmp _ (.str ns[i]) (.str mx) rfl,
          spaceship, isAM_run, hni, binop, binopO, evalBinOp_lt, evalBinOp_gt, lit_run]
        simp -implicitDefEqProofs only [← charsCmp_swap]
        by_cases h1 : charsCmp ns[i].toList mn.toList < 0 <;> by_cases h2 : charsCmp mx.toList ns[i].toList < 0 <;> simp -implicitDefEqProofs only [h1, h2, ite_true, ite_false] <;>
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, mmPickS] <;>
          simp [h1, h2, hb, hk, hfd, strBefore]
    let E0 : Env := [("found", Value.bool false), ("max", Value.nil), ("min", Value.nil), ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, hk, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep (by rw [hlen]; exact hfuel) h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    have hfin : P xs.length = some (ss.foldl (fun m t => if strBefore t m then t else m) s0,
        ss.foldl (fun m t => if strBefore m t then t else m) s0) := by
      simp -implicitDefEqProofs only [P, hlen, List.take_length, ns, List.foldl_cons, mmPickS]; exact mmPickS_fold ss s0 s0
    rw [hfin] at hb hk
    clear hstep h
    simp [bindO, hb, hk, hsh, hso, hsf, arrLit, allocO, strsMin, strsMax]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_call hf rfl h1]
  cases st; simp_all

/-- **`__enum_minmax` と組み込みの `Array#minmax`（空でない文字列の配列、ブロックなし）**: Spinel の定義は `x <=> min`・
`x <=> max` で辞書順に比べ、組み込みは `min`・`max`（`ary_min_opt_string` の写し）を呼ぶ。どちらも `[min, max]` の新しい配列を
1つ作り、結果とヒープがちょうど一致する。空の配列は整数の場合（`minmax_eq_builtin` の `ns = []`）に入る。 -/
theorem minmax_strs_eq_builtin (ms : Methods) (hf : ms.find? "__enum_minmax" = some EnumerableDefs.«__enum_minmax»)
    (hms : NoDef ms "Array#minmax") {k k' b : Nat} {s0 : String} {ss : List String} {c : Ctx} {st : St}
    (ha : arrGet st.heap b = some (strVals (s0 :: ss))) (hfuel : ss.length + 1 < c.fuel) :
    table ms (k + 1) "__enum_minmax" [.ref "Array" b] c st =
      table ms (k' + 2) (methodKey "Array" "minmax") [.ref "Array" b] c st := by
  rw [minmax_strs_call ms hf ha hfuel, arr_minmax_strs_call hms ha]

theorem byPick_pair_min (kf : Value → Int) (cur : Option (Value × Int)) (e x : Value) :
    byPick (fun a b => decide (a < b)) kf (byPick (fun a b => decide (a < b)) kf cur e) x =
      byPick (fun a b => decide (a < b)) kf cur (if kf x < kf e then x else e) := by
  cases cur with
  | none => by_cases h : kf x < kf e <;> simp [byPick, h]
  | some p =>
    obtain ⟨v, k⟩ := p
    by_cases h1 : kf e < k <;> by_cases h2 : kf x < kf e <;> by_cases h3 : kf x < k <;> simp [byPick, h1, h2, h3] <;> omega

theorem byPick_pair_max (kf : Value → Int) (cur : Option (Value × Int)) (e x : Value) :
    byPick (fun a b => decide (b < a)) kf (byPick (fun a b => decide (b < a)) kf cur e) x =
      byPick (fun a b => decide (b < a)) kf cur (if kf e < kf x then x else e) := by
  cases cur with
  | none => by_cases h : kf e < kf x <;> simp [byPick, h]
  | some p =>
    obtain ⟨v, k⟩ := p
    by_cases h1 : k < kf e <;> by_cases h2 : kf e < kf x <;> by_cases h3 : k < kf x <;> simp [byPick, h1, h2, h3] <;> omega

/-- `min_by` と `max_by` の畳み込みは同時に空でなくなる。 -/
theorem byPick_fold_isSome (kf : Value → Int) (l : List Value) :
    (l.foldl (byPick (fun a b => decide (a < b)) kf) none).isSome =
      (l.foldl (byPick (fun a b => decide (b < a)) kf) none).isSome := by
  suffices ∀ (o1 o2 : Option (Value × Int)), o1.isSome = o2.isSome →
      (l.foldl (byPick (fun a b => decide (a < b)) kf) o1).isSome = (l.foldl (byPick (fun a b => decide (b < a)) kf) o2).isSome from
    this none none rfl
  induction l with
  | nil => intro o1 o2 h; exact h
  | cons x l ih =>
    intro o1 o2 h; apply ih
    cases o1 <;> cases o2 <;> simp_all [byPick] <;> (repeat' split) <;> rfl

set_option maxHeartbeats 4000000 in
theorem minmax_by_call (ms : Methods) (hn : ms.find? (blockName "__enum_minmax_by") = none)
    (ht : blockTarget? ms (blockName "__enum_minmax_by") = some "__enum_minmax_by")
    (hf : ms.find? "__enum_minmax_by" = some EnumerableDefs.«__enum_minmax_by») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_minmax_by") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr [byVal (fun a b => decide (a < b)) kf xs, byVal (fun a b => decide (b < a)) kf xs]] }) := by
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (a < b)) kf) none
  let Q : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (b < a)) kf) none
  have hPQ : ∀ i, (P i).isSome = (Q i).isSome := fun i => byPick_fold_isSome kf _
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_minmax_by».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_minmax_by».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ [.arr [byVal (fun a b => decide (a < b)) kf xs, byVal (fun a b => decide (b < a)) kf xs]] ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_minmax_by_eq»]
    simp [EnumerableDefs.Code.«__enum_minmax_by», EnumerableDefs.«__enum_minmax_by», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "key", "c"] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "min" s.env = some (((P i).map Prod.fst).getD .nil) ∧
      List.lookup "min_key" s.env = some (((P i).map (fun e => Value.int e.2)).getD .nil) ∧
      List.lookup "max" s.env = some (((Q i).map Prod.fst).getD .nil) ∧
      List.lookup "max_key" s.env = some (((Q i).map (fun e => Value.int e.2)).getD .nil) ∧
      List.lookup "found" s.env = some (.bool (P i).isSome) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧
      List.lookup "key" s.env = none ∧ List.lookup "c" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hb, hk, hb2, hk2, hfd, hm, hx, hkey, hcv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hb hk hb2 hk2 hfd hm hx hkey hcv
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      have hP1 : P (i + 1) = byPick (fun a b => decide (a < b)) kf (P i) xs[i] := by
        simp -implicitDefEqProofs only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hQ1 : Q (i + 1) = byPick (fun a b => decide (b < a)) kf (Q i) xs[i] := by
        simp -implicitDefEqProofs only [Q]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hpq := hPQ i
      simp -implicitDefEqProofs only [blockMarker] at hm
      cases hp : P i with
      | none =>
        have hq0 : Q i = none := by cases hqq : Q i <;> simp_all
        rw [hp] at hb hk hfd; rw [hq0] at hb2 hk2
        simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hQ1, hp, hq0, byPick] <;> simp [hm, blockMarker]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        obtain ⟨⟨cc, ck⟩, hq0⟩ : ∃ e2, Q i = some e2 := by cases hqq : Q i <;> simp_all
        rw [hp] at hb hk hfd; rw [hq0] at hb2 hk2
        simp at hb hk hb2 hk2
        simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, hk2, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, dispatch_cmp _ (.int (kf xs[i])) (.int ck) rfl,
          spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_lt, evalBinOp_gt, lit_run, blockMarker]
        simp -implicitDefEqProofs only [cmpI_neg, cmpI_pos]
        by_cases h1 : kf xs[i] < bk <;> by_cases h2 : ck < kf xs[i] <;> simp -implicitDefEqProofs only [h1, h2, ite_true, ite_false] <;>
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hQ1, hp, hq0, byPick] <;>
          simp [hm, h1, h2, hb, hk, hb2, hk2, hfd, blockMarker]
    let E0 : Env := [("found", Value.bool false), ("max_key", Value.nil), ("min_key", Value.nil), ("max", Value.nil),
      ("min", Value.nil), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -, hb2, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    clear hstep
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hb, hb2, hsh, hso, hsf, List.take_of_length_le, P, Q, byVal, arrLit, allocO]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all

theorem builtinEnumTarget_arrMinmaxBy :
    builtinEnumTarget? "Array#minmax_by&" = some (enumrWrapM "Array" (enumMinmaxByM "Array"), true) := by
  kernel_rfl

set_option maxHeartbeats 4000000 in
theorem arr_minmax_by_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int}
    (hms : NoDef ms "Array#minmax_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "minmax_by")) [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr [byVal (fun a b => decide (a < b)) kf xs, byVal (fun a b => decide (b < a)) kf xs]] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp -implicitDefEqProofs only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMinmaxBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, methodKey, List.find?, enumMinmaxByM, enumMinmaxByE, enumSeqs, minmaxByUpdE,
    enumMethod, withHomeO, catchRetO, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumNeedBlockE, cmpChkE, cmpIntE]
  have hpr : ((cmpClassE "Array" (Expr.var enumK)).hasProcRet || (cmpReprE "Array" (Expr.var enumY)).hasProcRet ||
            ((cmpClassE "Array" (Expr.var enumY)).hasProcRet || (cmpReprE "Array" (Expr.var enumP)).hasProcRet ||
              ((cmpClassE "Array" (Expr.var enumK)).hasProcRet || (cmpReprE "Array" (Expr.var enumT)).hasProcRet)) ||
          ((cmpClassE "Array" (Expr.var enumQ)).hasProcRet || (cmpReprE "Array" (Expr.var enumP)).hasProcRet ||
            ((cmpClassE "Array" (Expr.var enumQ)).hasProcRet || (cmpReprE "Array" (Expr.var enumT)).hasProcRet))) = false := by
    decide
  simp -implicitDefEqProofs only [hpr]
  generalize hB : Expr.seq (Expr.assign enumF (Expr.bool true)) _ = B
  simp [denote, rubym, blockGivenM_run, List.lookup, blockMarker]
  let P : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (a < b)) kf) none
  let Q : Nat → Option (Value × Int) := fun i => (xs.take i).foldl (byPick (fun a b => decide (b < a)) kf) none
  have key : ∃ S, denote (table ms (k+1)) B c { env := [("%block", Value.bool true), (selfKey, Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
      (.ok (.ref "Array" st.heap.length), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ [.arr [byVal (fun a b => decide (a < b)) kf xs, byVal (fun a b => decide (b < a)) kf xs]] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumF, enumMn, enumMx, enumH,
      denoteArgs_nil]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let M : Nat → St → Prop := fun j s =>
      List.lookup "%f" s.env = some (.bool (P j).isNone) ∧
      List.lookup "%m" s.env = some (((P j).map Prod.fst).getD .nil) ∧
      List.lookup "%p" s.env = (P j).map (fun e => Value.int e.2) ∧
      List.lookup "%o" s.env = some (((Q j).map Prod.fst).getD .nil) ∧
      List.lookup "%t" s.env = (Q j).map (fun e => Value.int e.2)
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%block" s.env = some (.bool true) ∧ List.lookup "%x" s.env = none ∧
      List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧
      ((List.lookup "%h" s.env = some (.bool false) ∧ M i s) ∨
       (∃ j, ∃ hj : j < xs.length, i = j + 1 ∧ List.lookup "%h" s.env = some (.bool true) ∧
         List.lookup "%l" s.env = some xs[j] ∧ List.lookup "%q" s.env = some (.int (kf xs[j])) ∧ M j s))
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hm, hx, hy, hcv, hcase⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hm hx hy hcv hcase
      subst hsh hso hsf
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap, st.frames⟩ = (.ok (.int (kf xs[i])), ⟨e, st.out, st.heap, st.frames⟩) :=
        fun e => hq _ hxi _ rfl rfl
      rcases hcase with ⟨hh, hf, hmn, hp, hmx, ht⟩ | ⟨j, hj, rfl, hh, hl, hqq, hf, hmn, hp, hmx, ht⟩
      · simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hh, hm, handleO, excO, enumX, enumY, cmpVar, enumL, enumQ, denote, denoteArgs_cons, denoteArgs_nil, blockMarker,
          enumW, enumK, enumJ, enumP, enumT]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, Or.inr ⟨i, hi, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
          simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite] <;> simp [hm, hf, hmn, hp, hmx, ht]
      · have hP2 : P (j + 1 + 1) = byPick (fun a b => decide (a < b)) kf (P j)
            (if kf xs[j + 1] < kf xs[j] then xs[j + 1] else xs[j]) := by
          rw [← byPick_pair_min]
          simp -implicitDefEqProofs only [P]
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
            List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]; rfl
        have hQ2 : Q (j + 1 + 1) = byPick (fun a b => decide (b < a)) kf (Q j)
            (if kf xs[j] < kf xs[j + 1] then xs[j + 1] else xs[j]) := by
          rw [← byPick_pair_max]
          simp -implicitDefEqProofs only [Q]
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
            List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]; rfl
        have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
        have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
        have hpq : (P j).isSome = (Q j).isSome := byPick_fold_isSome kf _
        cases hpj : P j with
        | none =>
          have hq0 : Q j = none := by cases hqq : Q j <;> simp_all
          rw [hpj] at hf hmn hp; rw [hq0] at hmx ht
          simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
            hh, hm, handleO, excO, enumX, enumY, cmpVar, enumL, enumQ, denote, denoteArgs_cons, denoteArgs_nil, blockMarker,
            enumW, enumK, enumJ, enumP, enumT, hl, hqq, hf,
            dispatch_cmp _ (.int (kf xs[j])) (.int (kf xs[j + 1])) rfl, spaceship_int, isAM_run, hni,
            binop, binopO, evalBinOp_lt, evalBinOp_eq, lit_run]
          simp -implicitDefEqProofs only [cmpI_zero, cmpI_neg]
          by_cases h1 : kf xs[j] = kf xs[j + 1]
          · have h2 : ¬ kf xs[j + 1] < kf xs[j] := by omega
            have h3 : ¬ kf xs[j] < kf xs[j + 1] := by omega
            simp -implicitDefEqProofs only [h1, ite_true]
            refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
              simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite, hP2, hQ2, hpj, hq0, byPick, h2, h3] <;>
              simp [hm, h1]
          · by_cases h4 : kf xs[j] < kf xs[j + 1]
            · have h2 : ¬ kf xs[j + 1] < kf xs[j] := by omega
              simp -implicitDefEqProofs only [h1, h4, ite_true, ite_false]
              refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
                simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite, hP2, hQ2, hpj, hq0, byPick, h2, h4] <;>
                simp [hm]
            · have h2 : kf xs[j + 1] < kf xs[j] := by omega
              simp -implicitDefEqProofs only [h1, h4, ite_false]
              refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
                simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite, hP2, hQ2, hpj, hq0, byPick, h2, h4] <;>
                simp [hm]
        | some e =>
          obtain ⟨bb, bk⟩ := e
          obtain ⟨⟨cc, ck⟩, hq0⟩ : ∃ e2, Q j = some e2 := by cases hqq : Q j <;> simp_all
          rw [hpj] at hf hmn hp; rw [hq0] at hmx ht
          simp at hmn hp hmx ht hf
          simp (config := {maxSteps := 20000000}) [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
            hh, hm, handleO, excO, enumX, enumY, cmpVar, enumL, enumQ, denote, denoteArgs_cons, denoteArgs_nil, blockMarker,
            enumW, enumK, enumJ, enumP, enumT, hl, hqq, hf, hp, ht,
            dispatch_cmp _ (.int (kf xs[j])) (.int (kf xs[j + 1])) rfl, dispatch_cmp _ (.int (kf xs[j])) (.int bk) rfl,
            dispatch_cmp _ (.int (kf xs[j + 1])) (.int bk) rfl, dispatch_cmp _ (.int (kf xs[j])) (.int ck) rfl,
            dispatch_cmp _ (.int (kf xs[j + 1])) (.int ck) rfl, spaceship_int, isAM_run, hni,
            binop, binopO, evalBinOp_lt, evalBinOp_gt, evalBinOp_eq, lit_run]
          simp -implicitDefEqProofs only [cmpI_zero, cmpI_neg, cmpI_pos]
          by_cases h1 : kf xs[j] = kf xs[j + 1] <;> by_cases h4 : kf xs[j] < kf xs[j + 1] <;>
            by_cases a1 : kf xs[j] < bk <;> by_cases a2 : kf xs[j + 1] < bk <;>
            by_cases a3 : ck < kf xs[j] <;> by_cases a4 : ck < kf xs[j + 1] <;>
            first
            | (exfalso; omega)
            | (have h2 : (kf xs[j + 1] < kf xs[j]) ↔ ¬ (kf xs[j] = kf xs[j + 1] ∨ kf xs[j] < kf xs[j + 1]) := by omega
               simp -implicitDefEqProofs only [h1, h4, a1, a2, a3, a4, ite_true, ite_false]
               refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
                 simp -implicitDefEqProofs only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite, hP2, hQ2, hpj, hq0, byPick, h2, h1, h4] <;>
                 simp [hm, h1, a1, a2, a3, a4, hmn, hmx, hp, ht, hf])
    let E0 : Env := [("%h", Value.bool false), ("%o", Value.nil), ("%m", Value.nil), ("%f", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨s', h, hsh, hso, hsf, -, -, -, -, hcase⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    clear hstep
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
    have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
    rcases hcase with ⟨hh, hf, hmn, hp, hmx, ht⟩ | ⟨j, hj, hn, hh, hl, hqq, hf, hmn, hp, hmx, ht⟩
    · simp -implicitDefEqProofs only [P, Q, List.take_length] at hmn hmx
      simp [bindO, hh, hmn, hmx, hsh, hso, hsf, byVal, arrLit, allocO, denote, rubym, var, Env.lookup,
        denoteArgs_cons, denoteArgs_nil]
    · have hPn : P xs.length = byPick (fun a b => decide (a < b)) kf (P j) xs[j] := by
        have k2 : ∀ m, m = j + 1 → (xs.take m).foldl (byPick (fun a b => decide (a < b)) kf) none =
            byPick (fun a b => decide (a < b)) kf ((xs.take j).foldl (byPick (fun a b => decide (a < b)) kf) none) xs[j] := by
          intro m hm; subst hm
          rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]; rfl
        exact k2 _ hn
      have hQn : Q xs.length = byPick (fun a b => decide (b < a)) kf (Q j) xs[j] := by
        have k2 : ∀ m, m = j + 1 → (xs.take m).foldl (byPick (fun a b => decide (b < a)) kf) none =
            byPick (fun a b => decide (b < a)) kf ((xs.take j).foldl (byPick (fun a b => decide (b < a)) kf) none) xs[j] := by
          intro m hm; subst hm
          rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]; rfl
        exact k2 _ hn
      have hbv : byVal (fun a b => decide (a < b)) kf xs = ((P xs.length).map Prod.fst).getD .nil := by
        simp [byVal, P]
      have hbv2 : byVal (fun a b => decide (b < a)) kf xs = ((Q xs.length).map Prod.fst).getD .nil := by
        simp [byVal, Q]
      rw [hbv, hbv2, hPn, hQn]
      have hpq : (P j).isSome = (Q j).isSome := byPick_fold_isSome kf _
      cases hpj : P j with
      | none =>
        have hq0 : Q j = none := by cases hqq : Q j <;> simp_all
        rw [hpj] at hf hmn hp; rw [hq0] at hmx ht
        simp [bindO, hh, hf, hl, hqq, hsh, hso, hsf, arrLit, allocO, denote, rubym, var, Env.lookup, byPick, lookup_filter_keep, List.lookup,
          denoteArgs_cons, denoteArgs_nil, enumP, enumT, enumQ, enumL, hq0]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        obtain ⟨⟨cc, ck⟩, hq0⟩ : ∃ e2, Q j = some e2 := by cases hqq : Q j <;> simp_all
        rw [hpj] at hf hmn hp; rw [hq0] at hmx ht
        simp at hmn hp hmx ht hf
        simp [bindO, hh, hf, hl, hqq, hp, ht, hsh, hso, hsf, arrLit, allocO, denote, rubym, var, Env.lookup, lookup_filter_keep, List.lookup,
          denoteArgs_cons, denoteArgs_nil, enumP, enumT, enumQ, enumL, cmpVar,
          dispatch_cmp _ (.int (kf xs[j])) (.int bk) rfl, dispatch_cmp _ (.int (kf xs[j])) (.int ck) rfl, spaceship_int,
          hni, evalBinOp_lt, evalBinOp_gt]
        simp -implicitDefEqProofs only [cmpI_neg, cmpI_pos]
        by_cases a1 : kf xs[j] < bk <;> by_cases a3 : ck < kf xs[j] <;> simp [a1, a3, byPick, hmn, hmx, List.lookup, hq0, lookup_filter_keep]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

/-- **`__enum_minmax_by` と組み込みの `Array#minmax_by`**: 整数のキー `kf x` を返し状態を変えないブロックなら、結果とヒープが
ちょうど一致する。組み込み（CRuby の `minmax_by_i`）は要素を2つずつ組にして比べ、Spinel の定義は1つずつ比べるが、どちらも
キーが最小の最初の要素とキーが最大の最初の要素を返す（`byPick_pair_min`・`byPick_pair_max`）。 -/
theorem minmax_by_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_minmax_by") = none)
    (ht : blockTarget? ms (blockName "__enum_minmax_by") = some "__enum_minmax_by")
    (hf : ms.find? "__enum_minmax_by" = some EnumerableDefs.«__enum_minmax_by») (hms : NoDef ms "Array#minmax_by&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int} (hc : c.blk = some ub)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 1) (blockName "__enum_minmax_by") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "minmax_by")) [.ref "Array" b] c st := by
  rw [minmax_by_call ms hn ht hf hc ha hfuel hq, arr_minmax_by_call hms hc ha hfuel hq]

theorem flat_map_grow_call (ms : Methods) (hn : ms.find? (blockName "__enum_flat_map") = none)
    (ht : blockTarget? ms (blockName "__enum_flat_map") = some "__enum_flat_map")
    (hf : ms.find? "__enum_flat_map" = some EnumerableDefs.«__enum_flat_map») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Nat → Value} {pc : Value → List Value} {ext : Value → Heap} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x s.heap.length), { s with heap := s.heap ++ ext x }))
    (hp : ∀ x ∈ xs, ∀ L, FlatPieceAt st.heap (ext x) L (q x L) (pc x)) :
    table ms (k + 1) (blockName "__enum_flat_map") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.map pc).flatten] ++ (xs.map ext).flatten }) := by
  let H := st.heap.length
  have hbl := arrGet_lt ha
  have key : ∃ S, denote (table ms k) EnumerableDefs.«__enum_flat_map».body c
      { st with env := (blockMarker, .bool true) :: EnumerableDefs.«__enum_flat_map».params.zip [.ref "Array" b] } =
      (.ok (.ref "Array" H), S) ∧ S.out = st.out ∧
      S.heap = st.heap ++ [.arr (xs.map pc).flatten] ++ (xs.map ext).flatten ∧ S.frames = st.frames := by
    rw [EnumerableDefs.Code.«__enum_flat_map_eq»]
    simp [EnumerableDefs.Code.«__enum_flat_map», EnumerableDefs.«__enum_flat_map», rubym, blockGivenM_run, var, Env.set,
      List.lookup, Env.lookup, blockMarker, arrLit, allocO]
    rw [sendBlock_array]
    generalize hBK : blockM ["x"] ["x", "v"] _ = BK
    let E0 : Env := [("out", Value.ref "Array" H), ("%block", Value.bool true), ("recv", Value.ref "Array" b)]
    let I : Nat → St → Prop := fun i s =>
      s.heap = st.heap ++ [.arr ((xs.map pc).take i).flatten] ++ ((xs.take i).map ext).flatten ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "out" s.env = some (.ref "Array" H) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧ List.lookup "x" s.env = none ∧ List.lookup "v" s.env = none
    have hstep : ∀ i (hi : i < xs.length) s, I i s → ∃ v s', BK.run [xs[i]] c s = (.ok v, s') ∧ I (i + 1) s' := by
      intro i hi s ⟨hsh, hso, hsf, hy, hm, hx, hv⟩
      subst hBK
      obtain ⟨se, so, sh, sf⟩ := s
      dsimp only at hsh hso hsf hy hm hx hv
      subst hsh hso hsf
      generalize hF : ((xs.map pc).take i).flatten = F
      generalize hE : ((xs.take i).map ext).flatten = Ei
      have hxi : xs[i] ∈ xs := List.getElem_mem hi
      generalize hL : (st.heap ++ [HeapObj.arr F] ++ Ei).length = L
      have hHL : H < L := by rw [← hL]; simp [H]
      have hm1 : List.lookup blockMarker (se.set "x" xs[i]) = some (.bool true) := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      have hy1 : List.lookup "out" ((se.set "x" xs[i]).set "v" (q xs[i] L)) = some (.ref "Array" H) := by
        rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hy
      have hq' : ∀ e, ub [xs[i]] ⟨e, st.out, st.heap ++ HeapObj.arr F :: Ei, st.frames⟩ =
          (.ok (q xs[i] L), ⟨e, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩) := by
        intro e; rw [hq _ hxi ⟨e, _, _, _⟩ rfl]; simp [← hL]
      have hA : ((xs.map pc).take (i + 1)).flatten = F ++ pc xs[i] := by
        rw [← hF, take_succ_snoc (by simpa using hi), List.flatten_append]; simp
      have hB' : ((xs.take (i + 1)).map ext).flatten = Ei ++ ext xs[i] := by
        rw [← hE, take_succ_snoc hi]; simp -implicitDefEqProofs only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
      have hP : (∃ a, q xs[i] L = .ref "Array" a ∧ a ≠ H ∧
            arrGet (st.heap ++ [.arr F] ++ (Ei ++ ext xs[i])) a = some (pc xs[i])) ∨
          (isAV (q xs[i] L) "Array" = false ∧ pc xs[i] = [q xs[i] L]) := by
        rcases hp _ hxi L with (⟨a, hqa, hya⟩ | hna) | ⟨j, hqa, hj⟩
        · have hal := arrGet_lt hya
          refine .inl ⟨a, hqa, by simp [H]; omega, ?_⟩
          rw [List.append_assoc]; exact arrGet_append_list hya _
        · exact .inr hna
        · refine .inl ⟨L + j, hqa, by omega, ?_⟩
          rw [← List.append_assoc, ← hL, arrGet_ext]; exact hj
      rcases hP with ⟨a, hqa, haH, hya'⟩ | ⟨hna, hpc⟩
      · have hpC : ∀ E, dispatch (table ms k) (.ref "Array" H) "concat" [.ref "Array" a] c ⟨E, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩ =
            (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ HeapObj.arr (F ++ pc xs[i]) :: (Ei ++ ext xs[i]), st.frames⟩) := by
          intro E; rw [cons_eq_mid st.heap _ (.arr F), cons_eq_mid st.heap _ (.arr (F ++ pc xs[i]))]
          rw [dispatch_array, arr_concat_run (arrGet_mid _ _ _) hya']; simp -implicitDefEqProofs only [St.setHeap, H, heap_set_mid]
        rw [hqa] at hq' hy1
        have hisa : ∀ h : Heap, isAVH h (.ref "Array" a) "Array" = true := fun h => by
          rw [isAVH_reserved h _ (by decide)]; rfl
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hy1, hpC, handleO, excO, isAM_run, hisa]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hA, hB']; simp
        all_goals (simp -implicitDefEqProofs only [restoreVars, hx, hv, lookup_filter_ite, lookup_set_ite]; simp [hy]; try (simp [blockMarker] at hm ⊢; exact hm))
      · have hisa : ∀ h : Heap, isAVH h (q xs[i] L) "Array" = false := fun h => by
          rw [isAVH_reserved h _ (by decide)]; exact hna
        have hpY : ∀ E, dispatch (table ms k) (.ref "Array" H) "<<" [q xs[i] L] c
            ⟨E, st.out, st.heap ++ HeapObj.arr F :: (Ei ++ ext xs[i]), st.frames⟩ =
            (.ok (.ref "Array" H), ⟨E, st.out, st.heap ++ HeapObj.arr (F ++ [q xs[i] L]) :: (Ei ++ ext xs[i]), st.frames⟩) := by
          intro E; rw [cons_eq_mid st.heap _ (.arr F), cons_eq_mid st.heap _ (.arr (F ++ [q xs[i] L]))]
          rw [dispatch_array, arr_shovel_run rfl (arrGet_mid _ _ _)]; simp -implicitDefEqProofs only [St.setHeap, H, heap_set_mid]
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hy1, hpY, handleO, excO, isAM_run, hisa]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hA, hB', hpc]; simp
        all_goals (simp -implicitDefEqProofs only [restoreVars, hx, hv, lookup_filter_ite, lookup_set_ite]; simp [hy]; try (simp [blockMarker] at hm ⊢; exact hm))
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by
        show arrGet _ b = _; rw [hI.1, List.append_assoc]; exact arrGet_append_list ha _) hstep hfuel h0
    simp -implicitDefEqProofs only [Block.run] at h ⊢
    simp -implicitDefEqProofs only [E0] at h
    rw [h]
    simp [bindO, hy, hsh, hso, hsf, List.take_of_length_le, H]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all [H]

theorem flat_map_call (ms : Methods) (hn : ms.find? (blockName "__enum_flat_map") = none)
    (ht : blockTarget? ms (blockName "__enum_flat_map") = some "__enum_flat_map")
    (hf : ms.find? "__enum_flat_map" = some EnumerableDefs.«__enum_flat_map») {k b : Nat} {xs : List Value} {c : Ctx}
    {st : St} {ub : Blk} {q : Value → Value} {pc : Value → List Value} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs)
    (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hp : ∀ x ∈ xs, FlatPiece st.heap (q x) (pc x)) :
    table ms (k + 1) (blockName "__enum_flat_map") [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.map pc).flatten] }) := by
  obtain ⟨hq', hp'⟩ := flat_pure_grow hq hp
  rw [flat_map_grow_call ms hn ht hf hc ha hfuel hq' hp']; simp

/-- **`__enum_flat_map` と組み込みの `Array#flat_map`**: ブロックが状態を変えずに、いまのヒープの配列か `Array` でない値を返すなら、
どちらも新しい配列を1つ作り、結果とヒープがちょうど一致する。組み込みは配列の要素を while で1つずつ `<<` し、Spinel の定義は
`concat` で足す。 -/
theorem flat_map_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_flat_map") = none)
    (ht : blockTarget? ms (blockName "__enum_flat_map") = some "__enum_flat_map")
    (hf : ms.find? "__enum_flat_map" = some EnumerableDefs.«__enum_flat_map») (hms : NoDef ms "Array#flat_map&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Value} {pc : Value → List Value}
    (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x), s))
    (hp : ∀ x ∈ xs, FlatPiece st.heap (q x) (pc x)) (hpl : ∀ x ∈ xs, (pc x).length < c.fuel)
    (hmode : c.mode = .cruby ∨ ∀ x ∈ xs, (pc x).length < 9223372036854775807) :
    table ms (k + 1) (blockName "__enum_flat_map") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "flat_map")) [.ref "Array" b] c st := by
  rw [flat_map_call ms hn ht hf hc ha hfuel hq hp, arr_flat_map_call hms hc ha hfuel hq hp hpl hmode]


/-- **`__enum_flat_map` と組み込みの `Array#flat_map`（ブロックがヒープを伸ばす場合）**: ブロックが環境と出力を変えずに、
ヒープの後ろに `ext x` を足して値 `q x L`（`L` は足す前のヒープの長さ）を返し、その値が `FlatPieceAt` で決まる列 `pc x` に
なるなら、結果とヒープがちょうど一致する。どちらも先に結果の配列を1つ作ってから要素ごとにブロックを呼ぶので、ブロックが
作る配列（`{ |x| [x, x] }` など）は同じ番地に並ぶ。 -/
theorem flat_map_grow_eq_builtin (ms : Methods) (hn : ms.find? (blockName "__enum_flat_map") = none)
    (ht : blockTarget? ms (blockName "__enum_flat_map") = some "__enum_flat_map")
    (hf : ms.find? "__enum_flat_map" = some EnumerableDefs.«__enum_flat_map») (hms : NoDef ms "Array#flat_map&")
    {k k' b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {q : Value → Nat → Value} {pc : Value → List Value}
    {ext : Value → Heap} (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → ub [x] s = (.ok (q x s.heap.length), { s with heap := s.heap ++ ext x }))
    (hp : ∀ x ∈ xs, ∀ L, FlatPieceAt st.heap (ext x) L (q x L) (pc x)) (hpl : ∀ x ∈ xs, (pc x).length < c.fuel)
    (hmode : c.mode = .cruby ∨ ∀ x ∈ xs, (pc x).length < 9223372036854775807) :
    table ms (k + 1) (blockName "__enum_flat_map") [.ref "Array" b] c st =
      table ms (k' + 2) (blockName (methodKey "Array" "flat_map")) [.ref "Array" b] c st := by
  rw [flat_map_grow_call ms hn ht hf hc ha hfuel hq hp, arr_flat_map_grow_call hms hc ha hfuel hq hp hpl hmode]

end SpinelSem.Specs.EnumerableDefs
