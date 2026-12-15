import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumerableDefs
import SpinelSem.ArrFindLemmas
import SpinelSem.PredIndexLemmas
import SpinelSem.DropWhileLemmas
import SpinelSem.EnumMoreLemmas
import SpinelSem.NumMixLemmas
import SpinelSem.ComparableLemmas
import SpinelSem.EnumerableLemmas

/-!
# tests/programs/enumerable_defs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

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
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! Spinel の builtins/enumerable.rb の定義（`__enum_<名前>(recv)`）を、Array の受け手で組み込みのメソッドと比べる。
ブロックは状態を変えずに `q x` を返すものとする（`hq`）。

- `any?`・`all?`・`none?`・`find`・`find_index`・`take_while`・`drop_while`・`count`: 結果がちょうど一致する（`*_eq_builtin`）
- `min_by`・`max_by`: ブロックの値が Integer のとき一致する
- `partition`: 返す組の中身は同じ。新しい配列を作る順だけが違う（`partition_vs_builtin`）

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
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [ans, hany, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp [bindO, hr, hany, hsh, hso, hsf, ans]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        simp only [hp, Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hall : xs.all p = false := all_false_of_mem hxi hp
        simp only [ans, hall, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = true := by simpa using hp
        simp only [hp', ite_true]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf (by simp [p, hp'])⟩ <;>
          simp only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? (fun x => !p x) = none := by simpa [List.take_of_length_le] using hnf
      have hall : xs.all p = true := all_of_find_not_none hnone
      simp [bindO, hr, hall, hsh, hso, hsf, ans]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hany : xs.any p = true := List.any_eq_true.2 ⟨xs[i], hxi, hp⟩
        simp only [ans, hany, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]; rfl
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hany : xs.any p = false := by
        rw [List.any_eq_false]; intro x hx; have := List.find?_eq_none.1 hnone x hx; simpa using this
      simp [bindO, hr, hany, hsh, hso, hsf, ans]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        have hfind : xs.find? p = some xs[i] := find?_of_take_none hi hnf hp
        simp only [ans, hfind, Option.getD_some, restoreVars, hx]
        rw [lookup_filter_ne _ (by decide), lookup_set_self]
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        · rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        · rw [lookup_filter_self]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      simp [bindO, hr, hnone, hsh, hso, hsf, ans]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        simp only [hp, ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [ans, findIdx?_of_take_none hi hnf hp, idxVal, restoreVars, hx]
        simp only [lookup_filter_ite, lookup_set_ite]; simp
      · left
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, hsh, hso, hsf, ?_, ?_, ?_, ?_, find?_take_succ_none hi hnf hp'⟩ <;>
          simp only [restoreVars, hx] <;>
          simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, blockMarker] <;> simp [blockMarker] at hm <;> exact hm
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, -, hnf⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hnone : xs.find? p = none := by simpa [List.take_of_length_le] using hnf
      have hidx : xs.findIdx? p = none := findIdx?_none_of_find_none hnone
      simp [bindO, hr, hidx, idxVal, hsh, hso, hsf, ans]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        simp only [hp, ite_true]
        rw [dispatch_array]
        have hH : arrGet (st.heap ++ [.arr (xs.take i)]) H = some (xs.take i) := arrGet_append_self _ _
        rw [arr_shovel_run rfl hH]
        simp [handleO, excO, St.setHeap]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?heap, rfl, rfl, ?o, ?m, ?x, ?all⟩
        case heap => rw [set_last, List.take_add_one, List.getElem?_eq_getElem hi]
        case o => simp only [restoreVars, hx]; rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
        case m => simp only [restoreVars, hx]; rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hm]
        case x => simp only [restoreVars, hx]; rw [lookup_filter_self]
        case all =>
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.all_append, hall]
          simp only [List.all_cons, List.all_nil, p, hp, Bool.and_true]
      · right
        have hp' : (q xs[i]).truthy = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ?_, rfl, rfl, ?_⟩
        · rw [takeWhile_of_take_all hi hall hp']
        · simp only [restoreVars, hx]
          rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), hr]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, by simp⟩
    rcases each_arr_stops (mode := c.mode) I Q (fun i s hI => by rw [hI.1, arrGet_append hbl]; exact ha) hstep hfuel h0 with
      ⟨s', h, hsh, hso, hsf, hr, -, -, hall⟩ | ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
      rw [h]
      have hall' : xs.all p := by simpa [List.take_of_length_le] using hall
      have htw : xs.takeWhile p = xs := takeWhile_of_all hall'
      simp [bindO, hr, hsh, hso, hsf, htw, List.take_of_length_le]
    · simp only [Block.run] at h ⊢
      simp only [E0] at h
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
        intro E; rw [dispatch_array, arr_shovel_run rfl hH]; simp only [St.setHeap, H, set_last]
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
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp only [show ("dropping" = "x") = False by decide, ite_false, ite_true]; rw [hall1]; first | (rw [hd, hA]; rfl) | rfl)
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1, arrGet_append hbl]; exact ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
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
        simp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      simp only [blockMarker] at hm
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, blockMarker]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_lt, lit_run, blockMarker]
        by_cases hlt : cmpI (kf xs[i]) bk < 0
        · have hlt' : kf xs[i] < bk := cmpI_neg.mp hlt
          simp only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd, blockMarker]
        · have hlt' : ¬ kf xs[i] < bk := fun h => hlt (cmpI_neg.mpr h)
          simp only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd, blockMarker]
    let E0 : Env := [("found", Value.bool false), ("best_key", Value.nil), ("best", Value.nil), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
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
        simp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      simp only [blockMarker] at hm
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, blockMarker]
      | some e =>
        obtain ⟨bb, bk⟩ := e
        rw [hp] at hb hk hfd
        simp at hb hk
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, hk, dispatch_cmp _ (.int (kf xs[i])) (.int bk) rfl, spaceship_int, isAM_run, hni, binop, binopO, evalBinOp_gt, lit_run, blockMarker]
        by_cases hlt : 0 < cmpI (kf xs[i]) bk
        · have hlt' : bk < kf xs[i] := cmpI_pos.mp hlt
          simp only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd, blockMarker]
        · have hlt' : ¬ bk < kf xs[i] := fun h => hlt (cmpI_pos.mpr h)
          simp only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd, blockMarker]
    let E0 : Env := [("found", Value.bool false), ("best_key", Value.nil), ("best", Value.nil), ("%block", Value.bool true),
      ("recv", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hb, hsh, hso, hsf, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [table_block_call hn ht hf rfl h1]
  cases st; simp_all


theorem builtinEnumTarget_arrMinBy :
    builtinEnumTarget? "Array#min_by&" = some (enumrWrapM "Array" (enumByM "Array" "min_by" .lt), true) := by
  with_unfolding_all rfl

theorem arr_min_by_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int}
    (hms : NoDef ms "Array#min_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "min_by")) [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (a < b)) kf xs), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMinBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumByM, enumByE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, cmpChkE, cmpIntE]
  have hpr : ((cmpClassE "Array" (Expr.var enumY)).hasProcRet || (cmpReprE "Array" (Expr.var enumK)).hasProcRet ||
      (enumByNE "min_by" (BinOp.lt == BinOp.gt)).hasProcRet || (enumrNewE "min_by" (Expr.var cmpA)).hasProcRet) = false := by
    decide
  simp only [hpr]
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
        simp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote, denoteArgs_cons, denoteArgs_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, hk]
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
          simp only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd]
        · have hlt' : ¬ kf xs[i] < bk := fun h => hlt (cmpI_neg.mpr h)
          simp only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd]
    let E0 : Env := [("%r", Value.nil), ("%f", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    refine ⟨s', ?_, hso, hsh, hsf⟩
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hb, List.take_of_length_le, P, byVal]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; simp_all

theorem builtinEnumTarget_arrMaxBy :
    builtinEnumTarget? "Array#max_by&" = some (enumrWrapM "Array" (enumByM "Array" "max_by" .gt), true) := by
  with_unfolding_all rfl

theorem arr_max_by_call {ms : Methods} {k b : Nat} {xs : List Value} {c : Ctx} {st : St} {ub : Blk} {kf : Value → Int}
    (hms : NoDef ms "Array#max_by&") (hc : c.blk = some ub) (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hq : ∀ x ∈ xs, ∀ s, s.frames = st.frames → s.heap = st.heap → ub [x] s = (.ok (.int (kf x)), s)) :
    table ms (k + 2) (blockName (methodKey "Array" "max_by")) [.ref "Array" b] c st =
      (.ok (byVal (fun a b => decide (b < a)) kf xs), st) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrMaxBy, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumrWrapM, enumrWrapNames, Expr.withEnumr, methodKey, List.find?, enumByM, enumByE, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU, enumNeedBlockE, cmpChkE, cmpIntE]
  have hpr : ((cmpClassE "Array" (Expr.var enumY)).hasProcRet || (cmpReprE "Array" (Expr.var enumK)).hasProcRet ||
      (enumByNE "max_by" true).hasProcRet || (enumrNewE "max_by" (Expr.var cmpA)).hasProcRet) = false := by
    decide
  simp only [hpr]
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
        simp only [P]; rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
      have hni : ∀ (h : Heap) (n : Int), isAVH h (.int n) "NilClass" = false := fun _ _ => rfl
      have hii : ∀ (h : Heap) (n : Int), isAVH h (.int n) "Integer" = true := fun _ _ => rfl
      cases hp : P i with
      | none =>
        rw [hp] at hb hk hfd
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hc, hq', var, env_lookup_eq, lookup_set_ite,
          hfd, hm, handleO, excO, blockMarker, enumX, enumY, cmpVar, enumF, enumK, enumR, denote, denoteArgs_cons, denoteArgs_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;> simp [hm, hk]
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
          simp only [hlt, ite_true]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hfd]
        · have hlt' : ¬ bk < kf xs[i] := fun h => hlt (cmpI_pos.mpr h)
          simp only [hlt, ite_false]
          refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [restoreVars, hx, hkey, hcv, lookup_filter_ite, lookup_set_ite, hP1, hp, byPick] <;>
            simp [hm, hlt', hb, hk, hfd]
    let E0 : Env := [("%r", Value.nil), ("%f", Value.bool true), ("%a", Value.nil), ("%u", Value.bool true),
      ("%block", Value.bool true), ("self", Value.ref "Array" b)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hb, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    refine ⟨s', ?_, hso, hsh, hsf⟩
    simp only [Block.run] at h ⊢
    simp only [E0] at h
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

theorem filter_take_succ' (p : Value → Bool) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).filter p = (ys.take i).filter p ++ (if p ys[i] then [ys[i]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : p ys[i] <;> simp [h]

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
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_fst _ _ _)]; simp only [St.setHeap, H, set_two_fst]
      have hpN : ∀ E, dispatch (table ms k) (.ref "Array" (H + 1)) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np)], st.frames⟩ =
          (.ok (.ref "Array" (H + 1)), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter p), .arr ((xs.take i).filter np ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_snd _ _ _)]; simp only [St.setHeap, H, set_two_snd]
      have hfp := filter_take_succ' p xs hi
      have hfn := filter_take_succ' np xs hi
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hy1, hno1, hp, hpY, hpN, handleO, excO] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp, hfn]; simp [p, np, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hy]; done)
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [hno]; done)
        | (dsimp only; simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr [], .arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hy, hno, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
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
  with_unfolding_all rfl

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
  simp only [blockName, methodKey, Methods.find?] at h1 h2 h3 ⊢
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
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_fst _ _ _)]; simp only [St.setHeap, H, set_two_fst]
      have hpR : ∀ E, dispatch (table ms (k + 1)) (.ref "Array" (H + 1)) "<<" [xs[i]] c
          ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p)], st.frames⟩ =
          (.ok (.ref "Array" (H + 1)), ⟨E, st.out, st.heap ++ [.arr ((xs.take i).filter np), .arr ((xs.take i).filter p ++ [xs[i]])], st.frames⟩) := by
        intro E; rw [dispatch_array, arr_shovel_run rfl (arrGet_two_snd _ _ _)]; simp only [St.setHeap, H, set_two_snd]
      have hfp := filter_take_succ' p xs hi
      have hfn := filter_take_succ' np xs hi
      cases hp : (q xs[i]).truthy <;>
        simp [Block.run, blockM, blockO, bindParams, rubym, yieldM, yieldO, hm1, hc, hq', var, env_lookup_eq, lookup_set_self,
          hr1, hs1, hp, hpS, hpR, handleO, excO, enumX, enumY, cmpVar, denote, denoteArgs_cons, denoteArgs_nil] <;>
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (dsimp only; rw [hfp, hfn]; simp [p, np, hp]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hr]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [hs]; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp; done)
        | (dsimp only; simp only [restoreVars, hx, hy, hcv, lookup_filter_ite, lookup_set_ite]; simp [blockMarker] at hm ⊢; exact hm)
        | trace_state
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr [], .arr []], frames := st.frames } :=
      ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hr, hs, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by show arrGet _ b = _; rw [hI.1]; simpa [arrGet, List.getElem?_append_left hbl] using ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, hr, hs, hsh, hso, hsf, List.take_of_length_le, H, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, env_lookup_eq]
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  simp [denote, rubym, blockGivenM_run, Env.lookup, List.lookup, blockMarker, selfKey] at h1 ⊢
  rw [h1]; cases st; simp_all [p, np, H]


theorem countP_take_succ (p : Value → Bool) (ys : List Value) {i : Nat} (hi : i < ys.length) :
    (ys.take (i + 1)).countP p = (ys.take i).countP p + (if p ys[i] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append]
  by_cases h : p ys[i] <;> simp [h]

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
        simp only [restoreVars, hx, lookup_filter_ite, lookup_set_ite] <;>
        first
        | (simp [hN, hc1, p, hp]; done)
        | (simp [blockMarker] at hm ⊢; exact hm)
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap, frames := st.frames } :=
      ⟨rfl, rfl, rfl, by simp [E0], rfl, rfl⟩
    obtain ⟨s', h, hsh, hso, hsf, hN, -⟩ :=
      each_arr_inv_of_stops (mode := c.mode) I (fun i s hI => by rw [hI.1]; exact ha) hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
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

end SpinelSem.Specs.EnumerableDefs
