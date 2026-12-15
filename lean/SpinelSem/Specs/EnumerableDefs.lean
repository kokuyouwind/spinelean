import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumerableDefs
import SpinelSem.ArrFindLemmas
import SpinelSem.PredIndexLemmas
import SpinelSem.DropWhileLemmas
import SpinelSem.EnumMoreLemmas
import SpinelSem.NumMixLemmas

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


end SpinelSem.Specs.EnumerableDefs
