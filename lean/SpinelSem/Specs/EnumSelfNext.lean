import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumSelfNext
import SpinelSem.EnumSelfLemmas

/-!
# tests/programs/enum_self_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumSelfNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumSelfNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumSelfNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumSelfNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_self_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumSelfNext.program =
      { stdout := "[3, 5, 7, 9]\n[]\n[]\n[2, 4, 6]\n[]\n[4, 5]\n[4, 5]\n[]\n[1, 2, 3]\n[1, 5, 9]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- enum_self_next.rb のメソッド表。 -/
def esnMs : Methods := [EnumSelfNext.«diffs», EnumSelfNext.«twice_each», EnumSelfNext.«first_upto»]

theorem esnMs_free : EnumrFree esnMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esnMs_nodef (f : String) (hf : f ∈ ["Enumerator#first", "Enumerator#each&"]) : NoDef esnMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 長さより大きい `first(n)`

`first_upto(xs, n)` は `xs.each.first(n)`。`arr_each_enumr`（ブロックなしの `each` は位置 0 の Enumerator を作る）と
`enumr_arr_take`（配列の `each` の Enumerator の `first(n)` は `xs.take n`）を重ねる。`n` が長さより大きくても同じ式で言える。
-/

/-- **`first_upto` の仕様**: 配列 `xs`（番地 `pa`）と `n ≥ 1` について、`first_upto(xs, n)` は `xs.take n` の新しい配列を返す
（`n` が長さより大きければ `xs` の要素全部）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem first_upto_call (k pa n : Nat) (ys : List Value) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some ys)
    (hfuel : ys.length < c.fuel) (hn : 0 < n) :
    ∃ st', table esnMs (k + 6) "first_upto" [.ref "Array" pa, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (ys.take n) := by
  have hb : ∃ S2, denote (table esnMs (k + 5)) EnumSelfNext.«first_upto».body c
      { st with env := ["xs", "n"].zip [Value.ref "Array" pa, Value.int n] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (ys.take n) := by
    rw [EnumSelfNext.Code.«first_upto_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("n", Value.int n)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := esnMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) esnMs_free
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hE
    have hpa : pa < st.heap.length := arrGet_lt ha
    obtain ⟨s', hrun, -, ho, hva, -⟩ := enumr_arr_take (k := k) (n := n) (.inl rfl) esnMs_free (esnMs_nodef _ (by simp))
      hf hrecv hmeth (arrGet_append_list ha _) hfuel hn { st with env := E0, heap := st.heap ++ [.fields fs] } rfl
    simp -implicitDefEqProofs only [EnumSelfNext.Code.«first_upto», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [methodKey, show ("Enumerator" ++ "#" ++ "first") = "Enumerator#first" from rfl]
    simp -implicitDefEqProofs only [List.length_append, List.length_singleton] at hrun hva
    exact ⟨_, hrun, ho, hva⟩
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumSelfNext.«first_upto») rfl rfl hb, ho, ha'⟩

/-!
### Enumerator 自身を書き換えるブロック

`twice_each(xs)` は `e = xs.each` を `e.each { |x| r << x + e.next }` で回す。ブロックの中の `e.next` は Enumerator `e` の位置を
書き換えるが、`each` は覚えた配列を最初に読むだけなので、配列の要素を順に渡し続ける（`arr_enum_chunkStopsW`。書き換えてよい
番地に Enumerator の番地を入れられる）。`i` 回目のブロックでは `next` の位置も `i` なので、`e.next` は `xs[i]` を返す
（`arr_enum_next`）。不変条件は「Enumerator の位置は `i`、`r` は前から `i` 個の 2 倍」。
-/

/-- 整数を 2 倍した値。 -/
def dbl (x : Int) : Value := .int (x + x)

theorem arrEnumAt_append {h : Heap} {a b i : Nat} (hE : ArrEnumAt h a b i) (t : Heap) : ArrEnumAt (h ++ t) a b i := by
  obtain ⟨fs, hf, h1⟩ := hE
  exact ⟨fs, fieldsGet_append_list hf t, h1⟩

theorem arrEnumAt_set_ne {h : Heap} {a b i q : Nat} (hE : ArrEnumAt h a b i) (hq : q ≠ a) (o : HeapObj) :
    ArrEnumAt (h.set q o) a b i := by
  obtain ⟨fs, hf, h1⟩ := hE
  refine ⟨fs, ?_, h1⟩
  simp -implicitDefEqProofs only [fieldsGet, List.getElem?_set, hq, ite_false] at hf ⊢
  exact hf

/-- **`twice_each` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`twice_each(xs)` は `xs` の各要素の 2 倍を並べた新しい配列を
返す（ブロックの中の `e.next` が、`each` が渡すのと同じ要素を返す）。出力は変えない。前提は、2 倍が整数のモードに収まること、
要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem twice_each_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ x ∈ xs, Fits c.mode (x + x)) :
    ∃ st', table esnMs (k + 6) "twice_each" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (xs.map dbl) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table esnMs (k + 5)
  have hb : ∃ S2, denote T EnumSelfNext.«twice_each».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (xs.map dbl) := by
    rw [EnumSelfNext.Code.«twice_each_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := esnMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) esnMs_free
    let n0 := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs, .arr []]
    simp -implicitDefEqProofs only [EnumSelfNext.Code.«twice_each», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok, assign_run, arrLit, allocO]
    have hEe : ∀ q, List.lookup "e" ((E0.set "e" (Value.ref "Enumerator" st.heap.length)).set "r" q) =
        some (.ref "Enumerator" st.heap.length) := by
      intro q; simp [E0, Env.set, List.lookup]
    simp -implicitDefEqProofs only [hEe, List.append_assoc, List.cons_append, List.nil_append]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl, List.length_append,
      List.length_singleton]
    generalize hY : yieldBlkO _ _ _ = Y
    let E2 : Env := (E0.set "e" (Value.ref "Enumerator" n0)).set "r" (Value.ref "Array" (n0 + 1))
    let W : Nat → Prop := fun j => j = n0 ∨ j = n0 + 1
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E2 :: st.frames ∧ ArrEnumAt s.heap n0 pa i ∧
      arrGet s.heap (n0 + 1) = some ((xs.take i).map dbl)
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    obtain ⟨r, s', hrun, hcase⟩ := arr_enum_chunkStopsW (g := "Enumerator#each") (W := W) (k := k + 3) (a := n0) (.inr rfl)
      (esnMs_nodef _ (by simp [blockName])) (by simp [W]; omega) hH2a (by simpa [hyl] using hfuel)
      Y { env := E2, out := st.out, heap := H2, frames := E2 :: st.frames } J (fun _ _ => False)
      ⟨fs', by simpa [H2] using fieldsGet_append_list hf [.arr []], hrecv, hmeth⟩ (HeapUpd.refl _ _)
      (fun i s e h => h)
      (fun i s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, arrGet_append_list h4 t⟩)
      ⟨rfl, rfl, by simpa [H2] using arrEnumAt_append ⟨fs', hf, hrecv, hmeth, hpos⟩ [.arr []], by simp [H2, arrGet, n0]⟩
      (by
        intro i hi s v ⟨ho, hfr, hE, hr⟩ hu hR
        left
        obtain ⟨hi', rfl⟩ := hR
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by simp [W]; omega) hH2a
        let S1 : St := { env := E2.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) esnMs_free hE hA hi
          (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        rw [hyi] at hnext
        have hr1 : arrGet s1.heap (n0 + 1) = some ((xs.take i).map dbl) := by
          simp -implicitDefEqProofs only [arrGet, hq1 (n0 + 1) (by omega)]; exact hr
        have hql : n0 + 1 < s1.heap.length := arrGet_lt hr1
        have hfi : Fits c.mode (xs[i] + xs[i]) := hfit _ (List.getElem_mem hxi)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hlx : (E2.set "x" (.int xs[i])).lookup "x" = .int xs[i] := Env.lookup_set_self _ _ _
        have hlr : (E2.set "x" (.int xs[i])).lookup "r" = .ref "Array" (n0 + 1) := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E2, Env.set, Env.lookup]
        have hle : (E2.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E2, Env.set, Env.lookup, List.lookup]
        have hs1e : s1.env = E2.set "x" (.int xs[i]) := he1
        have hpush : dispatch T (.ref "Array" (n0 + 1)) "<<" [.int (xs[i] + xs[i])] c s1 =
            (.ok (.ref "Array" (n0 + 1)), { s1 with heap := s1.heap.set (n0 + 1) (.arr ((xs.take i).map dbl ++ [dbl xs[i]])) }) := by
          rw [dispatch_array]; simp [arraySendO, hr1, St.setHeap, dbl]
        have hbind : bindParams E2 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E2.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        simp -implicitDefEqProofs only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [show ({ s with env := E2.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp -implicitDefEqProofs only [S1, hlx, hlr, hle, hdn, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
        simp -implicitDefEqProofs only [liftE, bindO_ok, hpush, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · have hu1 : HeapUpd W s.heap s1.heap :=
            ⟨by simp [S1] at hl1; omega, fun j _ hW => hq1 j (fun h => hW (.inl h))⟩
          exact hu1.trans (HeapUpd.set (.inr rfl) _)
        · have hrv : restoreVars E2 ["x"] (E2.set "x" (Value.int xs[i])) = E2 := by
            simp [restoreVars, E2, E0, Env.set, List.filter, List.lookup]
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1],
            arrEnumAt_set_ne hE1 (by omega) _, ?_⟩
          rw [arrGet_set_self hql, List.take_add_one, List.getElem?_eq_getElem hxi, List.map_append]
          rfl)
    rcases hcase with ⟨v', rfl, -, hu, ho, hfr, -, hva⟩ | ⟨e, -, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E2, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := E2, frames := st.frames }, ?_, ho, ?_⟩
      · simp [E2, Env.set, List.lookup, n0]
      · rw [hyl, List.take_length] at hva
        simpa using hva
    · exact hF.elim
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumSelfNext.«twice_each») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.EnumSelfNext
