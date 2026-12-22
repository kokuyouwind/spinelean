import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumExtSum
import SpinelSem.EnumNextLemmas

/-!
# tests/programs/enum_ext_sum.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumExtSum.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumExtSum.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumExtSum.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumExtSum

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_ext_sum.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumExtSum.program =
      { stdout := "14\n0\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 外部イテレータ（`Enumerator#next` と `loop`）の一般の仕様から

`ext_sum` は `xs.each` で作った Enumerator を `loop` の中で `next` して足していく。`arr_each_enumr`（ブロックなしの `each` は
位置 0 の Enumerator を作る）、`arr_enum_next`（`next` は i 番目を返して位置を進める）、`arr_enum_next_end`（最後まで回ったら
StopIteration）、`loop_stops`（`loop` は StopIteration で止まる）を組み合わせて、どんな整数の配列でも和を返すことを示す。
-/

/-- enum_ext_sum.rb のメソッド表。 -/
def esMs : Methods := [EnumExtSum.«ext_sum»]

theorem esMs_free : EnumrFree esMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esMs_loop : esMs.find? "%loop&" = none ∧ blockTarget? esMs "%loop&" = none ∧ procArgTarget? esMs "%loop&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem sum_take_succ (xs : List Int) {i : Nat} (hi : i < xs.length) : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append, List.sum_singleton]

theorem arrGet_congr {h h' : Heap} {b : Nat} (hq : h'[b]? = h[b]?) : arrGet h' b = arrGet h b := by
  simp [arrGet, hq]

/-- **`ext_sum` の仕様**: 整数の配列 `xs` について、外部イテレータで足した結果は `xs.sum`。出力は変えない。
前提は、途中の和が整数のモードに収まること、配列の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem ext_sum_call (k b : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (xs.take i).sum) :
    ∃ st', table esMs (k + 5) "ext_sum" [.ref "Array" b] c st = (.ok (.int xs.sum), st') ∧ st'.out = st.out := by
  have hfits : ∀ n : Nat, n ≤ xs.length → Fits c.mode (n : Int) := fun n hn =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  let S0 : St := { st with env := [("xs", .ref "Array" b)] }
  obtain ⟨fs, heach, hE0⟩ := arr_each_enumr (ms := esMs) (k := k + 2) (b := b) (c := c) (st := S0) esMs_free
  let n0 := st.heap.length
  let BODY : RubyM Value := do
    assign "t" (← binop .add (← var "t") (← dispatch (table esMs (k + 4)) (← var "e") "next" []))
  let I : Nat → St → Prop := fun n s => n ≤ xs.length ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    s.env.lookup "t" = .int (xs.take n).sum ∧ ArrEnumAt s.heap n0 b n ∧ arrGet s.heap b = some (ints xs)
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int xs.sum
  have hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env [] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = st.frames ∧
        Q { s' with env := restoreVars s.env [] s'.env, frames := st.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE, hA⟩ hsf
    have hdisp : dispatch (table esMs (k + 4)) (.ref "Enumerator" n0) "next" [] c s =
        table esMs (k + 1 + 3) "Enumerator#next" [.ref "Enumerator" n0] c s := by
      rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
    by_cases hlt : n < xs.length
    · left
      obtain ⟨s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ := arr_enum_next (k := k + 1) esMs_free hE hA
        (by simpa [ints] using hlt) (by simpa [ints] using hfuel) (by simpa [ints] using hm)
      have hadd : Fits c.mode ((xs.take n).sum + xs[n]) := by
        have := hfit (n + 1) (by omega); rwa [sum_take_succ xs hlt] at this
      refine ⟨.int ((xs.take n).sum + xs[n]), { s1 with env := s1.env.set "t" (.int ((xs.take n).sum + xs[n])) }, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdisp, hnext, hst]
        simp [ints, binop, binopO, evalBinOp_add hadd, assign_run, liftE]
      · simp [hf1, hsf]
      · have hbn : b ≠ n0 := by obtain ⟨fs', hf', -⟩ := hE; exact fieldsGet_arrGet_ne hf' hA
        refine ⟨by omega, by simp [ho1, hso], ?_, ?_, hE1, ?_⟩
        · simp [restoreVars, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), he1, hse]
        · simp [restoreVars, Env.lookup_set_self, sum_take_succ xs hlt]
        · rw [arrGet_congr (hq1 b hbn)]; exact hA
    · right
      have hle : xs.length ≤ n := by omega
      obtain ⟨s1, hnext, he1, ho1, hf1, -, -⟩ := arr_enum_next_end (k := k + 1) esMs_free hE hA
        (by simpa [ints] using hle) (by simpa [ints] using hfuel) (by simpa [ints] using hm)
      refine ⟨"iteration reached an end", .ref "Array" b, s1, ?_, hf1.trans hsf, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdisp, hnext]
        rfl
      · simp [ho1, hso]
      · have hnl : n = xs.length := by omega
        subst hnl
        simp [restoreVars, he1, hst]
  have hz0 : Fits c.mode 0 := by simpa using hfits 0 (Nat.zero_le _)
  -- ループの前の状態
  let H1 : Heap := st.heap ++ [.fields fs]
  let E2 : Env := Env.set (Env.set [("xs", Value.ref "Array" b)] "e" (Value.ref "Enumerator" n0)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hA1 : arrGet H1 b = some (ints xs) := by
    rw [arrGet_congr (h := st.heap) (List.getElem?_append_left (arrGet_lt ha))]; exact ha
  have hI0 : I 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide),
    Env.lookup_set_self], by simp [S2, E2, Env.lookup_set_self], hE0, hA1⟩
  obtain ⟨sF, hloop, hQo, hQt⟩ := loop_stops (ms := esMs) (k := k + 3) (ls := []) (body := BODY) (c := c) (st := S2) esMs_loop
    I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote (table esMs (k + 4)) EnumExtSum.«ext_sum».body c { st with env := ["xs"].zip [Value.ref "Array" b] } =
      (.ok (.int xs.sum), sF) := by
    rw [EnumExtSum.Code.«ext_sum_eq»]
    have heach' : dispatch (table esMs (k + 4)) (Value.ref "Array" b) "each" [] c
        { env := [("xs", Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := [("xs", Value.ref "Array" b)], out := st.out, heap := H1, frames := st.frames }) := heach
    have hz : (["xs"].zip [Value.ref "Array" b]) = [("xs", Value.ref "Array" b)] := rfl
    have hx : Env.lookup [("xs", Value.ref "Array" b)] "xs" = Value.ref "Array" b := rfl
    simp only [EnumExtSum.Code.«ext_sum», RubyM.bind_run, var_run, bindO_ok, assign_run, lit_run hz0]
    rw [hz, hx, heach']
    simp only [bindO_ok]
    have hloop' : callBlockM (table esMs (k + 3 + 1)) "%loop" [] (blockM [] [] BODY) c S2 = (.ok .nil, sF) := hloop
    simp only [show k + 3 + 1 = k + 4 from rfl] at hloop'
    rw [hloop']
    simp [hQt]
  exact ⟨_, table_call (m := EnumExtSum.«ext_sum») rfl rfl hb, by simp [hQo]⟩

end SpinelSem.Specs.EnumExtSum
