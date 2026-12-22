import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LoopResult
import SpinelSem.EnumNextLemmas

/-!
# tests/programs/loop_result.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LoopResult.Code.<メソッド名>`）と、
それが評価器と一致すること（`LoopResult.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LoopResult.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LoopResult

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/loop_result.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LoopResult.program =
      { stdout := "[3, 1, 4, 5]\n[]\n[\"a\", \"b\"]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
### 値を使う位置の `loop` と StopIteration#result

`drain` は `xs.each` で作った Enumerator を `loop` の中で最後まで `next` し、`loop` の値（StopIteration#result）を返す。
`arr_enum_next`（`next` は i 番目を返して位置を進める）、`arr_enum_next_end`（最後まで回ったら、`result` が配列の
StopIteration）、`loop_value`（値を使う位置の `loop` は StopIteration#result を返す）を組み合わせて、どんな配列でも
**その配列そのもの**（同じ番地の参照）を返すことを示す。
-/

/-- loop_result.rb のメソッド表。 -/
def lrMs : Methods := [LoopResult.«drain»]

theorem lrMs_free : EnumrFree lrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem lrMs_loop : lrMs.find? "%loop_v&" = none ∧ blockTarget? lrMs "%loop_v&" = none ∧ procArgTarget? lrMs "%loop_v&" = none :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem arrGet_congr' {h h' : Heap} {b : Nat} (hq : h'[b]? = h[b]?) : arrGet h' b = arrGet h b := by
  simp [arrGet, hq]

/-- **`drain` の仕様**: 配列 `xs`（要素は何でもよい）について、`loop { e.next }` の値は StopIteration#result で、
`xs.each` の値の配列そのもの（同じ番地 `b` の参照）。出力は変えず、配列の中身も変えない。
前提は、配列の長さが繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem drain_call (k b : Nat) (ys : List Value) (c : Ctx) (st : St) (ha : arrGet st.heap b = some ys)
    (hfuel : ys.length < c.fuel) (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807) :
    ∃ st', table lrMs (k + 5) "drain" [.ref "Array" b] c st = (.ok (.ref "Array" b), st') ∧ st'.out = st.out ∧
      arrGet st'.heap b = some ys := by
  let S0 : St := { st with env := [("xs", .ref "Array" b)] }
  obtain ⟨fs, heach, hE0⟩ := arr_each_enumr (ms := lrMs) (k := k + 2) (b := b) (c := c) (st := S0) lrMs_free
  let n0 := st.heap.length
  let BODY : RubyM Value := do dispatch (table lrMs (k + 4)) (← var "e") "next" []
  let I : Nat → St → Prop := fun n s => n ≤ ys.length ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" n0 ∧
    ArrEnumAt s.heap n0 b n ∧ arrGet s.heap b = some ys
  let Q : Value → St → Prop := fun r s => r = .ref "Array" b ∧ s.out = st.out ∧ arrGet s.heap b = some ys
  have hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env [] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧ s'.frames = st.frames ∧
        Q r { s' with env := restoreVars s.env [] s'.env, frames := st.frames }) := by
    intro n s ⟨hn, hso, hse, hE, hA⟩ hsf
    have hdisp : dispatch (table lrMs (k + 4)) (.ref "Enumerator" n0) "next" [] c s =
        table lrMs (k + 1 + 3) "Enumerator#next" [.ref "Enumerator" n0] c s := by
      rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; rfl
    by_cases hlt : n < ys.length
    · left
      obtain ⟨s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ := arr_enum_next (k := k + 1) lrMs_free hE hA hlt hfuel hm
      refine ⟨ys[n], s1, ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdisp, hnext]
      · simp [hf1, hsf]
      · have hbn : b ≠ n0 := by obtain ⟨fs', hf', -⟩ := hE; exact fieldsGet_arrGet_ne hf' hA
        refine ⟨by omega, by simp [ho1, hso], ?_, hE1, ?_⟩
        · simp [restoreVars, he1, hse]
        · rw [arrGet_congr' (hq1 b hbn)]; exact hA
    · right
      have hle : ys.length ≤ n := by omega
      obtain ⟨s1, hnext, he1, ho1, hf1, -, hq1⟩ := arr_enum_next_end (k := k + 1) lrMs_free hE hA hle hfuel hm
      have hbn : b ≠ n0 := by obtain ⟨fs', hf', -⟩ := hE; exact fieldsGet_arrGet_ne hf' hA
      refine ⟨"iteration reached an end", .ref "Array" b, s1, ?_, hf1.trans hsf, rfl, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hdisp, hnext]
      · simp [ho1, hso]
      · show arrGet s1.heap b = some ys
        rw [arrGet_congr' (hq1 b hbn)]; exact hA
  -- ループの前の状態
  let H1 : Heap := st.heap ++ [.fields fs]
  let E2 : Env := Env.set [("xs", Value.ref "Array" b)] "e" (Value.ref "Enumerator" n0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hA1 : arrGet H1 b = some ys := by
    rw [arrGet_congr' (h := st.heap) (List.getElem?_append_left (arrGet_lt ha))]; exact ha
  have hI0 : I 0 S2 := ⟨Nat.zero_le _, rfl, by simp [S2, E2, Env.lookup_set_self], hE0, hA1⟩
  obtain ⟨r, sF, hloop, rfl, hQo, hQa⟩ := loop_value (ms := lrMs) (k := k + 3) (ls := []) (body := BODY) (c := c) (st := S2)
    lrMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote (table lrMs (k + 4)) LoopResult.«drain».body c { st with env := ["xs"].zip [Value.ref "Array" b] } =
      (.ok (.ref "Array" b), sF) := by
    rw [LoopResult.Code.«drain_eq»]
    have heach' : dispatch (table lrMs (k + 4)) (Value.ref "Array" b) "each" [] c
        { env := [("xs", Value.ref "Array" b)], out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := [("xs", Value.ref "Array" b)], out := st.out, heap := H1, frames := st.frames }) := heach
    have hz : (["xs"].zip [Value.ref "Array" b]) = [("xs", Value.ref "Array" b)] := rfl
    have hx : Env.lookup [("xs", Value.ref "Array" b)] "xs" = Value.ref "Array" b := rfl
    simp only [LoopResult.Code.«drain», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hx, heach']
    simp only [bindO_ok]
    have hloop' : callBlockM (table lrMs (k + 3 + 1)) "%loop_v" [] (blockM [] [] BODY) c S2 = (.ok (.ref "Array" b), sF) := hloop
    simp only [show k + 3 + 1 = k + 4 from rfl] at hloop'
    exact hloop'
  exact ⟨_, table_call (m := LoopResult.«drain») rfl rfl hb, by simp [hQo], by simpa using hQa⟩

end SpinelSem.Specs.LoopResult
