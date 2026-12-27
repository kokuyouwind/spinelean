import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SameLabels
import SpinelSem.ArrayEqLemmas
import SpinelSem.ExcLemmas
import SpinelSem.ObjectIdentityLemmas
import SpinelSem.WithIndexLemmas

/-!
# tests/programs/same_labels.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SameLabels.Code.<メソッド名>`）と、
それが評価器と一致すること（`SameLabels.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SameLabels.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SameLabels

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/same_labels.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SameLabels.program =
      { stdout := "true\nfalse\ntrue\n20\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 配列に入れたオブジェクトの、定義した `==`

`[a] == [b]` は、要素が同じオブジェクトなら `Label#==` を呼ばずに真、違えば `a == b` を呼ぶ（`nestEqO`。docs/decisions/2026-12-27-object-identity.md）。
どちらの道でも、答えは「番号が同じか」になる。
-/

/-- このファイルのメソッドの表 -/
abbrev ms : Methods := SameLabels.«Label».toMethods ++ [SameLabels.«same_labels?»]

/-- `Label` のオブジェクトの `is_a?(Label)` は true。 -/
theorem label_isA (H : Heap) (a : Nat) : isAVH H (.ref "Label" a) "Label" = true := by
  have hr : reservedClassNames.contains "Label" = false := by decide +kernel
  have he : isExcClass "Label" = false := by decide +kernel
  have hc : (classAncestors "Label") = "Label" :: (classAncestors "Label").tail := by decide +kernel
  have h : ∀ n, ∃ r, ancestorsH H n "Label" = "Label" :: r := by
    intro n
    cases n with
    | zero => exact ⟨_, hc⟩
    | succ n =>
      simp only [ancestorsH, hr, he, Bool.or_self, Bool.false_eq_true, ite_false]
      split <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | (rw [hc]; exact ⟨_, rfl⟩)
  obtain ⟨r, h⟩ := h H.length
  simp only [isAVH, classAncestorsH, Value.className, h, hr, Bool.false_and, Bool.false_eq_true, ite_false]
  simp

/-- `label.id` は番号を返す。 -/
theorem id_run (k a : Nat) (i : Int) (c : Ctx) (st : St) (hf : fieldsGet st.heap a = some [("@id", .int i)]) :
    dispatch (table ms (k + 1)) (.ref "Label" a) "id" [] c st = (.ok (.int i), st) := by
  have hr : curRef [("self", .ref "Label" a)] = some a := rfl
  rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
  refine table_call (m := { name := methodKey "Label" "id", params := [selfKey], body := .ivar "@id" })
    (st2 := { st with env := [(selfKey, .ref "Label" a)] }) rfl rfl ?_
  simp [denote, rubym, ivar, ivarO, hr, selfKey, hf, Env.lookup_cons]

/-- `a == b`（`Label#==`）は、番号が同じかを返し、状態を変えない。 -/
theorem eq_run (k a b : Nat) (i j : Int) (c : Ctx) (st : St) (ha : fieldsGet st.heap a = some [("@id", .int i)])
    (hb : fieldsGet st.heap b = some [("@id", .int j)]) :
    table ms (k + 2) (methodKey "Label" "==") [.ref "Label" a, .ref "Label" b] c st = (.ok (.bool (decide (i = j))), st) := by
  refine table_call (m := { name := methodKey "Label" "==", params := [selfKey, "other"], body := SameLabels.Label.«==».body })
    (st2 := { st with env := [(selfKey, .ref "Label" a), ("other", .ref "Label" b)] }) rfl rfl ?_
  rw [SameLabels.Code.Label.«==_eq»]
  have h1 := id_run k a i c { st with env := [(selfKey, .ref "Label" a), ("other", .ref "Label" b)] } ha
  have h2 := id_run k b j c { st with env := [(selfKey, .ref "Label" a), ("other", .ref "Label" b)] } hb
  simp only [selfKey] at h1 h2
  simp [SameLabels.Code.Label.«==», rubym, andM, bindO, isAM_run, selfVal, evalSelf, selfKey, Env.lookup_cons, label_isA, h1, h2,
    strLit, evalStr, Value.truthy]
  simp [dispatch, conv_nest_eq, nestEqO, binopD, binopO, evalBinOp, intBinOp, liftE]

/-- **`same_labels?(a, b)` は、2つの `Label` の番号が同じかを返す**（同じオブジェクトを渡しても、別のオブジェクトを渡しても、どちらの
モードでも）。前からあったオブジェクトと出力は変わらず、比べるための配列が2つ増えるだけ。`hd` は、`Label` が `==` を定義していること、
`hc` は、Array を開いて Comparable を足したり `==` を定義したりしていないこと。 -/
theorem same_labels_call (k a b : Nat) (i j : Int) (c : Ctx) (st : St) (ha : fieldsGet st.heap a = some [("@id", .int i)])
    (hb : fieldsGet st.heap b = some [("@id", .int j)]) (hd : definesH st.heap "Label" "==" = true) (hc : cmpClassH st.heap "Array" = false) :
    table ms (k + 3) "same_labels?" [.ref "Label" a, .ref "Label" b] c st =
      (.ok (.bool (decide (i = j))), { st with heap := st.heap ++ [.arr [.ref "Label" a], .arr [.ref "Label" b]] }) := by
  refine table_call (m := SameLabels.«same_labels?»)
    (st2 := { st with env := [("a", .ref "Label" a), ("b", .ref "Label" b)], heap := st.heap ++ [.arr [.ref "Label" a], .arr [.ref "Label" b]] }) rfl rfl ?_
  rw [SameLabels.Code.«same_labels?_eq»]
  let S : St := { st with env := [("a", .ref "Label" a), ("b", .ref "Label" b)], heap := st.heap ++ [.arr [.ref "Label" a], .arr [.ref "Label" b]] }
  have hm : ∀ o ∈ [HeapObj.arr [.ref "Label" a], .arr [.ref "Label" b]], o.noMark := by simp [HeapObj.noMark]
  have hcS : cmpClassH S.heap "Array" = false := by
    simpa only [S, cmpClassH, includedH_append_noMark hm, definesH_append_noMark hm] using hc
  have hdS : definesH S.heap "Label" "==" = true := by simpa only [S, definesH_append_noMark hm] using hd
  have hcL : cmpClassH S.heap "Label" = true := by simp [cmpClassH, hdS]
  have hl : ∀ {x : Nat} {n : Int}, fieldsGet st.heap x = some [("@id", .int n)] → fieldsGet S.heap x = some [("@id", .int n)] := by
    intro x n h
    exact fieldsGet_append_list h _
  have hx : S.heap[st.heap.length]? = some (.arr [.ref "Label" a]) := by simp [S]
  have hy : S.heap[st.heap.length + 1]? = some (.arr [.ref "Label" b]) := by simp [S]
  have he : nestEqO c.mode (fun g ws s => table ms (k + 2) g ws c s) (S.heap.length + 1) (.ref "Array" st.heap.length) (.ref "Array" (st.heap.length + 1)) S =
      (.ok (.bool (decide (i = j))), S) := by
    have hr := eq_run k a b i j c S (hl ha) (hl hb)
    have hk : nestKept S.heap S.heap st.heap.length (st.heap.length + 1) = true := by simp [nestKept, hx, hy, HeapObj.same]
    have hn : S.heap.length = (st.heap.length + 1) + 1 := by simp [S]
    rw [hn]
    by_cases hab : a = b
    · subst hab
      have hij : i = j := by simpa using ((hl ha).symm.trans (hl hb))
      simp [nestEqO, arrGetF, arrGet, hcS, hx, hy, nestAllO, bindO, Value.truthy, hk, hij]
    · simp [nestEqO, arrGetF, arrGet, hcS, hx, hy, nestAllO, hab, hcL, hdS, binopD, BinOp.cmpName?, hr, bindO, Value.truthy, hk]
      by_cases hij : i = j <;> simp [hij]
  simp [SameLabels.Code.«same_labels?», SameLabels.«same_labels?», rubym, strLit, evalStr, dispatch, conv_nest_eq, bindO, allocO, arrLit, Env.lookup_cons]
  simpa [S] using he

end SpinelSem.Specs.SameLabels
