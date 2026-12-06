import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ReverseEachNextSpec
import SpinelSem.RevNextLemmas

/-!
# tests/programs/reverse_each_next_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ReverseEachNextSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`ReverseEachNextSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ReverseEachNextSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ReverseEachNextSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/reverse_each_next_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ReverseEachNextSpec.program =
      { stdout := "[5, 3]\n[9, 7]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- reverse_each_next_spec.rb のメソッド表。 -/
def rnMs : Methods := [ReverseEachNextSpec.«read_after_pop»]

theorem rnMs_free : EnumrFree rnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rnMs_nodef (f : String) (hf : f ∈ ["Array#reverse_each&", "Array#reverse_each"]) : NoDef rnMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- ヒープの番地 `a` だけを書き換え、末尾に `t` を足したヒープでは、ほかの番地 `b` の配列はそのまま。 -/
theorem arrGet_of_heap_eq {h h' t : Heap} {a b : Nat} {xs : List Value} (hb : arrGet h b = some xs) (hab : b ≠ a)
    (hother : ∀ x, x ≠ a → h'[x]? = (h ++ t)[x]?) : arrGet h' b = some xs := by
  have hlt := arrGet_lt hb
  unfold arrGet at hb ⊢
  rw [hother b hab, List.getElem?_append_left hlt]; exact hb

/-- `RevFib` は、Enumerator 以外の配列の番地を書き換えても保たれる。 -/
theorem RevFib.set_arr {h : Heap} {a b q : Nat} {p : Option Nat} (hF : RevFib h a b p) (hq : q ≠ a) (ys : List Value) :
    RevFib (h.set q (.arr ys)) a b p := by
  obtain ⟨fs, hf, rest⟩ := hF
  exact ⟨fs, by rw [fieldsGet_set_ne hq]; exact hf, rest⟩

/-!
### 段階117: 配列の `reverse_each` の Enumerator の `next`

`read_after_pop(xs)` は、`e = xs.reverse_each` の `e.next` で最後の要素を読み、`xs.pop` を2回してから、もう一度 `e.next` を読む。
CRuby の Fiber は、1回目に渡した添字 `L - 1` を持ったまま止まっていて、再開すると長さ `L - 2` を読み直し、新しい終わりの
添字 `L - 3` の要素を渡す（`rev_next` の `revStart (some (L - 1)) (L - 2) = L - 2`）。
-/

/-- **`read_after_pop` の仕様**: 3つ以上の要素の配列 `ys ++ [u, v, w]`（番地 `pa`）について、`read_after_pop` は新しい配列
`[w, u]` を返し、元の配列は `ys ++ [u]` になる。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと（Spinel モードでは
添字が Integer に収まること）。 -/
theorem read_after_pop_call (k pa : Nat) (ys : List Value) (u v w : Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (ys ++ [u, v, w])) (hfuel : ys.length + 3 < c.fuel)
    (hm : c.mode = .cruby ∨ ys.length + 3 < 9223372036854775807) :
    ∃ q st', table rnMs (k + 6) "read_after_pop" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some [w, u] ∧ arrGet st'.heap pa = some (ys ++ [u]) := by
  let T := table rnMs (k + 5)
  have hb : ∃ q S2, denote T ReverseEachNextSpec.«read_after_pop».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" q), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap q = some [w, u] ∧ arrGet S2.heap pa = some (ys ++ [u]) := by
    rw [ReverseEachNextSpec.Code.«read_after_pop_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, hrev, hF0⟩ := arr_reverse_each_fib (ms := rnMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) rnMs_free (rnMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [ReverseEachNextSpec.Code.«read_after_pop», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [hrev]
    simp only [bindO_ok, assign_run]
    let L := ys.length + 3
    let xs : List Value := ys ++ [u, v, w]
    have hxl : xs.length = L := by simp [xs, L]
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    have hEe : List.lookup "e" E1 = some (.ref "Enumerator" n0) := by simp [E1, E0, Env.set]
    simp only [show st.heap.length = n0 from rfl, show E0.set "e" (Value.ref "Enumerator" n0) = E1 from rfl, hEe]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "next") = "Enumerator#next" from rfl]
    have hH1a : arrGet H1 pa = some xs := arrGet_append_list ha _
    have hF0' : RevFib H1 n0 pa none := hF0
    obtain ⟨v1, t1, S1, hn1, hv1, he1, ho1, hfr1, hF1, hl1, hot1⟩ :=
      rev_next (k := k) (q := ys.length + 2) (st := ⟨E1, st.out, H1, st.frames⟩) rnMs_free (rnMs_nodef _ (by simp))
        hF0' hH1a (by simp [revStart, xs]) (by simpa [hxl, L] using hm) (by simpa [hxl, L] using hfuel)
    have hv1' : v1 = w := by simp [xs] at hv1; exact hv1.symm
    subst v1
    have hn1' : T "Enumerator#next" [Value.ref "Enumerator" n0] c ⟨E1, st.out, H1, st.frames⟩ = (.ok w, S1) := hn1
    rw [show st.heap ++ [HeapObj.fields fs] = H1 from rfl, hn1', bindO_ok]
    obtain ⟨SE1, SO1, SH1, SF1⟩ := S1
    simp only at he1 ho1 hfr1 hF1 hl1 hot1
    subst he1 ho1 hfr1
    have hpaS1 : arrGet SH1 pa = some xs := arrGet_of_heap_eq hH1a (by
      intro h; have := arrGet_lt ha; simp [n0] at h; omega) hot1
    have hxs1 : List.lookup "xs" (E1.set "a" w) = some (.ref "Array" pa) := by simp [E1, E0, Env.set, List.lookup]
    have hpalt : pa < SH1.length := arrGet_lt hpaS1
    have hee2 : List.lookup "e" (E1.set "a" w) = some (.ref "Enumerator" n0) := by simp [E1, E0, Env.set, List.lookup]
    simp [hxs1, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, hpaS1, xs, St.setHeap,
      arrGet_set_self hpalt, hee2]
    let H2 : Heap := SH1.set pa (.arr (ys ++ [u]))
    have hn0pa : n0 ≠ pa := by intro h; have := arrGet_lt ha; simp [n0] at h; omega
    have hF2 : RevFib H2 n0 pa (some (ys.length + 2)) := RevFib.set_arr hF1 (Ne.symm hn0pa) _
    have hH2a : arrGet H2 pa = some (ys ++ [u]) := arrGet_set_self hpalt _
    obtain ⟨v2, t2, S2, hn2, hv2, he2, ho2, hfr2, hF3, hl2, hot2⟩ :=
      rev_next (k := k) (q := ys.length) (st := ⟨E1.set "a" w, st.out, H2, st.frames⟩) rnMs_free (rnMs_nodef _ (by simp))
        hF2 hH2a (by simp [revStart]) (hm.imp id (fun h => by simp; omega)) (by simp; omega)
    have hv2' : v2 = u := by simp at hv2; exact hv2.symm
    subst v2
    simp only [show List.set SH1 pa (HeapObj.arr (ys ++ [u])) = H2 from rfl, methodKey,
      show ("Enumerator" ++ "#" ++ "next") = "Enumerator#next" from rfl]
    dsimp only [T]
    rw [hn2]
    simp [allocName, bindO, arrLit, allocO, Env.set, List.lookup, St.setHeap]
    have hpa2 : arrGet S2.heap pa = some (ys ++ [u]) := arrGet_of_heap_eq hH2a (Ne.symm hn0pa) hot2
    refine ⟨_, _, ⟨rfl, rfl⟩, by simpa using ho2, ?_, arrGet_append_list hpa2 _⟩
    simp only at he2
    simp [arrGet, he2, E1, E0, Env.set, List.lookup]
  obtain ⟨q, S2, hb, ho, hq, hpa⟩ := hb
  exact ⟨q, _, table_call (m := ReverseEachNextSpec.«read_after_pop») rfl rfl hb, ho, hq, hpa⟩

end SpinelSem.Specs.ReverseEachNextSpec
