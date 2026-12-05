import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MapWithIndexEach
import SpinelSem.MapWithIndexLemmas

/-!
# tests/programs/map_with_index_each.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MapWithIndexEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`MapWithIndexEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MapWithIndexEach.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MapWithIndexEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/map_with_index_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MapWithIndexEach.program =
      { stdout := "[3, 8, 15]\n[3, 8, 15]\n[3, 8, 15]\n[10, 21, 32]\n[2, 4, 6]\n[5, 7, 9]\n[[\"10:1\", \"11:2\"], 3]\n[]\n[[1, 2], [2, 4]]\n[2, 1]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階105: `xs.map.with_index(1).each { |x, i| x * i }`

`weighted(xs)` は、ブロックなしの `map` と `with_index(1)` で Enumerator を2つ作り（`arr_map_enumr`・`with_index_enumr`）、
外側の Enumerator の `each` にブロックを渡す。`each` は `with_index(1)` の本体を通って `map` にブロックを渡すので、ブロックの値
`x * i` を集めた新しい配列を返す（`arr_map_wi_each`）。
-/

/-- map_with_index_each.rb のメソッド表（`weighted`）。 -/
def mwiMs : Methods := [MapWithIndexEach.«weighted»]

theorem mwiMs_free : EnumrFree mwiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem mwiMs_nodef (f : String) (hf : f ∈ ["Array#map", "Enumerator#with_index", "Enumerator#each&",
    "Enumerator#%with_index_each&"]) : NoDef mwiMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `weighted` の値: `i` 番目の要素に `i + 1` をかけたもの。 -/
def weightedVals (xs : List Int) : List Value := (List.range xs.length).map (fun i => .int (xs.getD i 0 * (1 + (i : Int))))

/-- **`weighted` の仕様**: どんな Integer の配列 `xs` でも、`weighted(xs)` はヒープの末尾に新しい配列
`[xs[0] * 1, xs[1] * 2, ...]` を置いてその番地を返し、出力を変えない。前提は、要素の数が繰り返しの上限より小さく、添字
`1 + i` と積が整数のモードに収まること。 -/
theorem weighted_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (1 + (j : Int)))
    (hmul : ∀ i, i < xs.length → Fits c.mode (xs.getD i 0 * (1 + (i : Int)))) :
    ∃ q st', table mwiMs (k + 7) "weighted" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      arrGet st'.heap q = some (weightedVals xs) ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  let T := table mwiMs (k + 6)
  let E1 : Env := [("xs", Value.ref "Array" pa)]
  let w := st.heap.length
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  obtain ⟨fs1, hmap, hE1⟩ := arr_map_enumr (ms := mwiMs) (k := k + 4) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) mwiMs_free (mwiMs_nodef _ (by simp))
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨fs2, hwi, hE2⟩ := with_index_enumr (ms := mwiMs) (k := k + 4) (b := w) (off := 1) (c := c)
    (st := { env := E1, out := st.out, heap := H1, frames := st.frames }) mwiMs_free (mwiMs_nodef _ (by simp))
  let H2 : Heap := H1 ++ [.fields fs2]
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  obtain ⟨g2, hg2, hr2, hm2, ha2, -⟩ := hE2
  have hH1 : H1.length = w + 1 := by simp [H1, w]
  have hg1' : fieldsGet H2 w = some g1 := fieldsGet_append_list hg1 _
  have ha2' : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
  let S2 : St := { env := E1, out := st.out, heap := H2, frames := st.frames }
  let Y : Blk := yieldBlkO ["x", "i"] ["x", "i"] (denote T (.binop .mul (.var "x") (.var "i")) c)
  let J : Nat → St → Prop := fun _ s => s.frames = E1 :: st.frames ∧ s.out = st.out
  obtain ⟨sF, hrun, -, -, hJF, hoF⟩ := arr_map_wi_each (k := k) (h := H2) (ys := ys) (o := 1) (G := fun i => .int (xs.getD i 0 * (1 + (i : Int))))
    mwiMs_free (mwiMs_nodef _ (by simp)) (mwiMs_nodef _ (by simp))
    (by rw [hH1] at hg2; exact hg2) hr2 hm2 ha2 hg1' hr1 hm1 ha2' (by simpa [ys] using hfuel) (by simpa [ys] using hfit)
    Y { S2 with frames := E1 :: st.frames } J ⟨[], by simp [S2]⟩ (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, rfl⟩ (by
      intro i hi s ⟨hF, ho⟩ _
      have hi' : i < xs.length := by simpa [ys] using hi
      have hyi : ys[i] = .int (xs.getD i 0) := by
        simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      refine ⟨{ s with frames := E1 :: st.frames }, ?_, rfl, ⟨[], by simp⟩, rfl, ho⟩
      have hm' : Fits c.mode (xs[i]?.getD 0 * (1 + (i : Int))) := by
        simpa [List.getD_eq_getElem?_getD] using hmul i hi'
      simp only [Y]
      rw [yieldBlkO_cons hF, hyi]
      simp [bindParams, yieldArgs, denote, rubym, var, binop, binopO, evalBinOp_mul hm', liftE,
        restoreVars, Env.set, E1, List.lookup, List.filter])
  have hcb := callBlockO_ok (st := S2) hrun hJF
  have hb : denote T MapWithIndexEach.«weighted».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.ref "Array" sF.heap.length),
        { env := E1, out := sF.out, heap := sF.heap ++ [.arr (weightedVals xs)], frames := st.frames }) := by
    rw [MapWithIndexEach.Code.«weighted_eq»]
    have hz : (["xs"].zip [Value.ref "Array" pa]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [MapWithIndexEach.Code.«weighted», RubyM.bind_run, var_run, bindO_ok]
    rw [hz, hx1]
    erw [hmap]
    simp only [bindO_ok, lit_run h1]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    have hv : weightedVals xs = (List.range ys.length).map (fun i => Value.int (xs.getD i 0 * (1 + (i : Int)))) := by
      simp [weightedVals, ys]
    rw [hv]
    rw [← hH1] at hcb
    exact hcb
  refine ⟨sF.heap.length, _, table_call (m := MapWithIndexEach.«weighted») rfl rfl hb, ?_, by simpa using hoF⟩
  simp [arrGet]

end SpinelSem.Specs.MapWithIndexEach
