import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TruthyProc
import SpinelSem.SliceEachLemmas
import SpinelSem.Specs.SliceEach

/-!
# tests/programs/truthy_proc.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TruthyProc.Code.<メソッド名>`）と、
それが評価器と一致すること（`TruthyProc.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TruthyProc.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TruthyProc

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/truthy_proc.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TruthyProc.program =
      { stdout := "3\n0\n4\n1\n[[0, 0], [5, 5], [0]]\n[1, 2, 1]\n[[1], [2], [3]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

open SpinelSem.Specs.SliceEach (equalRuns descCutRuns gtVal)

/-!
### 段階67: 真偽値以外を返す Proc（`chunk_while`・`slice_when`）

`count_same_runs` のブロック `a == b && a` は、等しいときは `a`（Integer。`0` も真）、そうでなければ `false` を返す。
`count_desc_cuts` のブロック `b if b < a` は、下がったときは `b`（Integer）、そうでなければ `nil` を返す。
どちらも値は真偽値ではないが、真偽（`Value.truthy`）は段階61 の `a == b`・`b < a` と同じなので、区切りは同じモデル
（`SliceEach.equalRuns`・`SliceEach.descCutRuns`）になる。Proc の値の真偽だけを前提にする `enumr_slice_each_yields_v` を使う。
-/

/-- truthy_proc.rb のメソッド表。 -/
def tpMs : Methods := [TruthyProc.«count_same_runs», TruthyProc.«count_desc_cuts»]

theorem tpMs_free : EnumrFree tpMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem tpMs_nodef (inv : Bool) : NoDef tpMs "Enumerator#each&" ∧ NoDef tpMs (blockName (methodKey "Array" (sliceYName inv))) ∧
    NoDef tpMs (blockName (methodKey "Array" (slicePName inv))) ∧ NoDef tpMs (methodKey "Array" (sliceEName inv)) ∧
    NoDef tpMs procCallName := by
  cases inv <;> refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> with_unfolding_all rfl

/-- **`count_same_runs` の仕様**: どんな Integer の配列 `xs` でも、`xs.chunk_while { |a, b| a == b && a }.each { |_r| n += 1 }` で
数えた区切りの数は、となりが等しいあいだ続く区切り `equalRuns xs` の数（ブロックが `a == b` のときと同じ）。出力は変えない。 -/
theorem count_same_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table tpMs (k + 5) "count_same_runs" [.ref "Array" pa] c st = (.ok (.int (equalRuns xs).length), st') ∧
      st'.out = st.out := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := tpMs_nodef true
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table tpMs (k + 4)) TruthyProc.«count_same_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (equalRuns xs).length), S2) ∧ S2.out = st.out := by
    rw [TruthyProc.Code.«count_same_runs_eq»]
    simp only [TruthyProc.Code.«count_same_runs», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let body : Expr := .andOp (.binop .eq (.var "a") (.var "b")) (.var "a")
    let P0 : Env := procEnv [("n", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("n", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["a", "b"] body P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr true (ms := tpMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      tpMs_free hn3
    simp only [sliceEName, chunkWhileEName, ↓reduceIte] at hd
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM]
    let ys : List Value := xs.map .int
    let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
    have hw : arrGet H S1.heap.length = some [.ref "Array" pa, .ref "Proc" L] := by simp [H, arrGet]
    have ha' : arrGet H pa = some ys := by
      have := arrGet_append_list ha ([HeapObj.proc false ["a", "b"] body P0] ++
        [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    -- Proc の値は真偽値ではない（Integer・false・nil）。その真偽が (fun a b => decide (a = b)) になる
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        ∃ v, table tpMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok v, s) ∧ v.truthy = (fun a b => decide (a = b)) a x := by
      intro a hai x hxi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := hn4
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
      have hh : s.heap[L]? = some (.proc false ["a", "b"] body P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hb : denote (table tpMs k') body c'
          { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) } =
          (.ok (if m = n then Value.int m else Value.bool false),
            { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) }) := by
        by_cases hmn : m = n <;> simp [body, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne,
          binopM_int, binop, binopO, liftE, evalBinOp_eq, hmn, Value.truthy]
      refine ⟨if m = n then Value.int m else Value.bool false, ?_, ?_⟩
      · rw [table_proc_call h1 h2 h3 hh hb]
      · by_cases hmn : m = n <;> simp [hmn, Value.truthy]
    let Y : Blk := yieldBlkO ["_r"] ["_r"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c)
    have hcy := enumr_slice_each_yields_v true (ms := tpMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) hn0 hn1 hn2 hfs hrecv (by simpa [sliceYName] using hmeth) hw ha'
      (by simp [ys]; omega) hcall
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: F0 ∧
      List.lookup "n" E = some (.int (i : Int)) ∧ List.lookup "_r" E = none
    have hruns : (equalRuns xs).length ≤ xs.length := by
      have := sliceRuns_length_le (sliceCut true (fun a b => decide (a = b))) ys; simpa [equalRuns, ys] using this
    obtain ⟨r, s', hrun, -, -, hJn⟩ := hcy Y (St.mk E0 S1.out H (E0 :: F0)) J trivial ⟨[], by simp⟩
      (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, E0, rfl, rfl, rfl⟩ (by
        intro i hi s v ⟨ho, E, hF, hn, hr⟩ _ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by
          have : i < (equalRuns xs).length := hi; omega⟩))
        obtain ⟨E', hy, hn', hr'⟩ := SliceEach.count_blk_step c hF hn hr hfit
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, by simpa using hn', hr'⟩)
    obtain ⟨ho, E, hF, hn, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, hn, equalRuns, ys]
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := TruthyProc.«count_same_runs») rfl rfl hb, ho⟩

/-- **`count_desc_cuts` の仕様**: どんな Integer の配列 `xs` でも、`xs.slice_when { |a, b| b if b < a }.each { |_r| n += 1 }` で
数えた区切りの数は、下がるところで切った区切り `descCutRuns xs` の数（ブロックが `b < a` のときと同じ）。出力は変えない。 -/
theorem count_desc_cuts_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table tpMs (k + 5) "count_desc_cuts" [.ref "Array" pa] c st = (.ok (.int (descCutRuns xs).length), st') ∧
      st'.out = st.out := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := tpMs_nodef false
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table tpMs (k + 4)) TruthyProc.«count_desc_cuts».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (descCutRuns xs).length), S2) ∧ S2.out = st.out := by
    rw [TruthyProc.Code.«count_desc_cuts_eq»]
    simp only [TruthyProc.Code.«count_desc_cuts», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let body : Expr := .ite (.binop .lt (.var "b") (.var "a")) (.var "b") .nil
    let P0 : Env := procEnv [("n", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("n", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["a", "b"] body P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := tpMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      tpMs_free hn3
    simp only [sliceEName, sliceWhenEName, Bool.false_eq_true, ↓reduceIte] at hd
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM]
    let ys : List Value := xs.map .int
    let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
    have hw : arrGet H S1.heap.length = some [.ref "Array" pa, .ref "Proc" L] := by simp [H, arrGet]
    have ha' : arrGet H pa = some ys := by
      have := arrGet_append_list ha ([HeapObj.proc false ["a", "b"] body P0] ++
        [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    -- Proc の値は真偽値ではない（Integer・false・nil）。その真偽が gtVal になる
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        ∃ v, table tpMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok v, s) ∧ v.truthy = gtVal a x := by
      intro a hai x hxi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := hn4
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
      have hh : s.heap[L]? = some (.proc false ["a", "b"] body P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hb : denote (table tpMs k') body c'
          { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) } =
          (.ok (if n < m then Value.int n else Value.nil),
            { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) }) := by
        by_cases hmn : n < m <;> simp [body, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne,
          binopM_int, binop, binopO, liftE, evalBinOp_lt, hmn, Value.truthy]
      refine ⟨if n < m then Value.int n else Value.nil, ?_, ?_⟩
      · rw [table_proc_call h1 h2 h3 hh hb]
      · by_cases hmn : n < m <;> simp [hmn, Value.truthy, gtVal]
    let Y : Blk := yieldBlkO ["_r"] ["_r"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c)
    have hcy := enumr_slice_each_yields_v false (ms := tpMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) hn0 hn1 hn2 hfs hrecv (by simpa [sliceYName] using hmeth) hw ha'
      (by simp [ys]; omega) hcall
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: F0 ∧
      List.lookup "n" E = some (.int (i : Int)) ∧ List.lookup "_r" E = none
    have hruns : (descCutRuns xs).length ≤ xs.length := by
      have := sliceRuns_length_le (sliceCut false gtVal) ys; simpa [descCutRuns, ys] using this
    obtain ⟨r, s', hrun, -, -, hJn⟩ := hcy Y (St.mk E0 S1.out H (E0 :: F0)) J trivial ⟨[], by simp⟩
      (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, E0, rfl, rfl, rfl⟩ (by
        intro i hi s v ⟨ho, E, hF, hn, hr⟩ _ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by
          have : i < (descCutRuns xs).length := hi; omega⟩))
        obtain ⟨E', hy, hn', hr'⟩ := SliceEach.count_blk_step c hF hn hr hfit
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, by simpa using hn', hr'⟩)
    obtain ⟨ho, E, hF, hn, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, hn, descCutRuns, ys]
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := TruthyProc.«count_desc_cuts») rfl rfl hb, ho⟩

end SpinelSem.Specs.TruthyProc
