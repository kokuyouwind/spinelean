import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceEach
import SpinelSem.SliceEachLemmas
import SpinelSem.SliceRunLemmas

/-!
# tests/programs/slice_each.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceEach.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceEach.program =
      { stdout := "4\n0\n6\n0\n4\n1\n[4]\n[3, 3]\n[7]\n[8, 8]\n[4, 6, 7, 16]\n[[1, 2], [9, 10, 11, 12]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階61: ブロックを覚える `chunk_while`・`slice_when` の Enumerator の `each`

`count_equal_runs` は `xs.chunk_while { |a, b| a == b }` の Enumerator を `each` で回して区切りの数を数え、`total_slice_size` は
`xs.slice_when { |a, b| b < a }` の区切りの長さを足す。`%chunk_while_e`・`%slice_when_e` が組の配列と Enumerator を作ること
（`arr_slice_enumr`）と、その Enumerator の `each` が区切りの配列を順に渡すこと（`enumr_slice_each_yields`）を組み合わせる。
ブロックは、`each` を呼ぶときに積んだ呼び出し元の変数（`frames` の先頭）の `n`・`t` を書き換える。
-/

/-- slice_each.rb のメソッド表。 -/
def seMs : Methods := [SliceEach.«count_equal_runs», SliceEach.«total_slice_size», SliceEach.«longest_ascending»]

theorem seMs_free : EnumrFree seMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem seMs_nodef (inv : Bool) : NoDef seMs "Enumerator#each&" ∧ NoDef seMs (blockName (methodKey "Array" (sliceYName inv))) ∧
    NoDef seMs (blockName (methodKey "Array" (slicePName inv))) ∧ NoDef seMs (methodKey "Array" (sliceEName inv)) ∧
    NoDef seMs procCallName := by
  cases inv <;> refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> with_unfolding_all rfl

/-- Integer の値どうしの `b < a`（それ以外は false）。 -/
def gtVal : Value → Value → Bool
  | .int a, .int b => decide (b < a)
  | _, _ => false

/-- **となりが等しいあいだ続く区切り**（`chunk_while { |a, b| a == b }` のモデル）。 -/
def equalRuns (xs : List Int) : List (List Value) := sliceRuns (sliceCut true (fun a b => decide (a = b))) (xs.map .int)

/-- **下がるところで切った区切り**（`slice_when { |a, b| b < a }` のモデル）。 -/
def descCutRuns (xs : List Int) : List (List Value) := sliceRuns (sliceCut false gtVal) (xs.map .int)

/-- 区切りの数のブロック `{ |_r| n += 1 }` の1回: 呼び出し元の変数（`frames` の先頭）の `n` を1つ増やす。 -/
theorem count_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {i : Nat} {v : Value}
    (hF : s.frames = E :: F) (hn : List.lookup "n" E = some (.int i)) (hr : List.lookup "_r" E = none)
    (hfit : Fits c.mode ((i : Int) + 1)) :
    ∃ E', yieldBlkO ["_r"] ["_r"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c) [v] s =
      (.ok (.int ((i : Int) + 1)), { s with frames := E' :: F }) ∧
      List.lookup "n" E' = some (.int ((i : Int) + 1)) ∧ List.lookup "_r" E' = none := by
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let B : Env := E.set "_r" v
  have hnB : List.lookup "n" B = some (.int i) := by
    simp only [B]; rw [lookup_set_ne _ _ (by decide), hn]
  refine ⟨restoreVars E ["_r"] (B.set "n" (.int ((i : Int) + 1))), ?_, ?_, ?_⟩
  · have hnB' : (E.set "_r" v).lookup "n" = .int i := Env.lookup_of_lookup hnB
    rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, RubyM.bind_run, var_run, lit_run h1, bindO_ok,
      binop, binopO, liftE, assign_run, hnB', evalBinOp_add hfit, handleO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]
  · exact restoreVars_lookup_none _ hr _ (.inr (by simp))

/-- **`count_equal_runs` の仕様**: どんな Integer の配列 `xs` でも、`xs.chunk_while { |a, b| a == b }.each { |_r| n += 1 }` で
数えた区切りの数は、となりが等しいあいだ続く区切りのモデル `equalRuns xs` の長さ。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem count_equal_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table seMs (k + 5) "count_equal_runs" [.ref "Array" pa] c st = (.ok (.int (equalRuns xs).length), st') ∧
      st'.out = st.out := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := seMs_nodef true
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table seMs (k + 4)) SliceEach.«count_equal_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (equalRuns xs).length), S2) ∧ S2.out = st.out := by
    rw [SliceEach.Code.«count_equal_runs_eq»]
    simp only [SliceEach.Code.«count_equal_runs», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let body : Expr := .binop .eq (.var "a") (.var "b")
    let P0 : Env := procEnv [("n", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("n", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["a", "b"] body P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr true (ms := seMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      seMs_free hn3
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
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        table seMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok (.bool (decide (a = x))), s) := by
      intro a hai x hxi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := hn4
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
      have hh : s.heap[L]? = some (.proc false ["a", "b"] body P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hb : denote (table seMs k') body c'
          { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) } =
          (.ok (.bool (decide (Value.int m = Value.int n))),
            { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) }) := by
        simp [body, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
          binop, binopO, liftE, evalBinOp_eq]
      rw [table_proc_call h1 h2 h3 hh hb]
    let Y : Blk := yieldBlkO ["_r"] ["_r"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c)
    have hcy := enumr_slice_each_yields true (ms := seMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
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
        obtain ⟨E', hy, hn', hr'⟩ := count_blk_step c hF hn hr hfit
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, by simpa using hn', hr'⟩)
    obtain ⟨ho, E, hF, hn, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, hn, equalRuns, ys]
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceEach.«count_equal_runs») rfl rfl hb, ho⟩

/-- 区切りの長さを足すブロック `{ |r| t += r.size }` の1回: 呼び出し元の変数（`frames` の先頭）の `t` に、渡された配列の長さを足す。 -/
theorem size_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {i : Nat} {q : Nat} {run : List Value}
    (hF : s.frames = E :: F) (ht : List.lookup "t" E = some (.int i)) (hr : List.lookup "r" E = none)
    (hq : arrGet s.heap q = some run) (hfit : Fits c.mode ((i : Int) + run.length)) (call : Callee) :
    ∃ E', yieldBlkO ["r"] ["r"] ((do
        let a ← var "t"
        let b ← dispatch call (← var "r") "size" []
        let r ← binop BinOp.add a b
        assign "t" r : RubyM Value) c) [.ref "Array" q] s =
      (.ok (.int ((i : Int) + run.length)), { s with frames := E' :: F }) ∧
      List.lookup "t" E' = some (.int ((i : Int) + run.length)) ∧ List.lookup "r" E' = none := by
  let B : Env := E.set "r" (.ref "Array" q)
  have htB : List.lookup "t" B = some (.int i) := by
    simp only [B]; rw [lookup_set_ne _ _ (by decide), ht]
  refine ⟨restoreVars E ["r"] (B.set "t" (.int ((i : Int) + run.length))), ?_, ?_, ?_⟩
  · have htB' : (E.set "r" (.ref "Array" q)).lookup "t" = .int i := Env.lookup_of_lookup htB
    rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, RubyM.bind_run, var_run, bindO_ok, Env.lookup_set_self, dispatch_array, arraySendO, hq,
      binop, binopO, liftE, assign_run, htB', evalBinOp_add hfit, handleO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]
  · exact restoreVars_lookup_none _ hr _ (.inr (by simp))

theorem sum_take_succ (L : List (List Value)) (i : Nat) (hi : i < L.length) :
    ((L.take (i + 1)).map List.length).sum = ((L.take i).map List.length).sum + L[i].length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]; simp

theorem sum_take_le (L : List (List Value)) (i : Nat) :
    ((L.take i).map List.length).sum ≤ (L.map List.length).sum := by
  induction L generalizing i with
  | nil => simp
  | cons r L ih => cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih i; omega

/-- **`total_slice_size` の仕様**: どんな Integer の配列 `xs` でも、`xs.slice_when { |a, b| b < a }.each { |r| t += r.size }` で
足した区切りの長さの和は、要素の数 `xs.length`（区切りをつなぐと元に戻る `sliceRuns_flatten` から）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem total_slice_size_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table seMs (k + 5) "total_slice_size" [.ref "Array" pa] c st = (.ok (.int xs.length), st') ∧
      st'.out = st.out := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := seMs_nodef false
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table seMs (k + 4)) SliceEach.«total_slice_size».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int xs.length), S2) ∧ S2.out = st.out := by
    rw [SliceEach.Code.«total_slice_size_eq»]
    simp only [SliceEach.Code.«total_slice_size», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let body : Expr := .binop .lt (.var "b") (.var "a")
    let P0 : Env := procEnv [("t", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("t", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["a", "b"] body P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := seMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      seMs_free hn3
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
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        table seMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok (.bool (gtVal a x)), s) := by
      intro a hai x hxi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := hn4
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
      have hh : s.heap[L]? = some (.proc false ["a", "b"] body P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hb : denote (table seMs k') body c'
          { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) } =
          (.ok (.bool (gtVal (.int m) (.int n))),
            { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) }) := by
        simp [body, gtVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne,
          binopM_int, binop, binopO, liftE, evalBinOp_lt]
      rw [table_proc_call h1 h2 h3 hh hb]
    let Y : Blk := yieldBlkO ["r"] ["r"] ((do
        let a ← var "t"
        let b ← dispatch (table seMs (k + 4)) (← var "r") "size" []
        let r ← binop BinOp.add a b
        assign "t" r : RubyM Value) c)
    have hcy := enumr_slice_each_yields false (ms := seMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) hn0 hn1 hn2 hfs hrecv (by simpa [sliceYName] using hmeth) hw ha'
      (by simp [ys]; omega) hcall
    let runs := descCutRuns xs
    have hsum : (runs.map List.length).sum = xs.length := by
      have := sliceRuns_sum_length (sliceCut false gtVal) ys; simpa [runs, descCutRuns, ys] using this
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: F0 ∧
      List.lookup "t" E = some (.int (((runs.take i).map List.length).sum : Int)) ∧ List.lookup "r" E = none
    obtain ⟨r, s', hrun, -, -, hJn⟩ := hcy Y (St.mk E0 S1.out H (E0 :: F0)) J trivial ⟨[], by simp⟩
      (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, E0, rfl, by simp; rfl, rfl⟩ (by
        intro i hi s v ⟨ho, E, hF, htv, hr⟩ _ ⟨_, q, hvq, hq⟩
        subst hvq
        have hi' : i < runs.length := hi
        have hs1 := sum_take_succ runs i hi'
        have hs2 := sum_take_le runs (i + 1)
        have hfit : Fits c.mode ((((runs.take i).map List.length).sum : Nat) + (runs[i].length : Int)) :=
          fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, ht', hr'⟩ := size_blk_step c hF htv hr hq hfit (table seMs (k + 4))
        refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, ?_, hr'⟩
        rw [ht', hs1]; simp; rfl)
    obtain ⟨ho, E, hF, htv, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    have hall : runs.take (sliceRuns (sliceCut false gtVal) ys).length = runs := List.take_of_length_le (by simp [runs, descCutRuns, ys])
    rw [hall, hsum] at htv
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, htv]
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceEach.«total_slice_size») rfl rfl hb, ho⟩

/-!
### 段階62: 区切りの中身を使う仕様（`longest_ascending`）

`longest_ascending` は `xs.slice_when { |a, b| b <= a }` の区切り（増えていく区切り）を `each` で回し、区切りの長さの最大を
`best = r.size if r.size > best` で求める。まず、返す値が区切りの長さの最大 `maxLen (ascRuns xs)` であることを示し
（`longest_ascending_call`）、次に区切りの中身の性質（`SliceRunLemmas.lean` の `sliceRuns_adj`・`sliceRuns_infix`・`sliceRuns_covers`）から、
それが「`xs` の連続した部分で、狭義に増えていくものの長さの最大」であることを示す（`longest_ascending_spec`）。
-/

/-- Integer の値どうしの `b <= a`（それ以外は false）。 -/
def leVal : Value → Value → Bool
  | .int a, .int b => decide (b ≤ a)
  | _, _ => false

/-- **増えていく区切り**（`slice_when { |a, b| b <= a }` のモデル）。 -/
def ascRuns (xs : List Int) : List (List Value) := sliceRuns (sliceCut false leVal) (xs.map .int)

/-- 最大を求めるブロック `{ |r| best = r.size if r.size > best }` の1回: 呼び出し元の変数（`frames` の先頭）の `best` を、
渡された配列の長さとの大きいほうにする。 -/
theorem max_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {i : Nat} {q : Nat} {run : List Value}
    (hF : s.frames = E :: F) (hb : List.lookup "best" E = some (.int i)) (hr : List.lookup "r" E = none)
    (hq : arrGet s.heap q = some run) (call : Callee) :
    ∃ v E', yieldBlkO ["r"] ["r"] ((do
        if (← binop BinOp.gt (← dispatch call (← var "r") "size" []) (← var "best")).truthy then
          assign "best" (← dispatch call (← var "r") "size" [])
        else
          pure .nil : RubyM Value) c) [.ref "Array" q] s =
      (.ok v, { s with frames := E' :: F }) ∧
      List.lookup "best" E' = some (.int ((max i run.length : Nat) : Int)) ∧ List.lookup "r" E' = none := by
  let B : Env := E.set "r" (.ref "Array" q)
  have hbB : List.lookup "best" B = some (.int i) := by
    simp only [B]; rw [lookup_set_ne _ _ (by decide), hb]
  have hbB' : (E.set "r" (.ref "Array" q)).lookup "best" = .int i := Env.lookup_of_lookup hbB
  by_cases hlt : i < run.length
  · refine ⟨.int run.length, restoreVars E ["r"] (B.set "best" (.int run.length)), ?_, ?_, ?_⟩
    · rw [yieldBlkO_cons hF]
      have hgt : decide ((run.length : Int) > (i : Int)) = true := by simp; omega
      simp [bindParams, yieldArgs_one, RubyM.bind_run, var_run, bindO_ok, Env.lookup_set_self, dispatch_array, arraySendO, hq,
        binop, binopO, liftE, assign_run, hbB', evalBinOp_gt, Value.truthy, hgt, hlt, handleO]
      rfl
    · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]; simp; omega
    · exact restoreVars_lookup_none _ hr _ (.inr (by simp))
  · refine ⟨.nil, restoreVars E ["r"] B, ?_, ?_, ?_⟩
    · rw [yieldBlkO_cons hF]
      have hgt : decide ((run.length : Int) > (i : Int)) = false := by simp; omega
      simp [bindParams, yieldArgs_one, RubyM.bind_run, var_run, bindO_ok, Env.lookup_set_self, dispatch_array, arraySendO, hq,
        binop, binopO, liftE, assign_run, hbB', evalBinOp_gt, Value.truthy, hgt, hlt, handleO, RubyM.pure]
      rfl
    · rw [restoreVars_lookup_notin _ (by decide), hbB]; simp; omega
    · exact restoreVars_lookup_none _ hr _ (.inr (by simp))

/-- **`longest_ascending` の値**: どんな Integer の配列 `xs` でも、`xs.slice_when { |a, b| b <= a }.each { |r| best = r.size if r.size > best }`
で求めた値は、増えていく区切りの長さの最大 `maxLen (ascRuns xs)`。出力は変えない。前提は、要素の数が繰り返しの上限より小さいことだけ
（足し算をしないので、Spinel のモードでも数の範囲の前提はいらない）。 -/
theorem longest_ascending_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table seMs (k + 5) "longest_ascending" [.ref "Array" pa] c st = (.ok (.int (maxLen (ascRuns xs))), st') ∧
      st'.out = st.out := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := seMs_nodef false
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table seMs (k + 4)) SliceEach.«longest_ascending».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (maxLen (ascRuns xs))), S2) ∧ S2.out = st.out := by
    rw [SliceEach.Code.«longest_ascending_eq»]
    simp only [SliceEach.Code.«longest_ascending», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let body : Expr := .binop .le (.var "b") (.var "a")
    let P0 : Env := procEnv [("best", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("best", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["a", "b"] body P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := seMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      seMs_free hn3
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
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        table seMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok (.bool (leVal a x)), s) := by
      intro a hai x hxi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := hn4
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
      have hh : s.heap[L]? = some (.proc false ["a", "b"] body P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hb : denote (table seMs k') body c'
          { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) } =
          (.ok (.bool (leVal (.int m) (.int n))),
            { s with env := bindParams P0 ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] s.heap) }) := by
        simp [body, leVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne,
          binopM_int, binop, binopO, liftE, evalBinOp_le]
      rw [table_proc_call h1 h2 h3 hh hb]
    let Y : Blk := yieldBlkO ["r"] ["r"] ((do
        if (← binop BinOp.gt (← dispatch (table seMs (k + 4)) (← var "r") "size" []) (← var "best")).truthy then
          assign "best" (← dispatch (table seMs (k + 4)) (← var "r") "size" [])
        else
          pure .nil : RubyM Value) c)
    have hcy := enumr_slice_each_yields false (ms := seMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) hn0 hn1 hn2 hfs hrecv (by simpa [sliceYName] using hmeth) hw ha'
      (by simp [ys]; omega) hcall
    let runs := ascRuns xs
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: F0 ∧
      List.lookup "best" E = some (.int (maxLen (runs.take i) : Int)) ∧ List.lookup "r" E = none
    obtain ⟨r, s', hrun, -, -, hJn⟩ := hcy Y (St.mk E0 S1.out H (E0 :: F0)) J trivial ⟨[], by simp⟩
      (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, E0, rfl, by simp [maxLen]; rfl, rfl⟩ (by
        intro i hi s v ⟨ho, E, hF, hbv, hr⟩ _ ⟨_, q, hvq, hq⟩
        subst hvq
        have hi' : i < runs.length := hi
        obtain ⟨v', E', hy, hb', hr'⟩ := max_blk_step c hF hbv hr hq (table seMs (k + 4))
        refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, ?_, hr'⟩
        rw [hb', maxLen_take_succ runs i hi']; rfl)
    obtain ⟨ho, E, hF, hbv, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    have hall : runs.take (sliceRuns (sliceCut false leVal) ys).length = runs := List.take_of_length_le (by simp [runs, ascRuns, ys])
    rw [hall] at hbv
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, hbv]; rfl
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := SliceEach.«longest_ascending») rfl rfl hb, ho⟩

theorem noCut_leVal (a b : Int) : NoCut (sliceCut false leVal) (.int a) (.int b) ↔ a < b := by
  simp [NoCut, sliceCut, leVal]

/-- **`maxLen (ascRuns xs)` の意味**: `xs` の連続した部分で、狭義に増えていくもの（となりどうしが `<`）の長さの最大。
どの狭義に増えていく連続した部分もこれより長くなく、ちょうどこの長さの部分がある。 -/
theorem ascRuns_maxLen_spec (xs : List Int) :
    (∀ l seg m, xs = l ++ seg ++ m → AdjAll (· < ·) seg → seg.length ≤ maxLen (ascRuns xs)) ∧
    (∃ l seg m, xs = l ++ seg ++ m ∧ AdjAll (· < ·) seg ∧ seg.length = maxLen (ascRuns xs)) := by
  refine ⟨?_, ?_⟩
  · intro l seg m hl had
    cases seg with
    | nil => simp
    | cons a seg =>
      have hmap : xs.map Value.int = l.map Value.int ++ (a :: seg).map Value.int ++ m.map Value.int := by rw [hl]; simp
      have had' : AdjAll (NoCut (sliceCut false leVal)) ((a :: seg).map Value.int) :=
        (adjAll_map _ _ _).2 (adjAll_imp (fun x y h => (noCut_leVal x y).2 h) _ had)
      obtain ⟨r, hr, hle⟩ := sliceRuns_covers _ _ _ _ _ hmap (by simp) had'
      have := le_maxLen _ r hr
      simp at hle ⊢; simp only [ascRuns]; omega
  · by_cases hne : ascRuns xs = []
    · exact ⟨[], [], xs, by simp, trivial, by simp [hne, maxLen_nil]⟩
    · obtain ⟨r, hr, hlen⟩ := maxLen_mem _ hne
      obtain ⟨l, m, hlm⟩ := sliceRuns_infix _ _ r hr
      have hadr := sliceRuns_adj _ _ r hr
      obtain ⟨l1, rest, hxs, hl1, hrest⟩ := List.map_eq_append_iff.1 (by rw [List.append_assoc] at hlm; exact hlm)
      obtain ⟨seg, m1, hrest', hseg, hm1⟩ := List.map_eq_append_iff.1 hrest
      subst hseg
      refine ⟨l1, seg, m1, by rw [hxs, hrest']; simp, ?_, by rw [hlen]; simp⟩
      exact adjAll_imp (fun x y h => (noCut_leVal x y).1 h) _ ((adjAll_map _ _ _).1 hadr)

/-- **`longest_ascending` の仕様**: どんな Integer の配列 `xs` でも、`longest_ascending(xs)` は出力を変えずに Integer `n` を返し、
`n` は `xs` の連続した部分で狭義に増えていくものの長さの最大（どの狭義に増えていく連続した部分も `n` より長くなく、長さ `n` の部分がある）。
前提は、要素の数が繰り返しの上限より小さいことだけ。 -/
theorem longest_ascending_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (n : Nat) (st' : St), table seMs (k + 5) "longest_ascending" [.ref "Array" pa] c st = (.ok (.int n), st') ∧
      st'.out = st.out ∧
      (∀ l seg m, xs = l ++ seg ++ m → AdjAll (· < ·) seg → seg.length ≤ n) ∧
      (∃ l seg m, xs = l ++ seg ++ m ∧ AdjAll (· < ·) seg ∧ seg.length = n) := by
  obtain ⟨st', h1, h2⟩ := longest_ascending_call k pa xs c st ha hfuel
  obtain ⟨h3, h4⟩ := ascRuns_maxLen_spec xs
  exact ⟨_, st', h1, h2, h3, h4⟩

/-- `chunk_while` の区切りの中身: `equalRuns xs`（`count_equal_runs` が数える区切り）のどの区切りも、`xs` の連続した部分で、
となりどうしが等しい（`chunk_while` では Proc の値が真のあいだ続く）。 -/
theorem equalRuns_contents (xs : List Int) :
    ∀ r ∈ equalRuns xs, (∃ l m, xs.map Value.int = l ++ r ++ m) ∧ AdjAll (· = ·) r := by
  intro r hr
  refine ⟨sliceRuns_infix _ _ r hr, adjAll_imp (fun a b h => ?_) _ (sliceRuns_adj _ _ r hr)⟩
  simpa [NoCut, sliceCut] using h

end SpinelSem.Specs.SliceEach
