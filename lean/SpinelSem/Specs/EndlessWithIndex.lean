import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessWithIndex
import SpinelSem.EndlessWithIndexLemmas
import SpinelSem.FloatEndlessStepLemmas
import SpinelSem.FloatStepLimitLemmas

/-!
# tests/programs/endless_with_index.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessWithIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessWithIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessWithIndex.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessWithIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_with_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessWithIndex.program =
      { stdout := "5\n100\n-4\n5\n3\n1\n-5\n[]\n[[5, 0], [10, 1], [15, 2], [[5, 0], [10, 1]]]\n3.5\n1.0\n0.75\n-0.25\n3.5\n-2.5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 終わりのない `step` の `with_index(off)`

`index_over_from(a, s, lim, off)` は `a.step(nil, s).with_index(off) { |v, i| if v > lim then break i end }`。
`first_index_over`（`each_with_index`）の添字を `off` から数える形（`EndlessWithIndexLemmas.lean` の `enumr_aseq_inf_with_index`）。
-/

/-- endless_with_index.rb のメソッド表。 -/
def ewMs : Methods :=
  [EndlessWithIndex.«index_over_from», EndlessWithIndex.«index_over_each», EndlessWithIndex.«kth_value»,
   EndlessWithIndex.«first_none», EndlessWithIndex.«first_pairs», EndlessWithIndex.«float_over»,
   EndlessWithIndex.«float_under», EndlessWithIndex.«int_float_over»]

theorem ewMs_free : EnumrFree ewMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ewMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Enumerator#%each_pack&", "Array#%aseq_y&",
    "Enumerator#with_index&", "Enumerator#with_index", "Enumerator#each&", "Enumerator#%with_index_each&",
    "Enumerator#first", "Enumerator#each_with_index"]) : NoDef ewMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `|v, i|` のブロック `if v > lim then break i end` の1回（添字は Integer の `j`）: `v` が `lim` を越えれば `break j`
（`brkOut`。`frames` の残りの長さ）、越えなければ nil。ブロックの中の変数 `v`・`i` は戻し、ほかのローカル変数は変えない。 -/
theorem over_blk_step (c : Ctx) {x : St} {E : Env} {F : List Env} {n l j : Int}
    (hF : x.frames = E :: F) (hv : List.lookup "v" E = none) (hi : List.lookup "i" E = none)
    (hl : List.lookup "lim" E = some (.int l)) :
    ∃ E', List.lookup "v" E' = none ∧ List.lookup "i" E' = none ∧ List.lookup "lim" E' = some (.int l) ∧
      yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .gt (← var "v") (← var "lim")).truthy then breakM (← var "i") else pure .nil : RubyM Value) c)
        [.int n, .int j] x =
        if n > l then (.error (.brkOut F.length (.int j)), { x with frames := E' :: F })
        else (.ok .nil, { x with frames := E' :: F }) := by
  have hl' : List.lookup "lim" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int l) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hl
  refine ⟨restoreVars E ["v", "i"] ((E.set "v" (.int n)).set "i" (.int j)),
    restoreVars_lookup_none _ hv _ (.inr (by simp)), restoreVars_lookup_none _ hi _ (.inr (by simp)), ?_, ?_⟩
  · rw [restoreVars_lookup_notin _ (by simp)]; exact hl'
  · rw [yieldBlkO_cons hF]
    have hvv : List.lookup "v" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int n) := by
      rw [lookup_set_ne _ _ (by decide), lookup_set_self]
    have hii : List.lookup "i" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int j) := lookup_set_self _ _ _
    simp [bindParams, yieldArgs, RubyM.bind_run, var_run, Env.lookup_of_lookup hvv, Env.lookup_of_lookup hl',
      binop_run, evalBinOp_gt, liftE, Value.truthy]
    by_cases h : l < n <;> simp [h, handleO, retToO, excO, RubyM.bind_run, var_run, Env.lookup_of_lookup hii, breakM_run]

/-- **`index_over_from` の呼び出しの仕様**: `s ≠ 0` のとき、`index_over_from(a, s, lim, off)` は、`a + i * s` がはじめて `lim` を
越える添字 `K` に `off` を足したものを返す（`a, a + s, ..., a + (K - 1) * s` は `lim` 以下）。出力は変えず、呼び出す前からある
ヒープのオブジェクトも変えない。値が Fixnum の範囲に収まり、`K` が繰り返しの上限より小さく、添字 `off + j`（`j ≤ K`）が
整数のモードに収まること。 -/
theorem index_over_from_call (k : Nat) (a s lim off : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true)
    (hK : a + K * s > lim) (hpre : ∀ i < K, a + i * s ≤ lim)
    (hfuel : K < c.fuel) (hfit : ∀ j : Nat, j ≤ K → Fits c.mode (off + j)) :
    ∃ st', table ewMs (k + 6) "index_over_from" [.int a, .int s, .int lim, .int off] c st = (.ok (.int (off + K)), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ewMs (k + 5)) EndlessWithIndex.«index_over_from».body c
      { st with env := ["a", "s", "lim", "off"].zip [Value.int a, Value.int s, Value.int lim, Value.int off] } =
        (.ok (.int (off + K)), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessWithIndex.Code.«index_over_from_eq»]
    simp -implicitDefEqProofs only [EndlessWithIndex.Code.«index_over_from», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim), ("off", Value.int off)] })
      ewMs_free (ewMs_nodef _ (by simp)) hs
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim), ("off", Value.int off)]
    let F0 := st.frames
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    have hidx := enumr_aseq_inf_with_index (k := k) (N := K) (o := off) (st := St.mk E0 st.out H (E0 :: F0)) ewMs_free
      (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) hf hrecv hmeth hw hs hfa hfs hfix hfuel hfit
      (yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .gt (← var "v") (← var "lim")).truthy then breakM (← var "i") else pure .nil : RubyM Value) c))
      (fun i x => x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "v" E = none ∧ List.lookup "i" E = none ∧
        List.lookup "lim" E = some (.int lim))
      (fun d v x => d = F0.length ∧ v = .int (off + K) ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, E0, F0, rfl, rfl, rfl, rfl⟩
      (by
        intro i hi x ⟨ho, E, F, hF, hEv, hEi, hEl⟩ hfl _
        have hFl : F.length = F0.length := by simp [hF, F0] at hfl; omega
        obtain ⟨E', hv', hi', hl', hy⟩ := over_blk_step (n := a + i * s) (j := off + i) c hF hEv hEi hEl
        by_cases hik : i < K
        · left
          have hp : ¬ (a + i * s > lim) := by have := hpre i hik; omega
          simp -implicitDefEqProofs only [hp, ↓reduceIte] at hy
          exact ⟨hik, _, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ho, E', F, rfl, hv', hi', hl'⟩
        · right
          have hiK : i = K := by omega
          subst hiK
          simp -implicitDefEqProofs only [hK, ↓reduceIte] at hy
          exact ⟨_, _, _, hy, by simp [hFl, F0], ⟨[], by simp⟩, fun _ => ⟨hFl, rfl, ho, E', F, rfl⟩⟩)
    obtain ⟨d, v, s', hrun, -, hu, rfl, rfl, ho, E, F, hF⟩ := hidx
    have hcb := callBlockO_brkOut (st := St.mk E0 st.out H F0) hrun hF
    simp -implicitDefEqProofs only [show ("Enumerator#" ++ "with_index") = "Enumerator#with_index" from rfl]
    refine ⟨_, hcb, ho, ?_⟩
    obtain ⟨t, ht⟩ := hu
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    rw [ht]
    exact h1.trans (HeapUpd.append _ _ _)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessWithIndex.«index_over_from») rfl rfl hb, ho, hu⟩

/-!
### `with_index(off)` の Enumerator の `each`

`index_over_each(a, s, lim, off)` は、ブロックなしの `a.step(nil, s).with_index(off)` が返す Enumerator を `e` に入れ、
`e.each { |v, i| if v > lim then break i end }` を返す。意味論に足した `%with_index_each`（`enumr_aseq_inf_wi_each`）。
-/

/-- **`index_over_each` の呼び出しの仕様**: `index_over_from` と同じ値 `off + K` を返す（`with_index(off)` の Enumerator の `each` は、
覚えた ArithmeticSequence の `with_index(off) { ... }` と同じ）。 -/
theorem index_over_each_call (k : Nat) (a s lim off : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true)
    (hK : a + K * s > lim) (hpre : ∀ i < K, a + i * s ≤ lim)
    (hfuel : K < c.fuel) (hfit : ∀ j : Nat, j ≤ K → Fits c.mode (off + j)) :
    ∃ st', table ewMs (k + 7) "index_over_each" [.int a, .int s, .int lim, .int off] c st = (.ok (.int (off + K)), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ewMs (k + 6)) EndlessWithIndex.«index_over_each».body c
      { st with env := ["a", "s", "lim", "off"].zip [Value.int a, Value.int s, Value.int lim, Value.int off] } =
        (.ok (.int (off + K)), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessWithIndex.Code.«index_over_each_eq»]
    simp -implicitDefEqProofs only [EndlessWithIndex.Code.«index_over_each», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 4) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim), ("off", Value.int off)] })
      ewMs_free (ewMs_nodef _ (by simp)) hs
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fsb, hfb, hrecvb, hmethb, -⟩ := hes
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim), ("off", Value.int off)]
    obtain ⟨fsa, hd2, fsa', hfa', hra, hma, hga, -⟩ := with_index_enumr (k := k + 4) (b := st.heap.length + 1) (off := off)
      (c := c) (st := St.mk E0 st.out H st.frames) ewMs_free (ewMs_nodef _ (by simp))
    simp -implicitDefEqProofs only [List.lookup, show ("off" == "a") = false from rfl, show ("off" == "s") = false from rfl,
      show ("off" == "lim") = false from rfl, show ("off" == "off") = true from rfl]
    erw [hd2]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" H.length)
    let H' := H ++ [HeapObj.fields fsa]
    let F0 := st.frames
    have he : List.lookup "e" E1 = some (Value.ref "Enumerator" H.length) := lookup_set_self _ _ _
    simp -implicitDefEqProofs only [lookup_set_self]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    have hw : arrGet H' st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by
      simp [H', H, arrGet]
    have hfb' : fieldsGet H' (st.heap.length + 1) = some fsb := fieldsGet_append_list hfb _
    have hlv : List.lookup "v" E1 = none := by simp [E1, E0, Env.set, List.lookup]
    have hli : List.lookup "i" E1 = none := by simp [E1, E0, Env.set, List.lookup]
    have hll : List.lookup "lim" E1 = some (.int lim) := by simp [E1, E0, Env.set, List.lookup]
    have hidx := enumr_aseq_inf_wi_each (k := k) (N := K) (o := off) (st := St.mk E1 st.out H' (E1 :: F0)) ewMs_free
      (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) hfa' hra hma hga hfb' hrecvb hmethb hw hs
      hfa hfs hfix hfuel hfit
      (yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .gt (← var "v") (← var "lim")).truthy then breakM (← var "i") else pure .nil : RubyM Value) c))
      (fun i x => x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "v" E = none ∧ List.lookup "i" E = none ∧
        List.lookup "lim" E = some (.int lim))
      (fun d v x => d = F0.length ∧ v = .int (off + K) ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, E1, F0, rfl, hlv, hli, hll⟩
      (by
        intro i hi x ⟨ho, E, F, hF, hEv, hEi, hEl⟩ hfl _
        have hFl : F.length = F0.length := by simp [hF, F0] at hfl; omega
        obtain ⟨E', hv', hi', hl', hy⟩ := over_blk_step (n := a + i * s) (j := off + i) c hF hEv hEi hEl
        by_cases hik : i < K
        · left
          have hp : ¬ (a + i * s > lim) := by have := hpre i hik; omega
          simp -implicitDefEqProofs only [hp, ↓reduceIte] at hy
          exact ⟨hik, _, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ho, E', F, rfl, hv', hi', hl'⟩
        · right
          have hiK : i = K := by omega
          subst hiK
          simp -implicitDefEqProofs only [hK, ↓reduceIte] at hy
          exact ⟨_, _, _, hy, by simp [hFl, F0], ⟨[], by simp⟩, fun _ => ⟨hFl, rfl, ho, E', F, rfl⟩⟩)
    obtain ⟨d, v, s', hrun, -, hu, rfl, rfl, ho, E, F, hF⟩ := hidx
    have hcb := callBlockO_brkOut (st := St.mk E1 st.out H' F0) hrun hF
    simp -implicitDefEqProofs only [show ("Enumerator#" ++ "each") = "Enumerator#each" from rfl]
    refine ⟨_, hcb, ho, ?_⟩
    obtain ⟨t, ht⟩ := hu
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs, HeapObj.fields fsa]
    have h1' : HeapUpd (fun j => st.heap.length ≤ j) st.heap H' := by simpa [H', H] using h1
    rw [ht]
    exact h1'.trans (HeapUpd.append _ _ _)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessWithIndex.«index_over_each») rfl rfl hb, ho, hu⟩

/-!
### `kth_value` — ブロックなしの `each_with_index` の Enumerator の `each`

`kth_value(a, s, k)` は `a.step(nil, s).each_with_index.each { |v, i| if i == k then break v end }`。ブロックなしの
`each_with_index` は、覚えた ArithmeticSequence の `with_index` を添字 0 で覚えた Enumerator を作り（`each_with_index_enumr`）、
その `each` は`%with_index_each` に渡る（`enumr_aseq_inf_wi_each`）。
-/

/-- `|v, i|` のブロック `if i == k then break v end` の1回（値は Integer の `n`、添字は `j`）: `j` が `k` なら `break n`
（`brkOut`。`frames` の残りの長さ）、そうでなければ nil。ブロックの中の変数 `v`・`i` は戻し、ほかのローカル変数は変えない。 -/
theorem kth_blk_step (c : Ctx) {x : St} {E : Env} {F : List Env} {n l j : Int}
    (hF : x.frames = E :: F) (hv : List.lookup "v" E = none) (hi : List.lookup "i" E = none)
    (hl : List.lookup "k" E = some (.int l)) :
    ∃ E', List.lookup "v" E' = none ∧ List.lookup "i" E' = none ∧ List.lookup "k" E' = some (.int l) ∧
      yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .eq (← var "i") (← var "k")).truthy then breakM (← var "v") else pure .nil : RubyM Value) c)
        [.int n, .int j] x =
        if j = l then (.error (.brkOut F.length (.int n)), { x with frames := E' :: F })
        else (.ok .nil, { x with frames := E' :: F }) := by
  have hl' : List.lookup "k" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int l) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hl
  refine ⟨restoreVars E ["v", "i"] ((E.set "v" (.int n)).set "i" (.int j)),
    restoreVars_lookup_none _ hv _ (.inr (by simp)), restoreVars_lookup_none _ hi _ (.inr (by simp)), ?_, ?_⟩
  · rw [restoreVars_lookup_notin _ (by simp)]; exact hl'
  · rw [yieldBlkO_cons hF]
    have hvv : List.lookup "v" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int n) := by
      rw [lookup_set_ne _ _ (by decide), lookup_set_self]
    have hii : List.lookup "i" ((E.set "v" (.int n)).set "i" (.int j)) = some (.int j) := lookup_set_self _ _ _
    simp [bindParams, yieldArgs, RubyM.bind_run, var_run, Env.lookup_of_lookup hii, Env.lookup_of_lookup hl',
      binop_run, evalBinOp_eq, liftE, Value.truthy]
    by_cases h : j = l
    · subst h
      simp [handleO, retToO, excO, RubyM.bind_run, var_run, Env.lookup_of_lookup hvv, breakM_run]
    · simp [h, handleO, retToO, excO]

/-- **`kth_value` の呼び出しの仕様**: `s ≠ 0` のとき、`kth_value(a, s, K)`（`K` は 0 以上）は、列 `a, a + s, a + 2s, ...` の
`K` 番目の値 `a + K * s` を返す。出力は変えず、呼び出す前からあるヒープのオブジェクトも変えない。値が Fixnum の範囲に収まり、
`K` が繰り返しの上限より小さく、添字 `j`（`j ≤ K`）が整数のモードに収まること。 -/
theorem kth_value_call (k : Nat) (a s : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true)
    (hfuel : K < c.fuel) (hfit : ∀ j : Nat, j ≤ K → Fits c.mode j) :
    ∃ st', table ewMs (k + 7) "kth_value" [.int a, .int s, .int K] c st = (.ok (.int (a + K * s)), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ewMs (k + 6)) EndlessWithIndex.«kth_value».body c
      { st with env := ["a", "s", "k"].zip [Value.int a, Value.int s, Value.int K] } =
        (.ok (.int (a + K * s)), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessWithIndex.Code.«kth_value_eq»]
    simp -implicitDefEqProofs only [EndlessWithIndex.Code.«kth_value», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 4) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s), ("k", Value.int K)] })
      ewMs_free (ewMs_nodef _ (by simp)) hs
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok]
    obtain ⟨fsb, hfb, hrecvb, hmethb, -⟩ := hes
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("s", Value.int s), ("k", Value.int K)]
    obtain ⟨fsa, hd2, fsa', hfa', hra, hma, hga, -⟩ := each_with_index_enumr (k := k + 4) (b := st.heap.length + 1)
      (c := c) (st := St.mk E0 st.out H st.frames) ewMs_free (ewMs_nodef _ (by simp))
    erw [hd2]
    simp -implicitDefEqProofs only [bindO_ok]
    let H' := H ++ [HeapObj.fields fsa]
    let F0 := st.frames
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    have hw : arrGet H' st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by
      simp [H', H, arrGet]
    have hfb' : fieldsGet H' (st.heap.length + 1) = some fsb := fieldsGet_append_list hfb _
    have hidx := enumr_aseq_inf_wi_each (k := k) (N := K) (o := 0) (st := St.mk E0 st.out H' (E0 :: F0)) ewMs_free
      (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) (ewMs_nodef _ (by simp)) hfa' hra hma hga hfb' hrecvb hmethb hw hs
      hfa hfs hfix hfuel (fun j hj => by simpa using hfit j hj)
      (yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .eq (← var "i") (← var "k")).truthy then breakM (← var "v") else pure .nil : RubyM Value) c))
      (fun i x => x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "v" E = none ∧ List.lookup "i" E = none ∧
        List.lookup "k" E = some (.int K))
      (fun d v x => d = F0.length ∧ v = .int (a + K * s) ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, E0, F0, rfl, rfl, rfl, rfl⟩
      (by
        intro i hi x ⟨ho, E, F, hF, hEv, hEi, hEl⟩ hfl _
        have hFl : F.length = F0.length := by simp [hF, F0] at hfl; omega
        obtain ⟨E', hv', hi', hl', hy⟩ := kth_blk_step (n := a + i * s) (j := 0 + i) c hF hEv hEi hEl
        by_cases hik : i < K
        · left
          have hp : ¬ ((0 : Int) + i = K) := by omega
          simp -implicitDefEqProofs only [hp, ↓reduceIte] at hy
          exact ⟨hik, _, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ho, E', F, rfl, hv', hi', hl'⟩
        · right
          have hiK : i = K := by omega
          subst hiK
          have hc : ((0 : Int) + (i : Int) = (i : Int)) = True := eq_true (by omega)
          simp -implicitDefEqProofs only [hc, ↓reduceIte] at hy
          exact ⟨_, _, _, hy, by simp [hFl, F0], ⟨[], by simp⟩, fun _ => ⟨hFl, rfl, ho, E', F, rfl⟩⟩)
    obtain ⟨d, v, s', hrun, -, hu, rfl, rfl, ho, E, F, hF⟩ := hidx
    have hcb := callBlockO_brkOut (st := St.mk E0 st.out H' F0) hrun hF
    simp -implicitDefEqProofs only [show ("Enumerator#" ++ "each") = "Enumerator#each" from rfl]
    refine ⟨_, hcb, ho, ?_⟩
    obtain ⟨t, ht⟩ := hu
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs, HeapObj.fields fsa]
    have h1' : HeapUpd (fun j => st.heap.length ≤ j) st.heap H' := by simpa [H', H] using h1
    rw [ht]
    exact h1'.trans (HeapUpd.append _ _ _)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessWithIndex.«kth_value») rfl rfl hb, ho, hu⟩

/-!
### `first_none` — 終わりのない列の `first(0)`

`a.step(nil, s).first(0)` は `%each_pack` を呼ばずに新しい空の配列を返す（`enumr_first_zero`）。
-/

/-- **`first_none` の呼び出しの仕様**（`s ≠ 0`）: `first_none(a, s)` は新しい空の配列を返す（ヒープの末尾に、終わりのない
ArithmeticSequence の内部の配列と Enumerator と、空の配列を置く）。出力と、呼び出す前からあるヒープは変えない。どちらのモードでも同じ。 -/
theorem first_none_call (k : Nat) (a s : Int) (c : Ctx) (st : St) (hs : s ≠ 0) :
    ∃ fs, table ewMs (k + 6) "first_none" [.int a, .int s] c st =
      (.ok (.ref "Array" (st.heap.length + 2)),
        { st with heap := st.heap ++ [.arr [.int a, .int a, .nil, .int s, .bool false], .fields fs, .arr []] }) := by
  have hb : ∃ fs, denote (table ewMs (k + 5)) EndlessWithIndex.«first_none».body c
      { st with env := ["a", "s"].zip [Value.int a, Value.int s] } =
        (.ok (.ref "Array" (st.heap.length + 2)),
          { st with env := ["a", "s"].zip [Value.int a, Value.int s],
                    heap := st.heap ++ [.arr [.int a, .int a, .nil, .int s, .bool false], .fields fs, .arr []] }) := by
    rw [EndlessWithIndex.Code.«first_none_eq»]
    simp -implicitDefEqProofs only [EndlessWithIndex.Code.«first_none», RubyM.bind_run, var_run, bindO_ok]
    simp -implicitDefEqProofs only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s)] }) ewMs_free (ewMs_nodef _ (by simp)) hs
    rw [hd]
    simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
    obtain ⟨fs', hf, -, hmeth, -⟩ := hes
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [methodKey, show ("Enumerator" ++ "#" ++ "first") = "Enumerator#first" from rfl]
    refine ⟨fs, ?_⟩
    rw [enumr_first_zero (k := k) (.inl rfl) (ewMs_nodef _ (by simp)) hf hmeth]
    simp
  obtain ⟨fs, hb⟩ := hb
  exact ⟨fs, table_call (m := EndlessWithIndex.«first_none») rfl rfl hb⟩

/-!
### `float_over`・`float_under` — Float の終わりのない `step`

`1.0.step(nil, 0.5) { |x| if x > lim then break x end }` は、`i * 0.5 + 1.0`（`fstepInfVal`）のうち、はじめて `lim` を越える値を返す
（`float_step_inf_breaks`）。`float_under` は幅が負（`2.0.step(nil, -0.25)`、終わりは負の無限大）。比べるのは IEEE の `<`。
添字 `i` を倍精度にした値が無限大より小さいこと（`hidx`）は前提にする（`FloatEndlessStepLemmas.lean` の冒頭）。
-/

/-- `float_over` の始まり `1.0` と幅 `0.5`。 -/
def fOne : Float.Model := floatLit 10 (-1)
def fHalf : Float.Model := floatLit 5 (-1)

/-- **`float_over` の呼び出しの仕様**: `1.0, 1.5, 2.0, ...`（`fstepInfVal fOne fHalf i`）のうち、`K` 番目がはじめて `lim` を越える
（IEEE の比較で）なら、`float_over(lim)` はその値を返し、状態を変えない。`K` が繰り返しの上限より小さいこと。 -/
theorem float_over_call (ms : Methods) (hf : ms.find? "float_over" = some EndlessWithIndex.«float_over») (lim : Float.Model)
    (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt lim (fstepInfVal fOne fHalf i) = false)
    (hK : Float.Model.lt lim (fstepInfVal fOne fHalf K) = true)
    (hidx : ∀ i ≤ K, Float.Model.lt (intToFloat i) Float.Model.inf = true) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_over" [.float lim] c st = (.ok (.float (fstepInfVal fOne fHalf K)), st) := by
  let E : Env := [("lim", .float lim)]
  refine table_call_pure' (m := EndlessWithIndex.«float_over») hf rfl ?_
  rw [EndlessWithIndex.Code.«float_over_eq»]
  have hp : EndlessWithIndex.«float_over».params = ["lim"] := rfl
  simp -implicitDefEqProofs only [EndlessWithIndex.Code.«float_over», RubyM.bind_run, hp, List.zip_cons_cons, List.zip_nil_left]
  simp -implicitDefEqProofs only [floatLitM, pure, bindO]
  let S : St := { env := E, out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["x"] ["x"] (do
            let __do_lift ← var "x"
            let __do_lift_1 ← var "lim"
            let __do_lift ← binop BinOp.gt __do_lift __do_lift_1
            if __do_lift.truthy = true then do
                let __do_lift ← var "x"
                breakM __do_lift
              else pure Value.nil)).run ws c s'
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', blk [.float (fstepInfVal fOne fHalf i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', blk [.float (fstepInfVal fOne fHalf i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal fOne fHalf K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordGt_cmpFloat, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordGt_cmpFloat, hK, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := float_step_inf_breaks (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S)
    (a := fOne) (u := fHalf) (s := .float fHalf)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal fOne fHalf K) ∧ s''.out = st.out ∧ s''.heap = st.heap)
    K rfl (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)) (by decide +kernel) hidx hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-- `float_under` の始まり `2.0` と幅 `-0.25`。 -/
def fTwo : Float.Model := floatLit 20 (-1)
def fQuarterNeg : Float.Model := -floatLit 25 (-2)

/-- **`float_under` の呼び出しの仕様**: `2.0, 1.75, 1.5, ...`（`fstepInfVal fTwo fQuarterNeg i`）のうち、`K` 番目がはじめて `lim` を
下回る（IEEE の比較で）なら、`float_under(lim)` はその値を返し、状態を変えない。`K` が繰り返しの上限より小さいこと。 -/
theorem float_under_call (ms : Methods) (hf : ms.find? "float_under" = some EndlessWithIndex.«float_under») (lim : Float.Model)
    (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt (fstepInfVal fTwo fQuarterNeg i) lim = false)
    (hK : Float.Model.lt (fstepInfVal fTwo fQuarterNeg K) lim = true)
    (hidx : ∀ i ≤ K, Float.Model.lt (intToFloat i) Float.Model.inf = true) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_under" [.float lim] c st = (.ok (.float (fstepInfVal fTwo fQuarterNeg K)), st) := by
  let E : Env := [("lim", .float lim)]
  refine table_call_pure' (m := EndlessWithIndex.«float_under») hf rfl ?_
  rw [EndlessWithIndex.Code.«float_under_eq»]
  have hp : EndlessWithIndex.«float_under».params = ["lim"] := rfl
  simp -implicitDefEqProofs only [EndlessWithIndex.Code.«float_under», RubyM.bind_run, hp, List.zip_cons_cons, List.zip_nil_left]
  simp -implicitDefEqProofs only [floatLitM, pure, bindO]
  let S : St := { env := E, out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["x"] ["x"] (do
            let __do_lift ← var "x"
            let __do_lift_1 ← var "lim"
            let __do_lift ← binop BinOp.lt __do_lift __do_lift_1
            if __do_lift.truthy = true then do
                let __do_lift ← var "x"
                breakM __do_lift
              else pure Value.nil)).run ws c s'
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', blk [.float (fstepInfVal fTwo fQuarterNeg i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', blk [.float (fstepInfVal fTwo fQuarterNeg i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal fTwo fQuarterNeg K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordLt_cmpFloat, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordLt_cmpFloat, hK, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := float_step_inf_breaks (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S)
    (a := fTwo) (u := fQuarterNeg) (s := .float fQuarterNeg)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal fTwo fQuarterNeg K) ∧ s''.out = st.out ∧ s''.heap = st.heap)
    K rfl (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) hidx hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-!
### 前提 `hidx` を外した `float_over`・`float_under` と、Integer の受け手の `int_float_over`

整数 `i < 2^1024 - 2^970` を倍精度にした値が無限大より小さいこと（`intToFloat_lt_inf_iff`）を示したので、`hidx` を
`K < 2^1024 - 2^970` に置き換えられる（`*_lim`。`K < 2^970` の旧形は系）。`int_float_over(a, lim)` は `a.step(nil, 0.5) { |x| if x > lim then break x end }`（受け手は Integer）。
-/

/-- **`float_over` の呼び出しの仕様（前提 `hidx` を外した形）**: `K < 2^1024 - 2^970`（`floatIntLimit`）なら `float_over_call` の
`hidx` が成り立つ（`intToFloat_lt_inf_iff`）。 -/
theorem float_over_call_lim (ms : Methods) (hf : ms.find? "float_over" = some EndlessWithIndex.«float_over»)
    (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt lim (fstepInfVal fOne fHalf i) = false)
    (hK : Float.Model.lt lim (fstepInfVal fOne fHalf K) = true) (hK2 : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_over" [.float lim] c st = (.ok (.float (fstepInfVal fOne fHalf K)), st) :=
  float_over_call ms hf lim K k c st hpre hK (fun i hi => intToFloat_lt_inf_iff.2 (by omega)) hfuel

/-- **`float_over` の呼び出しの仕様（`K < 2^970` の形）**: `float_over_call_lim` の系。 -/
theorem float_over_call_fin (ms : Methods) (hf : ms.find? "float_over" = some EndlessWithIndex.«float_over»)
    (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt lim (fstepInfVal fOne fHalf i) = false)
    (hK : Float.Model.lt lim (fstepInfVal fOne fHalf K) = true) (hK2 : K < 2 ^ 970) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_over" [.float lim] c st = (.ok (.float (fstepInfVal fOne fHalf K)), st) :=
  float_over_call_lim ms hf lim K k c st hpre hK (Nat.lt_trans hK2 two_pow_970_lt_floatIntLimit) hfuel

/-- **`float_under` の呼び出しの仕様（前提 `hidx` を外した形）**: `K < 2^1024 - 2^970` のこと。 -/
theorem float_under_call_lim (ms : Methods) (hf : ms.find? "float_under" = some EndlessWithIndex.«float_under»)
    (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt (fstepInfVal fTwo fQuarterNeg i) lim = false)
    (hK : Float.Model.lt (fstepInfVal fTwo fQuarterNeg K) lim = true) (hK2 : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_under" [.float lim] c st = (.ok (.float (fstepInfVal fTwo fQuarterNeg K)), st) :=
  float_under_call ms hf lim K k c st hpre hK (fun i hi => intToFloat_lt_inf_iff.2 (by omega)) hfuel

/-- **`float_under` の呼び出しの仕様（`K < 2^970` の形）**: `float_under_call_lim` の系。 -/
theorem float_under_call_fin (ms : Methods) (hf : ms.find? "float_under" = some EndlessWithIndex.«float_under»)
    (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St)
    (hpre : ∀ i < K, Float.Model.lt (fstepInfVal fTwo fQuarterNeg i) lim = false)
    (hK : Float.Model.lt (fstepInfVal fTwo fQuarterNeg K) lim = true) (hK2 : K < 2 ^ 970) (hfuel : K < c.fuel) :
    table ms (k + 1) "float_under" [.float lim] c st = (.ok (.float (fstepInfVal fTwo fQuarterNeg K)), st) :=
  float_under_call_lim ms hf lim K k c st hpre hK (Nat.lt_trans hK2 two_pow_970_lt_floatIntLimit) hfuel

/-- **`int_float_over` の呼び出しの仕様**: Integer の受け手 `a`（`|a| < 2^1024 - 2^970`）から幅 `0.5` で進む `a.to_f, a.to_f + 0.5, ...`
（`fstepInfVal (intToFloat a) fHalf i`）のうち、`K` 番目がはじめて `lim` を越える（IEEE の比較で）なら、`int_float_over(a, lim)` は
その値を返し、状態を変えない。`K` が `2^1024 - 2^970`（`floatIntLimit`）と繰り返しの上限より小さいこと。 -/
theorem int_float_over_call_lim (ms : Methods) (hf : ms.find? "int_float_over" = some EndlessWithIndex.«int_float_over»)
    (a : Int) (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < floatIntLimit)
    (hpre : ∀ i < K, Float.Model.lt lim (fstepInfVal (intToFloat a) fHalf i) = false)
    (hK : Float.Model.lt lim (fstepInfVal (intToFloat a) fHalf K) = true) (hK2 : K < floatIntLimit) (hfuel : K < c.fuel) :
    table ms (k + 1) "int_float_over" [.int a, .float lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) fHalf K)), st) := by
  let E : Env := [("a", .int a), ("lim", .float lim)]
  refine table_call_pure' (m := EndlessWithIndex.«int_float_over») hf rfl ?_
  rw [EndlessWithIndex.Code.«int_float_over_eq»]
  have hp : EndlessWithIndex.«int_float_over».params = ["a", "lim"] := rfl
  simp -implicitDefEqProofs only [EndlessWithIndex.Code.«int_float_over», RubyM.bind_run, hp, List.zip_cons_cons, List.zip_nil_left]
  simp -implicitDefEqProofs only [var_run, Env.lookup, List.lookup, show ("a" == "a") = true from rfl, floatLitM, pure, bindO]
  let S : St := { env := E, out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["x"] ["x"] (do
            let __do_lift ← var "x"
            let __do_lift_1 ← var "lim"
            let __do_lift ← binop BinOp.gt __do_lift __do_lift_1
            if __do_lift.truthy = true then do
                let __do_lift ← var "x"
                breakM __do_lift
              else pure Value.nil)).run ws c s'
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', blk [.float (fstepInfVal (intToFloat a) fHalf i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', blk [.float (fstepInfVal (intToFloat a) fHalf i)] s' = (.error (.brk v), s'') ∧
        (v = .float (fstepInfVal (intToFloat a) fHalf K) ∧ s''.out = st.out ∧ s''.heap = st.heap)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hlt : i < K
    · left
      refine ⟨hlt, .nil, S, ?_, rfl⟩
      have hng := hpre i hlt
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordGt_cmpFloat, hng]
    · right
      have hi' : i = K := by omega
      subst hi'
      refine ⟨_, S, ?_, rfl, rfl, rfl⟩
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        ordGt_cmpFloat, hK, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, ho, hh⟩ := int_float_step_inf_breaks_lim (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S)
    (a := a) (u := fHalf)
    (fun _ s' => s' = S) (fun v s'' => v = .float (fstepInfVal (intToFloat a) fHalf K) ∧ s''.out = st.out ∧ s''.heap = st.heap)
    K ha (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel)) hK2 hstep hfuel rfl
  exact ⟨s', h, ho, hh⟩

/-- **`int_float_over` の呼び出しの仕様（`|a| < 2^970`・`K < 2^970` の形）**: `int_float_over_call_lim` の系。 -/
theorem int_float_over_call (ms : Methods) (hf : ms.find? "int_float_over" = some EndlessWithIndex.«int_float_over»)
    (a : Int) (lim : Float.Model) (K k : Nat) (c : Ctx) (st : St) (ha : a.natAbs < 2 ^ 970)
    (hpre : ∀ i < K, Float.Model.lt lim (fstepInfVal (intToFloat a) fHalf i) = false)
    (hK : Float.Model.lt lim (fstepInfVal (intToFloat a) fHalf K) = true) (hK2 : K < 2 ^ 970) (hfuel : K < c.fuel) :
    table ms (k + 1) "int_float_over" [.int a, .float lim] c st =
      (.ok (.float (fstepInfVal (intToFloat a) fHalf K)), st) :=
  int_float_over_call_lim ms hf a lim K k c st (Nat.lt_trans ha two_pow_970_lt_floatIntLimit) hpre hK
    (Nat.lt_trans hK2 two_pow_970_lt_floatIntLimit) hfuel

end SpinelSem.Specs.EndlessWithIndex
