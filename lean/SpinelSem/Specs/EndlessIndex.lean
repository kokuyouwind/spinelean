import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessIndex
import SpinelSem.EndlessIndexLemmas
import SpinelSem.Specs.EndlessTake

/-!
# tests/programs/endless_index.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessIndex.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessIndex.program =
      { stdout := "4\n0\n1\n4\n3\n[3, 9]\n[0, -4]\n16\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 終わりのない `step` の `each_with_index`

`first_index_over(a, s, lim)` は `a.step(nil, s).each_with_index { |v, i| if v > lim then break i end }`。終わりのない
ArithmeticSequence を、利用者のブロックの `break` で止める（`EndlessIndexLemmas.lean` の `enumr_aseq_inf_each_with_index`）。
-/

/-- endless_index.rb のメソッド表。 -/
def eiMs : Methods :=
  [EndlessIndex.«first_index_over», EndlessIndex.«first_index_over_var», EndlessIndex.«pair_over», EndlessIndex.«sum_until»]

theorem eiMs_free : EnumrFree eiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eiMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Enumerator#%each_pack&", "Array#%aseq_y&",
    "Enumerator#each_with_index&"]) : NoDef eiMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `|v, i|` のブロック `if v > lim then break i end` の1回: `v` が `lim` を越えれば `break i`（`brkOut`。`frames` の残りの長さ）、
越えなければ nil。ブロックの中の変数 `v`・`i` は戻し、ほかのローカル変数は変えない。 -/
theorem over_blk_step (c : Ctx) {x : St} {E : Env} {F : List Env} {n l : Int} {i : Nat}
    (hF : x.frames = E :: F) (hv : List.lookup "v" E = none) (hi : List.lookup "i" E = none)
    (hl : List.lookup "lim" E = some (.int l)) :
    ∃ E', List.lookup "v" E' = none ∧ List.lookup "i" E' = none ∧ List.lookup "lim" E' = some (.int l) ∧
      yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .gt (← var "v") (← var "lim")).truthy then breakM (← var "i") else pure .nil : RubyM Value) c)
        [.int n, .int i] x =
        if n > l then (.error (.brkOut F.length (.int i)), { x with frames := E' :: F })
        else (.ok .nil, { x with frames := E' :: F }) := by
  have hl' : List.lookup "lim" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int l) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hl
  refine ⟨restoreVars E ["v", "i"] ((E.set "v" (.int n)).set "i" (.int i)),
    restoreVars_lookup_none _ hv _ (.inr (by simp)), restoreVars_lookup_none _ hi _ (.inr (by simp)), ?_, ?_⟩
  · rw [restoreVars_lookup_notin _ (by simp)]; exact hl'
  · rw [yieldBlkO_cons hF]
    have hvv : List.lookup "v" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int n) := by
      rw [lookup_set_ne _ _ (by decide), lookup_set_self]
    have hii : List.lookup "i" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int i) := lookup_set_self _ _ _
    simp [bindParams, yieldArgs, RubyM.bind_run, var_run, Env.lookup_of_lookup hvv, Env.lookup_of_lookup hl',
      binop_run, evalBinOp_gt, liftE, Value.truthy]
    by_cases h : l < n <;> simp [h, handleO, retToO, excO, RubyM.bind_run, var_run, Env.lookup_of_lookup hii, breakM_run]

/-- **`first_index_over` の呼び出しの仕様**: `s ≠ 0` のとき、`first_index_over(a, s, lim)` は、`a + i * s` がはじめて `lim` を
越える添字 `K` を返す（`a, a + s, ..., a + (K - 1) * s` は `lim` 以下）。出力は変えず、呼び出す前からあるヒープのオブジェクトも
変えない。値が Fixnum の範囲に収まり、`K` が繰り返しの上限より小さいこと（Spinel のモードでは添字も int64 に収まること）。 -/
theorem first_index_over_call (k : Nat) (a s lim : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true)
    (hK : a + K * s > lim) (hpre : ∀ i < K, a + i * s ≤ lim)
    (hfuel : K < c.fuel) (hmode : c.mode = .cruby ∨ K < 9223372036854775807) :
    ∃ st', table eiMs (k + 6) "first_index_over" [.int a, .int s, .int lim] c st = (.ok (.int K), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table eiMs (k + 5)) EndlessIndex.«first_index_over».body c
      { st with env := ["a", "s", "lim"].zip [Value.int a, Value.int s, Value.int lim] } = (.ok (.int K), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessIndex.Code.«first_index_over_eq»]
    simp only [EndlessIndex.Code.«first_index_over», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)] }) eiMs_free
      (eiMs_nodef _ (by simp)) hs
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)]
    let F0 := st.frames
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    have hidx := enumr_aseq_inf_each_with_index (k := k) (N := K) (st := St.mk E0 st.out H (E0 :: F0)) eiMs_free
      (eiMs_nodef _ (by simp)) (eiMs_nodef _ (by simp)) hf hrecv hmeth hw hs hfa hfs hfix hfuel hmode
      (yieldBlkO ["v", "i"] ["v", "i"] ((do
          if (← binop .gt (← var "v") (← var "lim")).truthy then breakM (← var "i") else pure .nil : RubyM Value) c))
      (fun i x => x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "v" E = none ∧ List.lookup "i" E = none ∧
        List.lookup "lim" E = some (.int lim))
      (fun d v x => d = F0.length ∧ v = .int K ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, E0, F0, rfl, rfl, rfl, rfl⟩
      (by
        intro i hi x ⟨ho, E, F, hF, hEv, hEi, hEl⟩ hfl _
        have hFl : F.length = F0.length := by simp [hF, F0] at hfl; omega
        obtain ⟨E', hv', hi', hl', hy⟩ := over_blk_step (n := a + i * s) (i := i) c hF hEv hEi hEl
        by_cases hik : i < K
        · left
          have hp : ¬ (a + i * s > lim) := by have := hpre i hik; omega
          simp only [hp, ↓reduceIte] at hy
          exact ⟨hik, _, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ho, E', F, rfl, hv', hi', hl'⟩
        · right
          have hiK : i = K := by omega
          subst hiK
          simp only [hK, ↓reduceIte] at hy
          exact ⟨_, _, _, hy, by simp [hFl, F0], ⟨[], by simp⟩, fun _ => ⟨hFl, rfl, ho, E', F, rfl⟩⟩)
    obtain ⟨d, v, s', hrun, -, hu, rfl, rfl, ho, E, F, hF⟩ := hidx
    have hcb := callBlockO_brkOut (st := St.mk E0 st.out H F0) hrun hF
    simp only [show ("Enumerator#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    refine ⟨_, hcb, ho, ?_⟩
    obtain ⟨t, ht⟩ := hu
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    rw [ht]
    exact h1.trans (HeapUpd.append _ _ _)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessIndex.«first_index_over») rfl rfl hb, ho, hu⟩

/-!
### 外の変数に書いてから `break` する形

`first_index_over_var(a, s, lim)` は、同じ添字を外のローカル変数 `r` に入れてから `break` で抜け、そのあとで `r` を返す。
ブロックの中の代入は、ブロックを書いたメソッドの変数（`frames` の先頭）を書き換え、`break` で抜けたあとも残る
（`callBlockO_brkOut` がその変数を戻す）。一般の補題 `enumr_aseq_inf_each_with_index` の不変条件に「`r` は -1」、
抜けたときの条件に「`r` は `K`」を入れる。
-/

/-- `first_index_over_var` のブロックの本体。 -/
def overVarBody : RubyM Value := do
  if (← binop .gt (← var "v") (← var "lim")).truthy then
    let _ ← assign "r" (← var "i")
    breakM .nil
  else
    pure .nil

/-- `|v, i|` のブロック `if v > lim then r = i; break end` の1回: `v` が `lim` を越えれば外の変数 `r` に `i` を入れて `break`
（`brkOut`、値は nil）、越えなければ nil で `r` は変えない。ブロックの中の変数 `v`・`i` は戻す。 -/
theorem over_var_blk_step (c : Ctx) {x : St} {E : Env} {F : List Env} {n l : Int} {i : Nat} {rv : Value}
    (hF : x.frames = E :: F) (hv : List.lookup "v" E = none) (hi : List.lookup "i" E = none)
    (hl : List.lookup "lim" E = some (.int l)) (hr : List.lookup "r" E = some rv) :
    ∃ E', List.lookup "v" E' = none ∧ List.lookup "i" E' = none ∧ List.lookup "lim" E' = some (.int l) ∧
      List.lookup "r" E' = some (if n > l then .int i else rv) ∧
      yieldBlkO ["v", "i"] ["v", "i"] (overVarBody c) [.int n, .int i] x =
        if n > l then (.error (.brkOut F.length .nil), { x with frames := E' :: F })
        else (.ok .nil, { x with frames := E' :: F }) := by
  have hl' : List.lookup "lim" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int l) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; exact hl
  have hvv : List.lookup "v" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int n) := by
    rw [lookup_set_ne _ _ (by decide), lookup_set_self]
  have hii : List.lookup "i" ((E.set "v" (.int n)).set "i" (.int i)) = some (.int i) := lookup_set_self _ _ _
  by_cases h : l < n
  · refine ⟨restoreVars E ["v", "i"] (((E.set "v" (.int n)).set "i" (.int i)).set "r" (.int i)),
      restoreVars_lookup_none _ hv _ (.inr (by simp)), restoreVars_lookup_none _ hi _ (.inr (by simp)), ?_, ?_, ?_⟩
    · rw [restoreVars_lookup_notin _ (by simp), lookup_set_ne _ _ (by decide)]; exact hl'
    · rw [restoreVars_lookup_notin _ (by simp), lookup_set_self]; simp [h]
    · rw [yieldBlkO_cons hF]
      simp [overVarBody, bindParams, yieldArgs, RubyM.bind_run, var_run, Env.lookup_of_lookup hvv, Env.lookup_of_lookup hl',
        binop_run, evalBinOp_gt, liftE, Value.truthy, h, handleO, retToO, excO, Env.lookup_of_lookup hii, breakM_run,
        assign_run]
  · refine ⟨restoreVars E ["v", "i"] ((E.set "v" (.int n)).set "i" (.int i)),
      restoreVars_lookup_none _ hv _ (.inr (by simp)), restoreVars_lookup_none _ hi _ (.inr (by simp)), ?_, ?_, ?_⟩
    · rw [restoreVars_lookup_notin _ (by simp)]; exact hl'
    · rw [restoreVars_lookup_notin _ (by simp), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide)]; simp [h, hr]
    · rw [yieldBlkO_cons hF]
      simp [overVarBody, bindParams, yieldArgs, RubyM.bind_run, var_run, Env.lookup_of_lookup hvv, Env.lookup_of_lookup hl',
        binop_run, evalBinOp_gt, liftE, Value.truthy, h, handleO, retToO, excO]

/-- **`first_index_over_var` の呼び出しの仕様**: `first_index_over_call` と同じ前提で、`first_index_over_var(a, s, lim)` も
`a + i * s` がはじめて `lim` を越える添字 `K` を返す（外の変数 `r` に入れてから `break` で抜け、`r` を返す）。出力は変えず、
呼び出す前からあるヒープのオブジェクトも変えない。 -/
theorem first_index_over_var_call (k : Nat) (a s lim : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true)
    (hK : a + K * s > lim) (hpre : ∀ i < K, a + i * s ≤ lim)
    (hfuel : K < c.fuel) (hmode : c.mode = .cruby ∨ K < 9223372036854775807) :
    ∃ st', table eiMs (k + 6) "first_index_over_var" [.int a, .int s, .int lim] c st = (.ok (.int K), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table eiMs (k + 5)) EndlessIndex.«first_index_over_var».body c
      { st with env := ["a", "s", "lim"].zip [Value.int a, Value.int s, Value.int lim] } = (.ok (.int K), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessIndex.Code.«first_index_over_var_eq»]
    have hc1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    simp only [EndlessIndex.Code.«first_index_over_var», RubyM.bind_run, var_run, bindO_ok, lit_run hc1, assign_run]
    simp only [Env.lookup, Env.set, List.filter, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl, show ("a" == "r") = false from rfl,
      show ("s" == "r") = false from rfl, show ("a" != "r") = true from rfl,
      show ("s" != "r") = true from rfl, show ("lim" != "r") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := s) (c := c)
      (st := { st with env := [("r", Value.int (-1)), ("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)] })
      eiMs_free (eiMs_nodef _ (by simp)) hs
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("r", Value.int (-1)), ("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)]
    let F0 := st.frames
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    have hidx := enumr_aseq_inf_each_with_index (k := k) (N := K) (st := St.mk E0 st.out H (E0 :: F0)) eiMs_free
      (eiMs_nodef _ (by simp)) (eiMs_nodef _ (by simp)) hf hrecv hmeth hw hs hfa hfs hfix hfuel hmode
      (yieldBlkO ["v", "i"] ["v", "i"] (overVarBody c))
      (fun i x => x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "v" E = none ∧ List.lookup "i" E = none ∧
        List.lookup "lim" E = some (.int lim) ∧ List.lookup "r" E = some (.int (-1)))
      (fun d v x => d = F0.length ∧ v = .nil ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F ∧
        List.lookup "r" E = some (.int K))
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, E0, F0, rfl, rfl, rfl, rfl, rfl⟩
      (by
        intro i hi x ⟨ho, E, F, hF, hEv, hEi, hEl, hEr⟩ hfl _
        have hFl : F.length = F0.length := by simp [hF, F0] at hfl; omega
        obtain ⟨E', hv', hi', hl', hr', hy⟩ := over_var_blk_step (n := a + i * s) (i := i) c hF hEv hEi hEl hEr
        by_cases hik : i < K
        · left
          have hp : ¬ (a + i * s > lim) := by have := hpre i hik; omega
          simp only [hp, ↓reduceIte] at hy hr'
          exact ⟨hik, _, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ho, E', F, rfl, hv', hi', hl', hr'⟩
        · right
          have hiK : i = K := by omega
          subst hiK
          simp only [hK, ↓reduceIte] at hy hr'
          exact ⟨_, _, _, hy, by simp [hFl, F0], ⟨[], by simp⟩, fun _ => ⟨hFl, rfl, ho, E', F, rfl, hr'⟩⟩)
    obtain ⟨d, v, s', hrun, -, hu, rfl, rfl, ho, E, F, hF, hEr⟩ := hidx
    have hcb := callBlockO_brkOut (st := St.mk E0 st.out H F0) hrun hF
    simp only [show ("Enumerator#" ++ "each_with_index") = "Enumerator#each_with_index" from rfl]
    erw [hcb]
    simp only [bindO_ok, hEr]
    refine ⟨_, rfl, ho, ?_⟩
    obtain ⟨t, ht⟩ := hu
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    simp only at ht ⊢
    rw [ht]
    exact h1.trans (HeapUpd.append _ _ _)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessIndex.«first_index_over_var») rfl rfl hb, ho, hu⟩

end SpinelSem.Specs.EndlessIndex
