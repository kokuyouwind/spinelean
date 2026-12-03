import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkTakeWhile
import SpinelSem.ChunkTakeWhileLemmas
import SpinelSem.Specs.ChunkSelect
import SpinelSem.Specs.DropWhile

/-!
# tests/programs/chunk_take_while.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkTakeWhile.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkTakeWhile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkTakeWhile.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkTakeWhile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_take_while.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkTakeWhile.program =
      { stdout := "[[true, [2, 4]], [false, [1, 3, 5]]]\n[]\n[]\n[[1, 2, 5], [3, 4]]\n[]\n[[1, 2, 3]]\n[[1, 1], [2, 2]]\n[[true, [1, 3]]]\n[[5, 6]]\n[[1, 2, 4]]\n2\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階69: `chunk`・`slice_when` の Enumerator の `take_while` と区切りの極大性

`long_head_runs` は `chunk` の Enumerator の `take_while`（`ChunkTakeWhileLemmas.lean` の `enumr_chunk_take_while`）、
`long_ascent_prefix` は `slice_when` の Enumerator の `take_while`（`enumr_slice_take_while_v`）を使う。区切りのモデルは
段階64 の `evenRuns`・段階62 の `ascRuns`。`long_ascent_prefix_spec`・`long_ascents_maximal` は、区切りが両どなりで切れていること
（`sliceRuns_maximal`）から、返す区切りがそれ以上どちらにも伸ばせない（極大な）増えていく部分であることを述べる。
-/

open SpinelSem.Specs.ChunkSelect (evenRuns evenProc evenHeap even_procM RunsAt longRun)
open SpinelSem.Specs.EnumrPartition (blk_step1)
open SpinelSem.Specs.SliceEach (ascRuns leVal noCut_leVal)
open SpinelSem.Specs.SliceMap (smProc smHeap sm_procM SliceAt smHeap_upd procArgsEnv)

/-- chunk_take_while.rb のメソッド表。 -/
def ctwMs : Methods := [ChunkTakeWhile.«long_head_runs», ChunkTakeWhile.«long_ascent_prefix»]

theorem ctwMs_free : EnumrFree ctwMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ctwMs_nodef (f : String) (hf : f ∈ ["Enumerator#take_while&", "Enumerator#%each_pack&", "Array#%chunk_y&",
    "Array#%chunk_p&", "Array#%chunk_e", "Array#%slice_when_y&", "Array#%slice_when_p&", "Array#%slice_when_e", procCallName]) :
    NoDef ctwMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-! #### `chunk` の Enumerator の `take_while` -/

/-- `xs.chunk { |x| x.even? }` の Enumerator を作る（`ChunkSelect.even_chunk_enumr` を表 `ctwMs` で）。 -/
theorem ctw_chunk_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    ∃ fs, dispatch (table ctwMs (k + 5)) (.ref "Array" pa0) "%chunk_e" [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [evenProc pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := evenHeap st.heap pa0 fs }) ∧
      fieldsGet (evenHeap st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym "%chunk_y" ∧
      arrGet (evenHeap st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (evenHeap st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ i (hi : i < (xs.map Value.int).length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (evenHeap st.heap pa0 fs).length ≤ j) (evenHeap st.heap pa0 fs) s.heap →
        table ctwMs (k' + 1) procCallName [.ref "Proc" st.heap.length, (xs.map Value.int)[i]] c' s =
          (.ok ((xs.map (fun n => Value.bool (n % 2 == 0)))[i]'(by simpa using hi)), s)) := by
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [evenProc pa0] }
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := ctwMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    ctwMs_free (ctwMs_nodef _ (by simp))
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, evenHeap, L]
  · simpa [evenHeap, S1, L] using hfs
  · simp [evenHeap, arrGet]
  · have := arrGet_append_list ha [evenProc pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [evenHeap] using this
  · intro i hi k' c' s _ hu
    have hH : (evenHeap st.heap pa0 fs)[L]? = some (evenProc pa0) := by
      simp [evenHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [evenHeap, L]) hH
    simp only [List.getElem_map]
    exact even_proc_call_of (ctwMs_nodef _ (by simp)) hh

/-- **`long_head_runs` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、
`xs.chunk { |x| x.even? }.take_while { |_k, v| v.size >= 2 }` は新しい配列を返し、その中身は、偶奇をキーにした区切りのうち
先頭から続く長さ2以上のものを順に `[キー, 要素の配列]` で並べたもの（長さ2未満の区切りが来たらそこで止める）。出力は変えず、
呼び出す前からあるヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem long_head_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ctwMs (k + 6) "long_head_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ RunsAt st'.heap vs ((evenRuns xs).takeWhile longRun)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ctwMs (k + 5)) ChunkTakeWhile.«long_head_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ RunsAt S2.heap vs ((evenRuns xs).takeWhile longRun)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkTakeWhile.Code.«long_head_runs_eq»]
    simp only [ChunkTakeWhile.Code.«long_head_runs», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [even_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ := ctw_chunk_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := evenHeap st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, evenHeap, L]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
    have hlen : ks.length = ys.length := by simp [ks, ys]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "_k" E = none ∧ List.lookup "v" E = none ∧ List.lookup "xs" E = some (.ref "Array" pa))
    have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
    have hsel := enumr_chunk_take_while (ms := ctwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c) (h := H)
      (ys := ys) (ks := ks) (sel := longRun) (ctwMs_nodef _ (by simp))
      (ctwMs_nodef _ (by simp)) (ctwMs_nodef _ (by simp)) (ctwMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
      (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
      (yieldBlkO ["_k", "v"] ["_k", "v"]
        ((do binop .ge (← dispatch (table ctwMs (k + 5)) (← var "v") "size" []) (← lit 2) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0], by simp [E0], by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
        subst hvq
        let run := (chunkRuns (ks.zip ys))[i]
        have hbody : (do binop .ge (← dispatch (table ctwMs (k + 5)) (← var "v") "size" []) (← lit 2) : RubyM Value) c
            { s with env := (E.set "_k" run.1).set "v" (.ref "Array" r), frames := F0 } =
            (.ok (.bool (decide ((run.2.length : Int) ≥ 2))),
              { s with env := (E.set "_k" run.1).set "v" (.ref "Array" r), frames := F0, heap := s.heap }) := by
          have hv : List.lookup "v" ((E.set "_k" run.1).set "v" (.ref "Array" r)) = some (.ref "Array" r) := lookup_set_self _ _ _
          simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hr, lit, binop_run,
            evalBinOp, intBinOp, liftE, run]
        obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step c hF hEa hEb hq hbody
        refine ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ (by decide) (by decide), hEx]⟩⟩, ?_⟩
        by_cases h2 : 2 ≤ run.2.length
        · have : ((run.2.length : Int) ≥ 2) := by omega
          simp [longRun, Value.truthy, h2, this, run]
        · have : ¬ ((run.2.length : Int) ≥ 2) := by omega
          simp [longRun, Value.truthy, h2, this, run])
    obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hva, hR, hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hcb hva hR
    refine ⟨_, hcb, ho, ⟨vs, hva, Specs.ChunkSelect.RunsAtF.toRunsAt hR⟩, ?_⟩
    have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
      have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
        [evenProc pa, HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
      simpa [H, evenHeap] using this
    exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkTakeWhile.«long_head_runs») rfl rfl hb, ho, hq, hu⟩

/-! #### `slice_when` の Enumerator の `take_while` -/

/-- `b <= a` の Proc は、Integer どうしで状態を変えずに `leVal` の値を返す（表 `ctwMs`）。 -/
theorem leProc_okT (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int) :
    denote (table ctwMs k') (.binop .le (.var "b") (.var "a")) c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.ok (.bool (leVal (.int m) (.int n))), { s with env := procArgsEnv pa0 m n s.heap }) := by
  simp [leVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_le]

/-- `xs.slice_when { |a, b| b <= a }` の Enumerator を作る（`DropWhile.dw_slice_enumr` を表 `ctwMs` で）。 -/
theorem ctw_slice_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    let pbody : Expr := .binop .le (.var "b") (.var "a")
    ∃ fs, dispatch (table ctwMs (k + 5)) (.ref "Array" pa0) (sliceEName false) [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [smProc pbody pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := smHeap pbody st.heap pa0 fs }) ∧
      fieldsGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym (sliceYName false) ∧
      arrGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (smHeap pbody st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ a, a ∈ xs.map Value.int → ∀ x, x ∈ xs.map Value.int → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (smHeap pbody st.heap pa0 fs).length ≤ j) (smHeap pbody st.heap pa0 fs) s.heap →
        table ctwMs (k' + 1) procCallName [.ref "Proc" st.heap.length, a, x] c' s = (.ok (.bool (leVal a x)), s)) := by
  intro pbody
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [smProc pbody pa0] }
  have hE : NoDef ctwMs (methodKey "Array" (sliceEName false)) := ctwMs_nodef _ (by simp [methodKey, sliceEName, sliceWhenEName])
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := ctwMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    ctwMs_free hE
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, smHeap, L]
  · simpa [smHeap, S1, L] using hfs
  · simp [smHeap, arrGet]
  · have := arrGet_append_list ha [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [smHeap] using this
  · intro a hai x hxi k' c' s _ hu
    obtain ⟨h1, h2, h3⟩ := ctwMs_nodef procCallName (by simp)
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
    have hH : (smHeap pbody st.heap pa0 fs)[L]? = some (smProc pbody pa0) := by
      simp [smHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [smHeap, L]) hH
    have := table_proc_call (k := k') (c := c') h1 h2 h3 hh (leProc_okT pa0 k' c' s m n) rfl
    simpa using this

/-- `r.size >= 2` のブロックの本体（表 `ctwMs`）。 -/
theorem size_ge2_bodyT (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do binop .ge (← dispatch (table ctwMs k) (← var "r") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (2 ≤ run.length))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) ≥ 2) = decide (2 ≤ run.length) := by
    by_cases h2 : 2 ≤ run.length
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-- **`long_ascent_prefix` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、
`xs.slice_when { |a, b| b <= a }.take_while { |r| r.size >= 2 }` は新しい配列を返し、その中身は増えていく区切り（`ascRuns xs`）の
うち、先頭から続く長さ2以上のものを順に並べたもの（長さ2未満の区切りが来たらそこで止める）。出力は変えず、呼び出す前からある
ヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem long_ascent_prefix_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st' vs, table ctwMs (k + 6) "long_ascent_prefix" [.ref "Array" pa] c st =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some vs ∧
      SliceAt st'.heap vs ((ascRuns xs).takeWhile (fun r => decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let pbody : Expr := .binop .le (.var "b") (.var "a")
  have hb : ∃ S2 vs, denote (table ctwMs (k + 5)) ChunkTakeWhile.«long_ascent_prefix».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some vs ∧
      SliceAt S2.heap vs ((ascRuns xs).takeWhile (fun r => decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkTakeWhile.Code.«long_ascent_prefix_eq»]
    simp only [ChunkTakeWhile.Code.«long_ascent_prefix», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := ctw_slice_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [show sliceEName false = "%slice_when_e" from rfl] at hd
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := smHeap pbody st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, smHeap, L]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none)
    have hsel := enumr_slice_take_while_v false (ms := ctwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c)
      (h := H) (ys := xs.map .int) (g := leVal) (sel := fun r => decide (2 ≤ r.length))
      (ctwMs_nodef _ (by simp)) (ctwMs_nodef _ (by simp))
      (ctwMs_nodef _ (by simp [blockName, methodKey, sliceYName, sliceWhenYName]))
      (ctwMs_nodef _ (by simp [blockName, methodKey, slicePName, sliceWhenPName])) hfs hrecv hmeth hw ha'
      (by simp; omega) (fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases leVal a x <;> rfl⟩)
      (yieldBlkO ["r"] ["r"] ((do binop .ge (← dispatch (table ctwMs (k + 5)) (← var "r") "size" []) (← lit 2) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
        subst hvq
        obtain ⟨E', hy, hEr'⟩ := blk_step1 "r" c hF hEr
          (size_ge2_bodyT (k + 5) c (s := { s with env := E.set "r" (.ref "Array" q), frames := F0 }) hq
            (by dsimp only; rw [lookup_set_self]))
        exact ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ⟨ho, E', rfl, hEr'⟩, by
          by_cases h2 : 2 ≤ (sliceRuns (sliceCut false leVal) (List.map Value.int xs))[i].length <;> simp [Value.truthy, h2]⟩)
    obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hva, hT, hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hva hT hcb
    refine ⟨_, vs, hcb, ho, hva, Specs.SliceMap.SliceAtF.toSliceAt hT, ?_⟩
    exact (smHeap_upd pbody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, vs, hb, ho, hva, hT, hu⟩ := hb
  exact ⟨_, vs, table_call (m := ChunkTakeWhile.«long_ascent_prefix») rfl rfl hb, ho, hva, hT, hu⟩

/-! #### 区切りの極大性 -/

/-- **増えていく区切りは極大**: どの区切りも `xs` の連続した空でない部分 `seg` を並べたもので、`seg` は狭義に増えていき、
しかも左どなり（`l` の最後）は `seg` の最初以上、右どなり（`m` の最初）は `seg` の最後以下。つまり、どちらにも伸ばすと
狭義に増えていかなくなる。 -/
theorem ascRuns_maximal (xs : List Int) :
    ∀ r ∈ ascRuns xs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ seg ≠ [] ∧ AdjAll (· < ·) seg ∧
      (∀ a b, l.getLast? = some a → seg.head? = some b → b ≤ a) ∧
      (∀ a b, seg.getLast? = some a → m.head? = some b → b ≤ a) := by
  intro r hr
  obtain ⟨l', m', hlm, hL, hR⟩ := sliceRuns_maximal (sliceCut false leVal) (xs.map .int) r hr
  have hadr := sliceRuns_adj (sliceCut false leVal) (xs.map .int) r hr
  have hne := sliceRuns_ne_nil (sliceCut false leVal) (xs.map .int) r hr
  obtain ⟨l1, rest, hxs, hl1, hrest⟩ := List.map_eq_append_iff.1 (by rw [List.append_assoc] at hlm; exact hlm)
  obtain ⟨seg, m1, hrest', hseg, hm1⟩ := List.map_eq_append_iff.1 hrest
  subst hseg hl1 hm1
  refine ⟨l1, seg, m1, by rw [hxs, hrest']; simp, rfl, by simpa using hne, ?_, ?_, ?_⟩
  · exact adjAll_imp (fun x y h => (noCut_leVal x y).1 h) _ ((adjAll_map _ _ _).1 hadr)
  · intro a b ha hb
    have := hL (.int a) (.int b) (by simp [List.getLast?_map, ha]) (by simp [List.head?_map, hb])
    simpa [sliceCut, leVal] using this
  · intro a b ha hb
    have := hR (.int a) (.int b) (by simp [List.getLast?_map, ha]) (by simp [List.head?_map, hb])
    simpa [sliceCut, leVal] using this

theorem mem_takeWhile_pred {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
      cases hp : p a
      · simp [List.takeWhile, hp] at h
      · simp only [List.takeWhile, hp, List.mem_cons] at h
        rcases h with rfl | h
        · exact hp
        · exact mem_takeWhile_pred h

/-- **`long_ascent_prefix` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は配列の列で、どれも `xs` の連続した部分 `seg` を
並べたもので、`seg` は長さが2以上で狭義に増えていき、どちらにも伸ばせない（左どなりは `seg` の最初以上、右どなりは `seg` の最後以下）。
しかも、増えていく区切りのうち先頭から続く長さ2以上のものを順にすべて集めたもの。 -/
theorem long_ascent_prefix_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (List Value)),
      table ctwMs (k + 6) "long_ascent_prefix" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ SliceAt st'.heap vs runs ∧
      runs = (ascRuns xs).takeWhile (fun r => decide (2 ≤ r.length)) ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· < ·) seg ∧
        (∀ a b, l.getLast? = some a → seg.head? = some b → b ≤ a) ∧
        (∀ a b, seg.getLast? = some a → m.head? = some b → b ≤ a) := by
  obtain ⟨st', vs, hrun, ho, hva, hR, -⟩ := long_ascent_prefix_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, _, hrun, ho, hva, hR, rfl, ?_⟩
  intro r hr
  have hr1 : r ∈ ascRuns xs := (List.takeWhile_prefix _).subset hr
  have hr2 := mem_takeWhile_pred hr
  obtain ⟨l, seg, m, h1, h2, -, h4, h5, h6⟩ := ascRuns_maximal xs r hr1
  subst h2
  exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4, h5, h6⟩

/-- **`long_ascents`（段階65、`tests/programs/slice_map.rb`）の仕様に極大性を足したもの**: `xs.slice_when { |a, b| b <= a }.select
{ |r| r.size >= 2 }` が返す区切りは、どれも `xs` の長さ2以上の狭義に増えていく連続した部分で、どちらにも伸ばせない。 -/
theorem long_ascents_maximal (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (List Value)),
      table Specs.SliceMap.smMs (k + 6) "long_ascents" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some vs ∧ SliceAt st'.heap vs runs ∧
      runs = (ascRuns xs).filter (fun r => decide (2 ≤ r.length)) ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· < ·) seg ∧
        (∀ a b, l.getLast? = some a → seg.head? = some b → b ≤ a) ∧
        (∀ a b, seg.getLast? = some a → m.head? = some b → b ≤ a) := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := Specs.SliceMap.long_ascents_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, _, hrun, ho, hva, hR, rfl, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  obtain ⟨l, seg, m, h1, h2, -, h4, h5, h6⟩ := ascRuns_maximal xs r hr1
  subst h2
  exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4, h5, h6⟩

end SpinelSem.Specs.ChunkTakeWhile
