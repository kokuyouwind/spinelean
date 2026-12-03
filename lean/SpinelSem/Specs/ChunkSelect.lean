import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkSelect
import SpinelSem.EnumrSelectLemmas

/-!
# tests/programs/chunk_select.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkSelect.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkSelect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkSelect.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkSelect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_select.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkSelect.program =
      { stdout := "[[true, [2, 4]], [false, [1, 3, 5]]]\n[]\n[[false, [1, 3, 5]]]\n[[false, [1, 1]], [true, [2]], [false, [3]]]\n2\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階64: ブロックを覚える `chunk` の Enumerator の `select`・`reject`・`to_a`

`%chunk_e` が組の配列と Enumerator を作ること（`arr_chunk_enumr`）と、その Enumerator の `select`・`reject`・`to_a` が
区切り `[キー, 要素の配列]` を順に渡して集めること（`enumr_chunk_select`・`enumr_chunk_reject`・`enumr_chunk_to_a`）を組み合わせる。
-/

/-- chunk_select.rb のメソッド表。 -/
def csMs : Methods := [ChunkSelect.«long_runs», ChunkSelect.«odd_runs», ChunkSelect.«runs_of»]

theorem csMs_free : EnumrFree csMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem csMs_nodef (f : String) (hf : f ∈ ["Enumerator#select&", "Enumerator#reject&", "Enumerator#to_a",
    "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&", "Array#%chunk_e", procCallName]) : NoDef csMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 偶奇をキーにした区切り。 -/
def evenRuns (xs : List Int) : List (Value × List Value) :=
  chunkRuns ((xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map .int))

/-- `xs.chunk { |x| x.even? }` の Proc のオブジェクト。 -/
def evenProc (pa0 : Nat) : HeapObj := .proc false ["x"] ((Expr.var "x").send "even?" []) (procEnv [("xs", Value.ref "Array" pa0)] [])

/-- `xs.chunk { |x| x.even? }` を作ったあとのヒープ: Proc、組の配列 `[xs, Proc]`、Enumerator のインスタンス変数の表。 -/
def evenHeap (H : Heap) (pa0 : Nat) (fs : List (String × Value)) : Heap :=
  H ++ [evenProc pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" H.length], HeapObj.fields fs]

/-- `proc { |x| x.even? }` を作る（`xs.chunk { |x| x.even? }` のブロック）: Proc をヒープの末尾に足す。 -/
theorem even_procM (pa0 : Nat) (c : Ctx) (st : St) :
    procM false ["x"] [] (.send (.var "x") "even?" []) c { st with env := [("xs", Value.ref "Array" pa0)] } =
      (.ok (.ref "Proc" st.heap.length),
        { st with env := [("xs", Value.ref "Array" pa0)], heap := st.heap ++ [evenProc pa0] }) := by
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set, evenProc]

/-- **`xs.chunk { |x| x.even? }` の Enumerator を作る**: 組の配列と Enumerator をヒープの末尾に足し、Enumerator を返す。
その Enumerator について、`enumr_chunk_*` の前提（覚えたメソッドと組の配列、キーの Proc の呼び出し）が成り立つ。 -/
theorem even_chunk_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    ∃ fs, dispatch (table csMs (k + 5)) (.ref "Array" pa0) "%chunk_e" [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [evenProc pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := evenHeap st.heap pa0 fs }) ∧
      fieldsGet (evenHeap st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym "%chunk_y" ∧
      arrGet (evenHeap st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (evenHeap st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ i (hi : i < (xs.map Value.int).length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (evenHeap st.heap pa0 fs).length ≤ j) (evenHeap st.heap pa0 fs) s.heap →
        table csMs (k' + 1) procCallName [.ref "Proc" st.heap.length, (xs.map Value.int)[i]] c' s =
          (.ok ((xs.map (fun n => Value.bool (n % 2 == 0)))[i]'(by simpa using hi)), s)) := by
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [evenProc pa0] }
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := csMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    csMs_free (csMs_nodef _ (by simp))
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
    exact even_proc_call_of (csMs_nodef _ (by simp)) hh

/-- 区切りを表す配列の中身を、区切りの列のモデルで読む（新しい番地にあることは忘れる）。 -/
def RunsAt (H : Heap) (vs : List Value) (runs : List (Value × List Value)) : Prop := RunsAtF 0 H vs runs

theorem RunsAtF.toRunsAt {lo : Nat} {H : Heap} {vs : List Value} {runs : List (Value × List Value)}
    (h : RunsAtF lo H vs runs) : RunsAt H vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, r, h1, -, -, h4, h5⟩ := h.2 j hj hj'
  exact ⟨q, r, h1, Nat.zero_le _, Nat.zero_le _, h4, h5⟩

/-- **`select` で区切りを選ぶメソッドの仕様の骨組み**: `xs.chunk { |x| x.even? }.select { |a, b| body }` の値は新しい配列で、
中身は区切りのうちブロックの値が truthy（`g` が true）になるもの。前提は、ブロックの本体が状態を変えずに、truthy かどうかが
`g` で決まる値を返すこと。`f` は `select`・`filter`・`find_all`。 -/
theorem even_chunk_select {pa pb f : String} (hab : pa ≠ pb) (hpa : pa ≠ "xs") (hpb : pb ≠ "xs")
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef csMs (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hf : (f = "initialize") = False)
    {body : RubyM Value} {g : Value × List Value → Bool} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (kv : Value) (r : Nat) (run : Value × List Value), arrGet s.heap r = some run.2 → kv = run.1 →
      List.lookup pb s.env = some (.ref "Array" r) → List.lookup pa s.env = some kv →
      ∃ w, body c s = (.ok w, s) ∧ w.truthy = g run) :
    ∃ st', (do
        sendBlock (table csMs (k + 5)) (← dispatch (table csMs (k + 5)) (← var "xs") "%chunk_e"
          [← procM false ["x"] [] (.send (.var "x") "even?" [])]) f [] (blockM [pa, pb] [pa, pb] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        RunsAt st'.heap vs ((evenRuns xs).filter g)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [even_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ := even_chunk_enumr k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) hf]
  simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
  let L := st.heap.length
  let H := evenHeap st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, evenHeap, L]
  let ys : List Value := xs.map .int
  let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
  have hlen : ks.length = ys.length := by simp [ks, ys]
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
    List.lookup pa E = none ∧ List.lookup pb E = none ∧ List.lookup "xs" E = some (.ref "Array" pa0))
  have hsel := enumr_chunk_select (ms := csMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (ks := ks) (g := g) htgt hms hpc
    (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
    (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
    (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
    (yieldBlkO [pa, pb] [pa, pb] (body c)) (St.mk E0 st.out H (E0 :: F0)) I rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0, hpa], by simp [E0, hpb], by simp [E0]⟩⟩ (by
      intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
      subst hvq
      obtain ⟨w, hw1, hw2⟩ := hbody (St.mk ((E.set pa (chunkRuns (ks.zip ys))[i].1).set pb (.ref "Array" r)) s.out s.heap F0)
        _ r (chunkRuns (ks.zip ys))[i] hr rfl (by dsimp only; rw [lookup_set_self])
        (by dsimp only; rw [lookup_set_ne _ _ hab, lookup_set_self])
      obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step (body := body) c hF hEa hEb hq hw1
      refine ⟨w, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ hpa.symm hpb.symm, hEx]⟩⟩, hw2⟩)
  obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hva, hR, hu⟩ := hsel
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  rw [hHl] at hcb hva hR
  refine ⟨_, hcb, ho, ⟨vs, hva, RunsAtF.toRunsAt hR⟩, ?_⟩
  have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
    have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [evenProc pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [H, evenHeap] using this
  exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- **`reject` で区切りを除くメソッドの仕様の骨組み**: `xs.chunk { |x| x.even? }.reject { |a, b| body }` の値は新しい配列で、
中身は区切りのうちブロックの値が truthy にならない（`g` が false の）もの。 -/
theorem even_chunk_reject {pa pb : String} (hab : pa ≠ pb) (hpa : pa ≠ "xs") (hpb : pb ≠ "xs")
    {body : RubyM Value} {g : Value × List Value → Bool} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (kv : Value) (r : Nat) (run : Value × List Value), arrGet s.heap r = some run.2 → kv = run.1 →
      List.lookup pb s.env = some (.ref "Array" r) → List.lookup pa s.env = some kv →
      ∃ w, body c s = (.ok w, s) ∧ w.truthy = g run) :
    ∃ st', (do
        sendBlock (table csMs (k + 5)) (← dispatch (table csMs (k + 5)) (← var "xs") "%chunk_e"
          [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "reject" [] (blockM [pa, pb] [pa, pb] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        RunsAt st'.heap vs ((evenRuns xs).filter (fun r => !g r))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [even_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ := even_chunk_enumr k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reject") = "Enumerator#reject" from rfl]
  let L := st.heap.length
  let H := evenHeap st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, evenHeap, L]
  let ys : List Value := xs.map .int
  let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
  have hlen : ks.length = ys.length := by simp [ks, ys]
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
    List.lookup pa E = none ∧ List.lookup pb E = none ∧ List.lookup "xs" E = some (.ref "Array" pa0))
  have hsel := enumr_chunk_reject (ms := csMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (ks := ks) (g := g) (csMs_nodef _ (by simp))
    (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
    (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
    (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
    (yieldBlkO [pa, pb] [pa, pb] (body c)) (St.mk E0 st.out H (E0 :: F0)) I rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0, hpa], by simp [E0, hpb], by simp [E0]⟩⟩ (by
      intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
      subst hvq
      obtain ⟨w, hw1, hw2⟩ := hbody (St.mk ((E.set pa (chunkRuns (ks.zip ys))[i].1).set pb (.ref "Array" r)) s.out s.heap F0)
        _ r (chunkRuns (ks.zip ys))[i] hr rfl (by dsimp only; rw [lookup_set_self])
        (by dsimp only; rw [lookup_set_ne _ _ hab, lookup_set_self])
      obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step (body := body) c hF hEa hEb hq hw1
      refine ⟨w, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ hpa.symm hpb.symm, hEx]⟩⟩, hw2⟩)
  obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hva, hR, hu⟩ := hsel
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  rw [hHl] at hcb hva hR
  refine ⟨_, hcb, ho, ⟨vs, hva, RunsAtF.toRunsAt hR⟩, ?_⟩
  have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
    have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [evenProc pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [H, evenHeap] using this
  exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- 2つ以上続く区切りか。 -/
def longRun (r : Value × List Value) : Bool := decide (2 ≤ r.2.length)

/-- **`long_runs` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、`xs.chunk { |x| x.even? }.select { |_k, v| v.size >= 2 }` は
新しい配列を返し、その中身は、偶奇をキーにした区切りのうち長さが2以上のものを順に `[キー, 要素の配列]` で並べたもの。
出力は変えず、呼び出す前からあるヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem long_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table csMs (k + 6) "long_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ RunsAt st'.heap vs ((evenRuns xs).filter longRun)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table csMs (k + 5)) ChunkSelect.«long_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ RunsAt S2.heap vs ((evenRuns xs).filter longRun)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkSelect.Code.«long_runs_eq»]
    exact even_chunk_select (pa := "_k") (pb := "v") (f := "select") (g := longRun)
      (by decide) (by decide) (by decide) builtinEnumTarget_enumrSelect (csMs_nodef _ (by simp [blockName])) (by decide) (by decide)
      k pa xs c st ha hfuel
      (fun s kv r run hr _ hv _ => by
        have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
        refine ⟨.bool (decide ((run.2.length : Int) ≥ 2)), ?_, ?_⟩
        · simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hr, lit, binop_run,
            evalBinOp, intBinOp, liftE]
        · by_cases h2 : 2 ≤ run.2.length
          · have : ((run.2.length : Int) ≥ 2) := by omega
            simp [longRun, Value.truthy, h2, this]
          · have : ¬ ((run.2.length : Int) ≥ 2) := by omega
            simp [longRun, Value.truthy, h2, this])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkSelect.«long_runs») rfl rfl hb, ho, hq, hu⟩

/-- **`odd_runs` の呼び出しの仕様**: `xs.chunk { |x| x.even? }.reject { |k, _v| k }` は新しい配列を返し、その中身は、偶奇をキーに
した区切りのうちキーが truthy でないもの（奇数の区切り）を順に `[キー, 要素の配列]` で並べたもの。 -/
theorem odd_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table csMs (k + 6) "odd_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        RunsAt st'.heap vs ((evenRuns xs).filter (fun r => !r.1.truthy))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table csMs (k + 5)) ChunkSelect.«odd_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧
        RunsAt S2.heap vs ((evenRuns xs).filter (fun r => !r.1.truthy))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkSelect.Code.«odd_runs_eq»]
    exact even_chunk_reject (pa := "k") (pb := "_v") (g := fun r => r.1.truthy)
      (by decide) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run _ hkv _ hk => ⟨kv, by simp [var_run, Env.lookup_of_lookup hk], by rw [hkv]⟩)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkSelect.«odd_runs») rfl rfl hb, ho, hq, hu⟩

/-- **`runs_of` の呼び出しの仕様**: `e = xs.chunk { |x| x.even? }; e.to_a` は新しい配列を返し、その中身は、偶奇をキーにした
区切りを順に `[キー, 要素の配列]` で並べたもの（Enumerator を変数に入れてから `to_a` で回す形）。 -/
theorem runs_of_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table csMs (k + 6) "runs_of" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ RunsAt st'.heap vs (evenRuns xs)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table csMs (k + 5)) ChunkSelect.«runs_of».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ RunsAt S2.heap vs (evenRuns xs)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkSelect.Code.«runs_of_eq»]
    simp only [ChunkSelect.Code.«runs_of», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [even_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ := even_chunk_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [hd]
    simp only [bindO_ok, assign_run, var_run]
    let L := st.heap.length
    let H := evenHeap st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, evenHeap, L]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
    have hlen : ks.length = ys.length := by simp [ks, ys]
    have he : List.lookup "e" (Env.set [("xs", Value.ref "Array" pa)] "e" (.ref "Enumerator" (st.heap.length + 2))) =
        some (.ref "Enumerator" (st.heap.length + 2)) := lookup_set_self _ _ _
    simp only [he]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    obtain ⟨vs, s', hrun, -, ho, hva, hR, hu⟩ := enumr_chunk_to_a (ms := csMs) (k := k) (a := L + 2) (w := L + 1) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (f := "to_a") builtinEnumTarget_enumrToA
      (csMs_nodef _ (by simp)) (by decide)
      (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) (csMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
      (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
      { st with env := Env.set [("xs", Value.ref "Array" pa)] "e" (.ref "Enumerator" (st.heap.length + 2)), heap := H } rfl
    rw [hHl] at hrun hva hR
    refine ⟨s', hrun, ho, ⟨vs, hva, RunsAtF.toRunsAt hR⟩, ?_⟩
    have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
      have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
        [evenProc pa, HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
      simpa [H, evenHeap] using this
    exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkSelect.«runs_of») rfl rfl hb, ho, hq, hu⟩

/-! ### 区切りのモデルを使わない形 -/

theorem zip_even_int (xs : List Int) :
    (xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map Value.int) = xs.map (fun n => (Value.bool (n % 2 == 0), Value.int n)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- 偶奇の区切りの要素はどれも Integer で、区切りのキーはその偶奇。 -/
theorem evenRuns_mem (xs : List Int) : ∀ r ∈ evenRuns xs, ∀ x ∈ r.2, ∃ n, x = .int n ∧ r.1 = .bool (n % 2 == 0) := by
  intro r hr x hx
  have h := chunkRuns_mem_pair _ r hr x hx
  rw [zip_even_int] at h
  obtain ⟨n, -, hn⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at hn
  exact ⟨n, hn.2.symm, hn.1.symm⟩

/-- 区切りの列 `runs` が、`xs` を偶奇の同じものが続くところで切ったものであること（`chunk` の性質をモデルを使わずに書いたもの）:
空の区切りはなく、区切りの中の要素はどれも Integer でキーはその偶奇、となりの区切りのキーは違い、つなぐと `xs`。 -/
def ParityRuns (xs : List Int) (runs : List (Value × List Value)) : Prop :=
  (∀ r ∈ runs, r.2 ≠ [] ∧ ∀ x ∈ r.2, ∃ n, x = .int n ∧ r.1 = .bool (n % 2 == 0)) ∧
  AdjAll (· ≠ ·) (runs.map (·.1)) ∧ (runs.map (·.2)).flatten = xs.map .int

theorem evenRuns_parity (xs : List Int) : ParityRuns xs (evenRuns xs) := by
  refine ⟨fun r hr => ⟨chunkRuns_ne_nil _ r hr, evenRuns_mem xs r hr⟩, chunkRuns_keys_adj _, ?_⟩
  have := chunkRuns_flatten ((xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map Value.int))
  unfold evenRuns
  rw [this, zip_even_int, List.map_map]
  rfl

/-- **`runs_of` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は `[キー, 要素の配列]` の列で、その区切りは
`xs` を偶奇の同じものが続くところで切ったもの（`ParityRuns`）。 -/
theorem runs_of_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (Value × List Value)),
      table csMs (k + 6) "runs_of" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ RunsAt st'.heap vs runs ∧ ParityRuns xs runs := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := runs_of_call k pa xs c st ha hfuel
  exact ⟨_, st', vs, _, hrun, ho, hva, hR, evenRuns_parity xs⟩

/-- **`long_runs` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は `[キー, 要素の配列]` の列で、どの区切りも長さが2以上、
中の要素は偶奇がそろっていてキーはその偶奇。しかも、`xs` を偶奇で切った区切りの列（`ParityRuns`）のうち、長さが2以上のものを
順にすべて集めたもの。 -/
theorem long_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (all runs : List (Value × List Value)),
      table csMs (k + 6) "long_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ RunsAt st'.heap vs runs ∧ ParityRuns xs all ∧
      runs = all.filter (fun r => decide (2 ≤ r.2.length)) ∧
      ∀ r ∈ runs, 2 ≤ r.2.length ∧ ∀ x ∈ r.2, ∃ n, x = .int n ∧ r.1 = .bool (n % 2 == 0) := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := long_runs_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, evenRuns xs, _, hrun, ho, hva, hR, evenRuns_parity xs, rfl, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  exact ⟨by simpa [longRun] using hr2, evenRuns_mem xs r hr1⟩

/-- **`odd_runs` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は `[false, 要素の配列]` の列で、どの区切りも空でなく、
中の要素はどれも奇数。しかも、`xs` を偶奇で切った区切りの列のうち、キーが false（奇数）のものを順にすべて集めたもの。 -/
theorem odd_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (all runs : List (Value × List Value)),
      table csMs (k + 6) "odd_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ RunsAt st'.heap vs runs ∧ ParityRuns xs all ∧
      runs = all.filter (fun r => decide (r.1 = .bool false)) ∧
      ∀ r ∈ runs, r.1 = .bool false ∧ r.2 ≠ [] ∧ ∀ x ∈ r.2, ∃ n, x = .int n ∧ n % 2 = 1 := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := odd_runs_call k pa xs c st ha hfuel
  have hfil : (evenRuns xs).filter (fun r => !r.1.truthy) = (evenRuns xs).filter (fun r => decide (r.1 = .bool false)) := by
    apply List.filter_congr
    intro r hr
    have hne := chunkRuns_ne_nil _ r hr
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨n, -, hk⟩ := evenRuns_mem xs r hr x hx
    rw [hk]
    cases (n % 2 == 0) <;> simp [Value.truthy]
  refine ⟨_, st', vs, evenRuns xs, _, hrun, ho, hva, hR, evenRuns_parity xs, hfil, ?_⟩
  intro r hr
  rw [hfil] at hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  have hk0 : r.1 = .bool false := by simpa using hr2
  refine ⟨hk0, chunkRuns_ne_nil _ r hr1, fun x hx => ?_⟩
  obtain ⟨n, hxn, hk⟩ := evenRuns_mem xs r hr1 x hx
  refine ⟨n, hxn, ?_⟩
  rw [hk0] at hk
  simp only [Value.bool.injEq] at hk
  have : ¬ (n % 2 = 0) := by intro h0; simp [h0] at hk
  omega

end SpinelSem.Specs.ChunkSelect
