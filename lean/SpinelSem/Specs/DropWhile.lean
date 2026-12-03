import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DropWhile
import SpinelSem.DropWhileLemmas
import SpinelSem.Specs.AllNoneIndex
import SpinelSem.Specs.EnumrPartition

/-!
# tests/programs/drop_while.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DropWhile.Code.<メソッド名>`）と、
それが評価器と一致すること（`DropWhile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DropWhile.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DropWhile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/drop_while.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DropWhile.program =
      { stdout := "[5, 7]\n[5, 7]\n[]\n[3, 9]\n[]\n[1, 2]\n[0, 5, -2]\n[]\n[[4], [3, 6]]\n[[3], [2], [1]]\n[4, 5, 6, 7, 8, 9, 10]\n[2, 3, 4, 5, 6, 7, 8, 9, 10]\n[[false, [2, 4]], [true, [5]]]\n[[3, 4], [0, 1]]\n[1, 2, 3]\n[1, 2, 3]\n[5, 2]\n[1]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階68: `take_while`・`drop_while`

`over_prefix`・`after_over` は組み込みの Array の `take_while`・`drop_while`（`DropWhileLemmas.lean` の `arr_take_while_call`・
`arr_drop_while_call`）に、段階54 のブロックの補題 `gt_block` を渡す。`from_non_positive` は配列の `each` の Enumerator の
`drop_while`（`enumr_arr_drop_while`）、`runs_from_short` は `slice_when` の Enumerator の `drop_while`
（`enumr_slice_drop_while_v`）を使う。区切りのモデルは段階62 の `ascRuns`。
-/

open SpinelSem.Specs.ArrFindAny (gtv gt_block)
open SpinelSem.Specs.AllNoneIndex (gtv_comp)
open SpinelSem.Specs.EnumrPartition (posVal gt0_body blk_step1)
open SpinelSem.Specs.SliceEach (ascRuns leVal)
open SpinelSem.Specs.SliceMap (smProc smHeap sm_procM SliceAt smHeap_upd procArgsEnv)

/-- drop_while.rb のメソッド表。 -/
def dwMs : Methods :=
  [DropWhile.«over_prefix», DropWhile.«after_over», DropWhile.«from_non_positive», DropWhile.«runs_from_short»]

theorem dwMs_free : EnumrFree dwMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem dwMs_nodef (f : String) (hf : f ∈ ["Array#take_while&", "Array#drop_while&", "Enumerator#drop_while&",
    "Enumerator#%each_pack&", "Array#%slice_when_y&", "Array#%slice_when_p&", "Array#%slice_when_e", procCallName]) :
    NoDef dwMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-! #### 組み込みの Array の `take_while`・`drop_while` -/

/-- **`over_prefix` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.take_while { |x| x > t }` は、`xs` の先頭から続く `t` より
大きい数（`ns.takeWhile (· > t)`）の新しい配列を返し、ほかの状態は変えない。前提は、要素の数が繰り返しの上限より小さいことと、
Spinel のモードでは `2^63 - 1` より小さいこと。 -/
theorem over_prefix_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    table dwMs (k + 3) "over_prefix" [.ref "Array" b, .int t] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((ns.takeWhile (fun n => decide (n > t))).map .int)] }) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_take_while_call (ms := dwMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) (dwMs_nodef _ (by simp)) rfl ha (by simpa using hfuel)
    (by simpa [c'] using hmode)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table dwMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table dwMs (k + 2)) DropWhile.«over_prefix».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (.ref "Array" st.heap.length),
        { S with heap := st.heap ++ [.arr ((ns.takeWhile (fun n => decide (n > t))).map .int)] }) := by
    rw [DropWhile.Code.«over_prefix_eq»]
    simp only [DropWhile.Code.«over_prefix», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "take_while" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table dwMs (k + 2) (blockName (methodKey "Array" "take_while")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.takeWhile_map, gtv_comp]
  have := table_call (m := DropWhile.«over_prefix») (f := "over_prefix") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`after_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.drop_while { |x| x > t }` は、`xs` の先頭から続く `t` より
大きい数を捨てた残り（`ns.dropWhile (· > t)`）の新しい配列を返し、ほかの状態は変えない。前提は `over_prefix_call` と同じ。 -/
theorem after_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel)
    (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    table dwMs (k + 3) "after_over" [.ref "Array" b, .int t] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr ((ns.dropWhile (fun n => decide (n > t))).map .int)] }) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hcall := arr_drop_while_call (ms := dwMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) (dwMs_nodef _ (by simp)) rfl ha (by simpa using hfuel)
    (by simpa [c'] using hmode)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table dwMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table dwMs (k + 2)) DropWhile.«after_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (.ref "Array" st.heap.length),
        { S with heap := st.heap ++ [.arr ((ns.dropWhile (fun n => decide (n > t))).map .int)] }) := by
    rw [DropWhile.Code.«after_over_eq»]
    simp only [DropWhile.Code.«after_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "drop_while" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table dwMs (k + 2) (blockName (methodKey "Array" "drop_while")) [.ref "Array" b] c' s)
      (st := S) hcall rfl, List.dropWhile_map, gtv_comp]
  have := table_call (m := DropWhile.«after_over») (f := "after_over") (k := k + 2) rfl rfl hb
  rw [this]

/-! #### 配列の `each` の Enumerator の `drop_while` -/

/-- **`from_non_positive` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、`xs.each.drop_while { |x| x > 0 }` は新しい配列を返し、
その中身は `xs` の先頭から続く正の数を捨てた残り（`xs.dropWhile (0 < ·)`）。出力は変えず、呼び出す前からあるヒープのオブジェクトも
変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem from_non_positive_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table dwMs (k + 6) "from_non_positive" [.ref "Array" pa] c st =
        (.ok (.ref "Array" (st.heap.length + 1)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 1) = some ((xs.dropWhile (fun x => decide (0 < x))).map .int) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let ys := xs.map Value.int
  have hys : ys.dropWhile posVal = (xs.dropWhile (fun x => decide (0 < x))).map .int := by
    simp only [ys, List.dropWhile_map]; rfl
  have hb : ∃ S2, denote (table dwMs (k + 5)) DropWhile.«from_non_positive».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 1) = some (ys.dropWhile posVal) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [DropWhile.Code.«from_non_positive_eq»]
    simp only [DropWhile.Code.«from_non_positive», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    obtain ⟨fs, hd, hE⟩ := arr_each_enumr (ms := dwMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := [("xs", Value.ref "Array" pa)] }) dwMs_free
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    obtain ⟨fs', hf', hrecv, hmeth, -, -, -⟩ := hE
    let H := st.heap ++ [HeapObj.fields fs]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧ List.lookup "x" E = none)
    have hdw := enumr_arr_drop_while (k := k) (h := H) (ys := ys) (sel := posVal) dwMs_free (dwMs_nodef _ (by simp)) hf'
      hrecv hmeth (arrGet_append_list ha _) (by simpa [ys] using hfuel)
      (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← lit 0) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
        intro i hi s ⟨ho, ⟨E, hF, hEr⟩⟩ _ _
        have hi' : i < xs.length := by simpa [ys] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        obtain ⟨E', hy, hEr'⟩ := blk_step1 "x" c hF hEr
          (gt0_body c (s := { s with env := E.set "x" ys[i], frames := F0 }) (n := xs[i])
            (by dsimp only; rw [lookup_set_self, hyi]))
        refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, E', rfl, hEr'⟩, ?_⟩
        rw [hyi]
        cases h : posVal (.int xs[i]) <;> rfl)
    obtain ⟨s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hva, hu⟩ := hdw
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    have hHl : H.length = st.heap.length + 1 := by simp [H]
    rw [hHl] at hcb hva
    simp only [show ("Enumerator#" ++ "drop_while") = "Enumerator#drop_while" from rfl]
    refine ⟨_, hcb, ho, hva, ?_⟩
    exact (HeapUpd.append _ _ _).trans (HeapUpd.mono (fun j hj => by simp [H] at hj; omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := DropWhile.«from_non_positive») rfl rfl hb, ho, by rw [hq, hys], hu⟩

/-! #### `slice_when` の Enumerator の `drop_while` -/

/-- `b <= a` の Proc は、Integer どうしで状態を変えずに `leVal` の値を返す（表 `dwMs`）。 -/
theorem leProc_okD (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int) :
    denote (table dwMs k') (.binop .le (.var "b") (.var "a")) c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.ok (.bool (leVal (.int m) (.int n))), { s with env := procArgsEnv pa0 m n s.heap }) := by
  simp [leVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_le]

/-- `xs.slice_when { |a, b| b <= a }` の Enumerator を作る（`EnumrPartition.pm_slice_enumr` を表 `dwMs` で）。 -/
theorem dw_slice_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    let pbody : Expr := .binop .le (.var "b") (.var "a")
    ∃ fs, dispatch (table dwMs (k + 5)) (.ref "Array" pa0) (sliceEName false) [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [smProc pbody pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := smHeap pbody st.heap pa0 fs }) ∧
      fieldsGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym (sliceYName false) ∧
      arrGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (smHeap pbody st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ a, a ∈ xs.map Value.int → ∀ x, x ∈ xs.map Value.int → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (smHeap pbody st.heap pa0 fs).length ≤ j) (smHeap pbody st.heap pa0 fs) s.heap →
        table dwMs (k' + 1) procCallName [.ref "Proc" st.heap.length, a, x] c' s = (.ok (.bool (leVal a x)), s)) := by
  intro pbody
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [smProc pbody pa0] }
  have hE : NoDef dwMs (methodKey "Array" (sliceEName false)) := dwMs_nodef _ (by simp [methodKey, sliceEName, sliceWhenEName])
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := dwMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    dwMs_free hE
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, smHeap, L]
  · simpa [smHeap, S1, L] using hfs
  · simp [smHeap, arrGet]
  · have := arrGet_append_list ha [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [smHeap] using this
  · intro a hai x hxi k' c' s _ hu
    obtain ⟨h1, h2, h3⟩ := dwMs_nodef procCallName (by simp)
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
    have hH : (smHeap pbody st.heap pa0 fs)[L]? = some (smProc pbody pa0) := by
      simp [smHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [smHeap, L]) hH
    have := table_proc_call (k := k') (c := c') h1 h2 h3 hh (leProc_okD pa0 k' c' s m n) rfl
    simpa using this

/-- `r.size >= 2` のブロックの本体（表 `dwMs`）。 -/
theorem size_ge2_bodyD (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do binop .ge (← dispatch (table dwMs k) (← var "r") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (2 ≤ run.length))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) ≥ 2) = decide (2 ≤ run.length) := by
    by_cases h2 : 2 ≤ run.length
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-- **`runs_from_short` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、
`xs.slice_when { |a, b| b <= a }.drop_while { |r| r.size >= 2 }` は新しい配列を返し、その中身は増えていく区切り（`ascRuns xs`）の
うち、先頭から続く長さ2以上のものを捨てた残りの区切りを順に並べたもの。出力は変えず、呼び出す前からあるヒープのオブジェクトも
変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem runs_from_short_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st' vs, table dwMs (k + 6) "runs_from_short" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some vs ∧
      SliceAt st'.heap vs ((ascRuns xs).dropWhile (fun r => decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let pbody : Expr := .binop .le (.var "b") (.var "a")
  have hb : ∃ S2 vs, denote (table dwMs (k + 5)) DropWhile.«runs_from_short».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some vs ∧
      SliceAt S2.heap vs ((ascRuns xs).dropWhile (fun r => decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [DropWhile.Code.«runs_from_short_eq»]
    simp only [DropWhile.Code.«runs_from_short», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := dw_slice_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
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
    have hsel := enumr_slice_drop_while_v false (ms := dwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c)
      (h := H) (ys := xs.map .int) (g := leVal) (sel := fun r => decide (2 ≤ r.length))
      (dwMs_nodef _ (by simp)) (dwMs_nodef _ (by simp)) (dwMs_nodef _ (by simp [blockName, methodKey, sliceYName, sliceWhenYName]))
      (dwMs_nodef _ (by simp [blockName, methodKey, slicePName, sliceWhenPName])) hfs hrecv hmeth hw ha'
      (by simp; omega) (fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases leVal a x <;> rfl⟩)
      (yieldBlkO ["r"] ["r"] ((do binop .ge (← dispatch (table dwMs (k + 5)) (← var "r") "size" []) (← lit 2) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
        subst hvq
        obtain ⟨E', hy, hEr'⟩ := blk_step1 "r" c hF hEr
          (size_ge2_bodyD (k + 5) c (s := { s with env := E.set "r" (.ref "Array" q), frames := F0 }) hq
            (by dsimp only; rw [lookup_set_self]))
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, E', rfl, hEr'⟩, by
          by_cases h2 : 2 ≤ (sliceRuns (sliceCut false leVal) (List.map Value.int xs))[i].length <;> simp [Value.truthy, h2]⟩)
    obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hva, hT, hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hva hT hcb
    refine ⟨_, vs, hcb, ho, hva, Specs.SliceMap.SliceAtF.toSliceAt hT, ?_⟩
    exact (smHeap_upd pbody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, vs, hb, ho, hva, hT, hu⟩ := hb
  exact ⟨_, vs, table_call (m := DropWhile.«runs_from_short») rfl rfl hb, ho, hva, hT, hu⟩

end SpinelSem.Specs.DropWhile
