import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceMap
import SpinelSem.SliceMapLemmas
import SpinelSem.Specs.SliceEach

/-!
# tests/programs/slice_map.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceMap.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceMap.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceMap.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceMap

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_map.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceMap.program =
      { stdout := "[2, 1, 3]\n[]\n[[1, 2, 5], [4, 6]]\n[[7, 7], [9, 9, 9]]\n[[5], [1, 2], [2, 3]]\n[3, 2]\n[1, 5]\n[2, 2]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階65: `chunk_while`・`slice_when` の Enumerator の `map`・`select`・`reject`・`to_a`・`filter_map`

`%chunk_while_e`・`%slice_when_e` が組の配列と Enumerator を作ること（`arr_slice_enumr`）と、その Enumerator の各メソッドが
区切りの配列を順に渡して集めること（`SliceMapLemmas.lean` の `enumr_slice_map` など）を組み合わせる。区切りのモデルは段階61 の
`equalRuns`（`chunk_while { |a, b| a == b }`）と段階62 の `ascRuns`（`slice_when { |a, b| b <= a }`）。
-/

open SpinelSem.Specs.SliceEach (equalRuns ascRuns leVal ascRuns_maxLen_spec equalRuns_contents)

/-- slice_map.rb のメソッド表。 -/
def smMs : Methods :=
  [SliceMap.«run_lengths», SliceMap.«long_ascents», SliceMap.«repeated_runs», SliceMap.«ascents_of», SliceMap.«repeat_counts»]

theorem smMs_free : EnumrFree smMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem smMs_nodef (f : String) (hf : f ∈ ["Enumerator#map&", "Enumerator#select&", "Enumerator#reject&", "Enumerator#to_a",
    "Enumerator#filter_map&", "Enumerator#%each_pack&", "Array#%chunk_while_y&", "Array#%slice_when_y&",
    "Array#%chunk_while_p&", "Array#%slice_when_p&", "Array#%chunk_while_e", "Array#%slice_when_e", procCallName]) :
    NoDef smMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem smMs_nodef_slice (inv : Bool) : NoDef smMs (blockName (methodKey "Array" (sliceYName inv))) ∧
    NoDef smMs (blockName (methodKey "Array" (slicePName inv))) ∧ NoDef smMs (methodKey "Array" (sliceEName inv)) := by
  cases inv <;> exact ⟨smMs_nodef _ (by simp [blockName, methodKey, sliceYName, chunkWhileYName, sliceWhenYName]),
    smMs_nodef _ (by simp [blockName, methodKey, slicePName, chunkWhilePName, sliceWhenPName]),
    smMs_nodef _ (by simp [methodKey, sliceEName, chunkWhileEName, sliceWhenEName])⟩

/-- `xs.chunk_while { |a, b| ... }`・`xs.slice_when { |a, b| ... }` の Proc のオブジェクト（本体 `pbody`）。 -/
def smProc (pbody : Expr) (pa0 : Nat) : HeapObj := .proc false ["a", "b"] pbody (procEnv [("xs", Value.ref "Array" pa0)] [])

/-- Enumerator を作ったあとのヒープ: Proc、組の配列 `[xs, Proc]`、Enumerator のインスタンス変数の表。 -/
def smHeap (pbody : Expr) (H : Heap) (pa0 : Nat) (fs : List (String × Value)) : Heap :=
  H ++ [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" H.length], HeapObj.fields fs]

/-- Proc を Integer `m`・`n` で呼んだときのローカル変数。 -/
abbrev procArgsEnv (pa0 : Nat) (m n : Int) (H : Heap) : Env :=
  bindParams (procEnv [("xs", Value.ref "Array" pa0)] []) ["a", "b"] (yieldArgs ["a", "b"] [.int m, .int n] H)

/-- Proc の本体 `pbody` が、Integer どうしで状態を変えずに `g` の値を返すこと。 -/
def ProcOk (pbody : Expr) (g : Value → Value → Bool) : Prop :=
  pbody.hasProcRet = false ∧ ∀ (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int),
    denote (table smMs k') pbody c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.ok (.bool (g (.int m) (.int n))), { s with env := procArgsEnv pa0 m n s.heap })

/-- `a == b`（`chunk_while { |a, b| a == b }` の Proc）。 -/
theorem eqProc_ok : ProcOk (.binop .eq (.var "a") (.var "b")) (fun a b => decide (a = b)) := by
  refine ⟨rfl, fun pa0 k' c' s m n => ?_⟩
  simp [denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_eq]

/-- `b <= a`（`slice_when { |a, b| b <= a }` の Proc）。 -/
theorem leProc_ok : ProcOk (.binop .le (.var "b") (.var "a")) leVal := by
  refine ⟨rfl, fun pa0 k' c' s m n => ?_⟩
  simp [leVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_le]

/-- `proc { |a, b| pbody }` を作る: Proc をヒープの末尾に足す。 -/
theorem sm_procM (pbody : Expr) (pa0 : Nat) (c : Ctx) (st : St) :
    procM false ["a", "b"] [] pbody c { st with env := [("xs", Value.ref "Array" pa0)] } =
      (.ok (.ref "Proc" st.heap.length),
        { st with env := [("xs", Value.ref "Array" pa0)], heap := st.heap ++ [smProc pbody pa0] }) := by
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set, smProc]

/-- **`xs.chunk_while { ... }`・`xs.slice_when { ... }` の Enumerator を作る**: 組の配列と Enumerator をヒープの末尾に足し、
Enumerator を返す。その Enumerator について、`enumr_slice_*` の前提（覚えたメソッドと組の配列、Proc の呼び出し）が成り立つ。 -/
theorem sm_slice_enumr (inv : Bool) {pbody : Expr} {g : Value → Value → Bool} (hp : ProcOk pbody g)
    (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env) (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    ∃ fs, dispatch (table smMs (k + 5)) (.ref "Array" pa0) (sliceEName inv) [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [smProc pbody pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := smHeap pbody st.heap pa0 fs }) ∧
      fieldsGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym (sliceYName inv) ∧
      arrGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (smHeap pbody st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ a, a ∈ xs.map Value.int → ∀ x, x ∈ xs.map Value.int → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (smHeap pbody st.heap pa0 fs).length ≤ j) (smHeap pbody st.heap pa0 fs) s.heap →
        table smMs (k' + 1) procCallName [.ref "Proc" st.heap.length, a, x] c' s = (.ok (.bool (g a x)), s)) := by
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [smProc pbody pa0] }
  obtain ⟨-, -, hE⟩ := smMs_nodef_slice inv
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr inv (ms := smMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    smMs_free hE
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, smHeap, L]
  · simpa [smHeap, S1, L] using hfs
  · simp [smHeap, arrGet]
  · have := arrGet_append_list ha [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [smHeap] using this
  · intro a hai x hxi k' c' s _ hu
    obtain ⟨h1, h2, h3⟩ := smMs_nodef procCallName (by simp)
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
    have hH : (smHeap pbody st.heap pa0 fs)[L]? = some (smProc pbody pa0) := by
      simp [smHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [smHeap, L]) hH
    have := table_proc_call (k := k') (c := c') h1 h2 h3 hh (hp.2 pa0 k' c' s m n) hp.1
    simpa using this

/-- 1つの引数 `|r|` のブロック（本体 `body`）の1回: 渡された値を `r` に入れて本体を動かし、その値を返す。 -/
theorem one_blk_step {body : RubyM Value} (c : Ctx) {s : St} {E : Env} {F : List Env} {v w : Value} {H' : Heap}
    (hF : s.frames = E :: F) (hr : List.lookup "r" E = none)
    (hbody : body c { s with env := E.set "r" v, frames := F } = (.ok w, { s with env := E.set "r" v, frames := F, heap := H' })) :
    ∃ E', yieldBlkO ["r"] ["r"] (body c) [v] s = (.ok w, { s with heap := H', frames := E' :: F }) ∧
      List.lookup "r" E' = none ∧ ∀ z, z ≠ "r" → List.lookup z E' = List.lookup z E := by
  refine ⟨restoreVars E ["r"] (E.set "r" v), ?_, ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, hbody, handleO, retToO, excO]
  · exact restoreVars_lookup_none _ hr _ (.inr (by simp))
  · intro z hz
    rw [restoreVars_lookup_notin _ (by simp [hz]), lookup_set_ne _ _ hz]

/-- 区切りを表す配列の中身を、区切りの列のモデルで読む（新しい番地にあることは忘れる）。 -/
def SliceAt (H : Heap) (vs : List Value) (runs : List (List Value)) : Prop := SliceAtF 0 H vs runs

theorem SliceAtF.toSliceAt {lo : Nat} {H : Heap} {vs : List Value} {runs : List (List Value)}
    (h : SliceAtF lo H vs runs) : SliceAt H vs runs := by
  refine ⟨h.1, fun j hj hj' => ?_⟩
  obtain ⟨q, h1, -, h3⟩ := h.2 j hj hj'
  exact ⟨q, h1, Nat.zero_le _, h3⟩

/-- Enumerator を作るまでのヒープは、呼び出す前からある番地を変えない。 -/
theorem smHeap_upd (pbody : Expr) (H : Heap) (pa0 : Nat) (fs : List (String × Value)) :
    HeapUpd (fun j => H.length ≤ j) H (smHeap pbody H pa0 fs) := by
  have := HeapUpd.append (fun j => H.length ≤ j) H
    [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" H.length], HeapObj.fields fs]
  simpa [smHeap] using this

/-- **`map` で区切りから値を作るメソッドの仕様の骨組み**: `xs.chunk_while { |a, b| pbody }.map { |r| body }`
（`slice_when` も同じ）の値は新しい配列で、中身は区切りごとに `f` を当てたもの。前提は、ブロックの本体が状態を変えずに `f` の値を返すこと。 -/
theorem sm_slice_map (inv : Bool) {pbody : Expr} {g : Value → Value → Bool} (hp : ProcOk pbody g)
    {body : RubyM Value} {f : List Value → Value} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (q : Nat) (run : List Value), arrGet s.heap q = some run →
      List.lookup "r" s.env = some (.ref "Array" q) → body c s = (.ok (f run), s)) :
    ∃ st', (do
        sendBlock (table smMs (k + 5)) (← dispatch (table smMs (k + 5)) (← var "xs") (sliceEName inv)
          [← procM false ["a", "b"] [] pbody]) "map" [] (blockM ["r"] ["r"] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) = some ((sliceRuns (sliceCut inv g) (xs.map .int)).map f) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [sm_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := sm_slice_enumr inv hp k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
  let L := st.heap.length
  let H := smHeap pbody st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, smHeap, L]
  let ys : List Value := xs.map .int
  let runs := sliceRuns (sliceCut inv g) ys
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧
    (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none) ∧ vs = (runs.take i).map f
  obtain ⟨hn0, hn1, -⟩ := smMs_nodef_slice inv
  have hmap := enumr_slice_map inv (ms := smMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (g := g) (smMs_nodef _ (by simp)) (smMs_nodef _ (by simp)) hn0 hn1 hfs hrecv hmeth hw ha'
    (by simp [ys]; omega) hcall
    (yieldBlkO ["r"] ["r"] (body c)) (St.mk E0 st.out H (E0 :: F0)) J rfl
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0]⟩, by simp⟩ (by
      intro i hi vs s v ⟨ho, ⟨E, hF, hEr⟩, hvs⟩ _ _ ⟨hi', q, hvq, _, hq⟩
      subst hvq
      obtain ⟨E', hy, hEr', -⟩ := one_blk_step (body := body) (H' := s.heap) c hF hEr
        (hbody _ q runs[i] hq (by dsimp only; rw [lookup_set_self]))
      refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEr'⟩, ?_⟩
      subst hvs
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append]
      rfl)
  obtain ⟨vs, s', hrun, he', hvl, hva, hu, ho, ⟨E, hF, -⟩, hvs⟩ := hmap
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  try simp only [show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
  rw [hHl] at hcb hva
  refine ⟨_, hcb, ho, ?_, ?_⟩
  · rw [hva, hvs, List.take_of_length_le (Nat.le_refl _)]
  · exact (smHeap_upd pbody st.heap pa0 fs).trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- **`select` で区切りを選ぶメソッドの仕様の骨組み**: `xs.chunk_while { |a, b| pbody }.select { |r| body }`（`slice_when` も同じ）の
値は新しい配列で、中身は区切りのうちブロックの値が truthy（`sel` が true）になるもの。`f` は `select`・`filter`・`find_all`。 -/
theorem sm_slice_select (inv : Bool) {pbody : Expr} {g : Value → Value → Bool} (hp : ProcOk pbody g) {f : String}
    (htgt : builtinEnumTarget? (blockName ("Enumerator#" ++ f)) = some (enumMethod "Enumerator" f [] [] (enumrSelBody f), true))
    (hms : NoDef smMs (blockName ("Enumerator#" ++ f))) (hpc : ¬ blockName ("Enumerator#" ++ f) = procCallName)
    (hf : (f = "initialize") = False)
    {body : RubyM Value} {sel : List Value → Bool} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (q : Nat) (run : List Value), arrGet s.heap q = some run →
      List.lookup "r" s.env = some (.ref "Array" q) → ∃ w, body c s = (.ok w, s) ∧ w.truthy = sel run) :
    ∃ st', (do
        sendBlock (table smMs (k + 5)) (← dispatch (table smMs (k + 5)) (← var "xs") (sliceEName inv)
          [← procM false ["a", "b"] [] pbody]) f [] (blockM ["r"] ["r"] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        SliceAt st'.heap vs ((sliceRuns (sliceCut inv g) (xs.map .int)).filter sel)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [sm_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := sm_slice_enumr inv hp k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) hf]
  try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
  let L := st.heap.length
  let H := smHeap pbody st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, smHeap, L]
  let ys : List Value := xs.map .int
  let runs := sliceRuns (sliceCut inv g) ys
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none)
  obtain ⟨hn0, hn1, -⟩ := smMs_nodef_slice inv
  have hsel := enumr_slice_select inv (ms := smMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (g := g) (sel := sel) htgt hms hpc (smMs_nodef _ (by simp)) hn0 hn1 hfs hrecv hmeth hw ha'
    (by simp [ys]; omega) hcall
    (yieldBlkO ["r"] ["r"] (body c)) (St.mk E0 st.out H (E0 :: F0)) I rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
      intro i hi s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
      subst hvq
      obtain ⟨w, hw1, hw2⟩ := hbody (St.mk (E.set "r" (.ref "Array" q)) s.out s.heap F0) q runs[i] hq
        (by dsimp only; rw [lookup_set_self])
      obtain ⟨E', hy, hEr', -⟩ := one_blk_step (body := body) (H' := s.heap) c hF hEr hw1
      exact ⟨w, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEr'⟩⟩, hw2⟩)
  obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hva, hR, hu⟩ := hsel
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  rw [hHl] at hcb hva hR
  refine ⟨_, hcb, ho, ⟨vs, hva, SliceAtF.toSliceAt hR⟩, ?_⟩
  exact (smHeap_upd pbody st.heap pa0 fs).trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- **`reject` で区切りを除くメソッドの仕様の骨組み**: `xs.chunk_while { |a, b| pbody }.reject { |r| body }`（`slice_when` も同じ）の
値は新しい配列で、中身は区切りのうちブロックの値が truthy にならない（`sel` が false の）もの。 -/
theorem sm_slice_reject (inv : Bool) {pbody : Expr} {g : Value → Value → Bool} (hp : ProcOk pbody g)
    {body : RubyM Value} {sel : List Value → Bool} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (q : Nat) (run : List Value), arrGet s.heap q = some run →
      List.lookup "r" s.env = some (.ref "Array" q) → ∃ w, body c s = (.ok w, s) ∧ w.truthy = sel run) :
    ∃ st', (do
        sendBlock (table smMs (k + 5)) (← dispatch (table smMs (k + 5)) (← var "xs") (sliceEName inv)
          [← procM false ["a", "b"] [] pbody]) "reject" [] (blockM ["r"] ["r"] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        SliceAt st'.heap vs ((sliceRuns (sliceCut inv g) (xs.map .int)).filter (fun r => !sel r))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [sm_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := sm_slice_enumr inv hp k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
  let L := st.heap.length
  let H := smHeap pbody st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, smHeap, L]
  let ys : List Value := xs.map .int
  let runs := sliceRuns (sliceCut inv g) ys
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none)
  obtain ⟨hn0, hn1, -⟩ := smMs_nodef_slice inv
  have hsel := enumr_slice_reject inv (ms := smMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (g := g) (sel := sel) (smMs_nodef _ (by simp)) (smMs_nodef _ (by simp)) hn0 hn1 hfs hrecv hmeth hw ha'
    (by simp [ys]; omega) hcall
    (yieldBlkO ["r"] ["r"] (body c)) (St.mk E0 st.out H (E0 :: F0)) I rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
      intro i hi s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
      subst hvq
      obtain ⟨w, hw1, hw2⟩ := hbody (St.mk (E.set "r" (.ref "Array" q)) s.out s.heap F0) q runs[i] hq
        (by dsimp only; rw [lookup_set_self])
      obtain ⟨E', hy, hEr', -⟩ := one_blk_step (body := body) (H' := s.heap) c hF hEr hw1
      exact ⟨w, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEr'⟩⟩, hw2⟩)
  obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hva, hR, hu⟩ := hsel
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  rw [hHl] at hcb hva hR
  refine ⟨_, hcb, ho, ⟨vs, hva, SliceAtF.toSliceAt hR⟩, ?_⟩
  exact (smHeap_upd pbody st.heap pa0 fs).trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- **`filter_map` で区切りから値を作って選ぶメソッドの仕様の骨組み**: `xs.chunk_while { |a, b| pbody }.filter_map { |r| body }`
（`slice_when` も同じ）の値は新しい配列で、中身は区切りごとに `f` を当てた値のうち truthy なもの。前提は、ブロックの本体が
状態を変えずに `f` の値を返すこと。 -/
theorem sm_slice_filter_map (inv : Bool) {pbody : Expr} {g : Value → Value → Bool} (hp : ProcOk pbody g)
    {body : RubyM Value} {f : List Value → Value} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (q : Nat) (run : List Value), arrGet s.heap q = some run →
      List.lookup "r" s.env = some (.ref "Array" q) → body c s = (.ok (f run), s)) :
    ∃ st', (do
        sendBlock (table smMs (k + 5)) (← dispatch (table smMs (k + 5)) (← var "xs") (sliceEName inv)
          [← procM false ["a", "b"] [] pbody]) "filter_map" [] (blockM ["r"] ["r"] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) =
        some (((sliceRuns (sliceCut inv g) (xs.map .int)).map f).filter Value.truthy) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
  rw [sm_procM]
  simp only [bindO_ok]
  obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := sm_slice_enumr inv hp k pa0 xs c st [("xs", Value.ref "Array" pa0)] ha
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
  let L := st.heap.length
  let H := smHeap pbody st.heap pa0 fs
  have hHl : H.length = L + 3 := by simp [H, smHeap, L]
  let ys : List Value := xs.map .int
  let runs := sliceRuns (sliceCut inv g) ys
  let E0 : Env := [("xs", Value.ref "Array" pa0)]
  let F0 := st.frames
  let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧
    (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none) ∧ vs = ((runs.take i).map f).filter Value.truthy
  obtain ⟨hn0, hn1, -⟩ := smMs_nodef_slice inv
  have hmap := enumr_slice_filter_map inv (ms := smMs) (k := k) (a := L + 2) (w := L + 1) (b := pa0) (p := L) (c := c) (h := H)
    (ys := ys) (g := g) (smMs_nodef _ (by simp)) (smMs_nodef _ (by simp)) hn0 hn1 hfs hrecv hmeth hw ha'
    (by simp [ys]; omega) hcall
    (yieldBlkO ["r"] ["r"] (body c)) (St.mk E0 st.out H (E0 :: F0)) J rfl
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0]⟩, by simp⟩ (by
      intro i hi vs s v ⟨ho, ⟨E, hF, hEr⟩, hvs⟩ _ _ ⟨hi', q, hvq, _, hq⟩
      subst hvq
      obtain ⟨E', hy, hEr', -⟩ := one_blk_step (body := body) (H' := s.heap) c hF hEr
        (hbody _ q runs[i] hq (by dsimp only; rw [lookup_set_self]))
      refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEr'⟩, ?_⟩
      subst hvs
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append, List.filter_append]
      simp only [runs]
      by_cases ht : (f (sliceRuns (sliceCut inv g) ys)[i]).truthy = true
      · simp [ht]
      · simp [ht])
  obtain ⟨vs, s', hrun, he', hvl, hva, hu, ho, ⟨E, hF, -⟩, hvs⟩ := hmap
  have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
  rw [hHl] at hcb hva
  refine ⟨_, hcb, ho, ?_, ?_⟩
  · rw [hva, hvs, List.take_of_length_le (Nat.le_refl _)]
  · exact (smHeap_upd pbody st.heap pa0 fs).trans (HeapUpd.mono (fun j hj => by omega) hu)

/-! ### メソッドごとの仕様 -/

open SpinelSem.Specs.SliceEach (noCut_leVal)

/-- `r.size` のブロックの本体: 状態を変えずに配列の長さを返す。 -/
theorem size_body (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do dispatch (table smMs k) (← var "r") "size" [] : RubyM Value) c s = (.ok (.int run.length), s) := by
  simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq]

/-- `r.size >= 2` のブロックの本体。 -/
theorem size_ge2_body (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do binop .ge (← dispatch (table smMs k) (← var "r") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (2 ≤ run.length))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) ≥ 2) = decide (2 ≤ run.length) := by
    by_cases h2 : 2 ≤ run.length
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-- `r.size < 2` のブロックの本体。 -/
theorem size_lt2_body (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do binop .lt (← dispatch (table smMs k) (← var "r") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (run.length < 2))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) < 2) = decide (run.length < 2) := by
    by_cases h2 : run.length < 2
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-- 区切りの中身を Integer の列で読む: どの区切りも `xs` の連続した空でない部分 `seg` で、となりどうしが `P` を満たす。 -/
theorem sliceRuns_seg {cut : Value → Value → Bool} {P : Int → Int → Prop}
    (hP : ∀ a b : Int, NoCut cut (.int a) (.int b) → P a b) (xs : List Int) :
    ∀ r ∈ sliceRuns cut (xs.map .int), ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ seg ≠ [] ∧ AdjAll P seg := by
  intro r hr
  obtain ⟨l, m, hlm⟩ := sliceRuns_infix _ _ r hr
  have hadr := sliceRuns_adj _ _ r hr
  have hne := sliceRuns_ne_nil _ _ r hr
  obtain ⟨l1, rest, hxs, hl1, hrest⟩ := List.map_eq_append_iff.1 (by rw [List.append_assoc] at hlm; exact hlm)
  obtain ⟨seg, m1, hrest', hseg, hm1⟩ := List.map_eq_append_iff.1 hrest
  subst hseg
  refine ⟨l1, seg, m1, by rw [hxs, hrest']; simp, rfl, by simpa using hne, ?_⟩
  exact adjAll_imp (fun x y h => hP x y h) _ ((adjAll_map _ _ _).1 hadr)

theorem equalRuns_seg (xs : List Int) :
    ∀ r ∈ equalRuns xs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ seg ≠ [] ∧ AdjAll (· = ·) seg :=
  sliceRuns_seg (fun a b h => by simpa [NoCut, sliceCut] using h) xs

theorem ascRuns_seg (xs : List Int) :
    ∀ r ∈ ascRuns xs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ seg ≠ [] ∧ AdjAll (· < ·) seg :=
  sliceRuns_seg (fun a b h => (noCut_leVal a b).1 h) xs

/-- **`run_lengths` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、`xs.chunk_while { |a, b| a == b }.map { |r| r.size }` は
新しい配列を返し、その中身は、同じ値が続く区切り（`equalRuns xs`）の長さを順に並べたもの。出力は変えず、呼び出す前からある
ヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem run_lengths_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table smMs (k + 6) "run_lengths" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((equalRuns xs).map (fun r => .int r.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table smMs (k + 5)) SliceMap.«run_lengths».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((equalRuns xs).map (fun r => .int r.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceMap.Code.«run_lengths_eq»]
    exact sm_slice_map true eqProc_ok (f := fun r => .int r.length) k pa xs c st ha hfuel
      (fun s q run hq hv => size_body (k + 5) c hq hv)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceMap.«run_lengths») rfl rfl hb, ho, hq, hu⟩

/-- **`run_lengths` の仕様**（区切りのモデルを使わない形。ランレングス）: 返す配列の中身は正の Integer の列 `ns` で、`xs` を
長さ `ns` の連続した部分に順に分けると、どの部分も同じ値だけが並ぶ。とくに `ns` の和は `xs` の要素の数。 -/
theorem run_lengths_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ns : List Nat) (segs : List (List Int)),
      table smMs (k + 6) "run_lengths" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some (ns.map (fun n => .int n)) ∧ ns = segs.map List.length ∧ segs.flatten = xs ∧
      (∀ seg ∈ segs, seg ≠ [] ∧ AdjAll (· = ·) seg) ∧ ns.sum = xs.length ∧ ∀ n ∈ ns, 0 < n := by
  obtain ⟨st', hrun, ho, hva, -⟩ := run_lengths_call k pa xs c st ha hfuel
  have hseg := equalRuns_seg xs
  -- 区切りを Integer の列に読み直す
  have key : ∀ L : List (List Value), (∀ r ∈ L, ∃ seg : List Int, r = seg.map .int ∧ seg ≠ [] ∧ AdjAll (· = ·) seg) →
      ∃ segs : List (List Int), L = segs.map (List.map .int) ∧ ∀ seg ∈ segs, seg ≠ [] ∧ AdjAll (· = ·) seg := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons r L ih =>
      obtain ⟨seg, hr, hne, had⟩ := hL r (by simp)
      obtain ⟨segs, hL', hs⟩ := ih (fun r' h => hL r' (by simp [h]))
      refine ⟨seg :: segs, by simp [hr, hL'], ?_⟩
      intro s hs'
      simp only [List.mem_cons] at hs'
      rcases hs' with rfl | h
      · exact ⟨hne, had⟩
      · exact hs s h
  obtain ⟨segs, hL, hsegs⟩ := key (equalRuns xs) (fun r hr => by
    obtain ⟨_, seg, _, _, h1, h2, h3⟩ := hseg r hr; exact ⟨seg, h1, h2, h3⟩)
  have hflat : segs.flatten = xs := by
    have h1 := sliceRuns_flatten (sliceCut true (fun a b => decide (a = b))) (xs.map .int)
    have h2 : (equalRuns xs).flatten = (segs.flatten).map .int := by rw [hL]; simp [List.map_flatten]
    have h3 : (segs.flatten).map Value.int = xs.map Value.int := by rw [← h2]; exact h1
    exact (List.map_inj_right (fun a b h => by cases h; rfl)).1 h3
  refine ⟨_, st', segs.map List.length, segs, hrun, ho, ?_, rfl, hflat, hsegs, ?_, ?_⟩
  · rw [hva, hL]; simp [Function.comp_def]
  · rw [← hflat, List.length_flatten]
  · intro n hn
    obtain ⟨seg, hs, rfl⟩ := List.mem_map.1 hn
    exact List.length_pos_iff.2 (hsegs seg hs).1

/-- **`long_ascents` の呼び出しの仕様**: `xs.slice_when { |a, b| b <= a }.select { |r| r.size >= 2 }` は新しい配列を返し、その中身は、
増えていく区切り（`ascRuns xs`）のうち長さが2以上のものを順に並べたもの。 -/
theorem long_ascents_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table smMs (k + 6) "long_ascents" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        SliceAt st'.heap vs ((ascRuns xs).filter (fun r => decide (2 ≤ r.length)))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table smMs (k + 5)) SliceMap.«long_ascents».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧
        SliceAt S2.heap vs ((ascRuns xs).filter (fun r => decide (2 ≤ r.length)))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceMap.Code.«long_ascents_eq»]
    exact sm_slice_select false leProc_ok (f := "select") builtinEnumTarget_enumrSelect
      (smMs_nodef _ (by simp [blockName])) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s q run hq hv => ⟨_, size_ge2_body (k + 5) c hq hv, by by_cases h : 2 ≤ run.length <;> simp [Value.truthy, h]⟩)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceMap.«long_ascents») rfl rfl hb, ho, hq, hu⟩

/-- **`long_ascents` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は配列の列で、どれも `xs` の連続した部分 `seg` を
並べたもので、`seg` は長さが2以上で狭義に増えていく。しかも、増えていく区切り全体のうち長さが2以上のものを順にすべて集めたもの。 -/
theorem long_ascents_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (List Value)),
      table smMs (k + 6) "long_ascents" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ SliceAt st'.heap vs runs ∧
      runs = (ascRuns xs).filter (fun r => decide (2 ≤ r.length)) ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· < ·) seg := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := long_ascents_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, _, hrun, ho, hva, hR, rfl, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  obtain ⟨l, seg, m, h1, h2, -, h4⟩ := ascRuns_seg xs r hr1
  subst h2
  exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4⟩

/-- **`repeated_runs` の呼び出しの仕様**: `xs.chunk_while { |a, b| a == b }.reject { |r| r.size < 2 }` は新しい配列を返し、その中身は、
同じ値が続く区切り（`equalRuns xs`）のうち長さが2未満でないものを順に並べたもの。 -/
theorem repeated_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table smMs (k + 6) "repeated_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧
        SliceAt st'.heap vs ((equalRuns xs).filter (fun r => !decide (r.length < 2)))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table smMs (k + 5)) SliceMap.«repeated_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧
        SliceAt S2.heap vs ((equalRuns xs).filter (fun r => !decide (r.length < 2)))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceMap.Code.«repeated_runs_eq»]
    exact sm_slice_reject true eqProc_ok k pa xs c st ha hfuel
      (fun s q run hq hv => ⟨_, size_lt2_body (k + 5) c hq hv, by by_cases h : run.length < 2 <;> simp [Value.truthy, h]⟩)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceMap.«repeated_runs») rfl rfl hb, ho, hq, hu⟩

/-- **`repeated_runs` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は、どれも `xs` の連続した部分で、長さが2以上、
同じ値だけが並ぶもの。しかも、同じ値が続く区切り全体のうち長さが2以上のものを順にすべて集めたもの。 -/
theorem repeated_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (List Value)),
      table smMs (k + 6) "repeated_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ SliceAt st'.heap vs runs ∧
      runs = (equalRuns xs).filter (fun r => decide (2 ≤ r.length)) ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· = ·) seg := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := repeated_runs_call k pa xs c st ha hfuel
  have hfil : (equalRuns xs).filter (fun r => !decide (r.length < 2)) = (equalRuns xs).filter (fun r => decide (2 ≤ r.length)) := by
    apply List.filter_congr
    intro r _
    by_cases h : r.length < 2
    · have : ¬ 2 ≤ r.length := by omega
      simp [h, this]
    · have : 2 ≤ r.length := by omega
      simp [h, this]
  refine ⟨_, st', vs, _, hrun, ho, hva, by rw [← hfil]; exact hR, rfl, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  obtain ⟨l, seg, m, h1, h2, -, h4⟩ := equalRuns_seg xs r hr1
  subst h2
  exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4⟩

/-- `r.size if r.size >= 2` の値: 長さが2以上なら長さ、そうでなければ nil。 -/
def longSize (r : List Value) : Value := if 2 ≤ r.length then .int r.length else .nil

/-- **`repeat_counts` の呼び出しの仕様**: `xs.chunk_while { |a, b| a == b }.filter_map { |r| r.size if r.size >= 2 }` は
新しい配列を返し、その中身は、同じ値が続く区切りに `longSize` を当てた値のうち truthy なもの。 -/
theorem repeat_counts_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table smMs (k + 6) "repeat_counts" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) = some (((equalRuns xs).map longSize).filter Value.truthy) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table smMs (k + 5)) SliceMap.«repeat_counts».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 3) = some (((equalRuns xs).map longSize).filter Value.truthy) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceMap.Code.«repeat_counts_eq»]
    exact sm_slice_filter_map true eqProc_ok (f := longSize) k pa xs c st ha hfuel (fun s q run hq hv => by
      have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
      by_cases h2 : 2 ≤ run.length
      · have : (2 : Int) ≤ run.length := by omega
        simp [longSize, h2, this, hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit,
          binop_run, evalBinOp, intBinOp, liftE, Value.truthy]
      · have : ¬ (2 : Int) ≤ run.length := by omega
        simp [longSize, h2, this, hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit,
          binop_run, evalBinOp, intBinOp, liftE, Value.truthy])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceMap.«repeat_counts») rfl rfl hb, ho, hq, hu⟩

theorem filter_map_longSize (L : List (List Value)) :
    (L.map longSize).filter Value.truthy = (L.filter (fun r => decide (2 ≤ r.length))).map (fun r => .int r.length) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    by_cases h : 2 ≤ r.length
    · simp [longSize, h, ih, Value.truthy, List.filter_cons]
    · simp [longSize, h, ih, Value.truthy, List.filter_cons]

/-- **`repeat_counts` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は、同じ値が続く区切りのうち長さが2以上のものの長さを
順に並べたもの。どの長さも、`xs` の連続した部分で同じ値だけが並ぶもの `seg` の長さ（2以上）。 -/
theorem repeat_counts_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (runs : List (List Value)),
      table smMs (k + 6) "repeat_counts" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some (runs.map (fun r => .int r.length)) ∧
      runs = (equalRuns xs).filter (fun r => decide (2 ≤ r.length)) ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· = ·) seg := by
  obtain ⟨st', hrun, ho, hva, -⟩ := repeat_counts_call k pa xs c st ha hfuel
  refine ⟨_, st', _, hrun, ho, by rw [hva, filter_map_longSize], rfl, ?_⟩
  intro r hr
  obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
  obtain ⟨l, seg, m, h1, h2, -, h4⟩ := equalRuns_seg xs r hr1
  subst h2
  exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4⟩

/-- **`ascents_of` の呼び出しの仕様**: `e = xs.slice_when { |a, b| b <= a }; e.to_a` は新しい配列を返し、その中身は、増えていく区切り
（`ascRuns xs`）を順に並べたもの（Enumerator を変数に入れてから `to_a` で回す形）。 -/
theorem ascents_of_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table smMs (k + 6) "ascents_of" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ SliceAt st'.heap vs (ascRuns xs)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table smMs (k + 5)) SliceMap.«ascents_of».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ SliceAt S2.heap vs (ascRuns xs)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceMap.Code.«ascents_of_eq»]
    simp only [SliceMap.Code.«ascents_of», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ :=
      sm_slice_enumr false leProc_ok k pa xs c st [("xs", Value.ref "Array" pa)] ha
    simp only [sliceEName, sliceWhenEName, Bool.false_eq_true, ↓reduceIte] at hd
    rw [hd]
    simp only [bindO_ok, assign_run, var_run]
    let L := st.heap.length
    let H := smHeap (.binop .le (.var "b") (.var "a")) st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, smHeap, L]
    have he : List.lookup "e" (Env.set [("xs", Value.ref "Array" pa)] "e" (.ref "Enumerator" (st.heap.length + 2))) =
        some (.ref "Enumerator" (st.heap.length + 2)) := lookup_set_self _ _ _
    simp only [he]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    obtain ⟨hn0, hn1, -⟩ := smMs_nodef_slice false
    obtain ⟨vs, s', hrun, -, ho, hva, hR, hu⟩ := enumr_slice_to_a false (ms := smMs) (k := k) (a := L + 2) (w := L + 1)
      (b := pa) (p := L) (c := c) (h := H) (ys := xs.map .int) (g := leVal) (f := "to_a") builtinEnumTarget_enumrToA
      (smMs_nodef _ (by simp)) (by decide) (smMs_nodef _ (by simp)) hn0 hn1 hfs hrecv hmeth hw ha'
      (by simp; omega) hcall
      { st with env := Env.set [("xs", Value.ref "Array" pa)] "e" (.ref "Enumerator" (st.heap.length + 2)), heap := H } rfl
    rw [hHl] at hrun hva hR
    refine ⟨s', hrun, ho, ⟨vs, hva, SliceAtF.toSliceAt hR⟩, ?_⟩
    exact (smHeap_upd _ st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceMap.«ascents_of») rfl rfl hb, ho, hq, hu⟩

/-- **`ascents_of` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は配列の列で、どれも `xs` の連続した空でない部分で
狭義に増えていくもの。それらをつなぐと `xs` に戻る。 -/
theorem ascents_of_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (List Value)),
      table smMs (k + 6) "ascents_of" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ SliceAt st'.heap vs runs ∧ runs.flatten = xs.map .int ∧
      ∀ r ∈ runs, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ seg ≠ [] ∧ AdjAll (· < ·) seg := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := ascents_of_call k pa xs c st ha hfuel
  exact ⟨_, st', vs, _, hrun, ho, hva, hR, sliceRuns_flatten _ _, ascRuns_seg xs⟩

end SpinelSem.Specs.SliceMap
