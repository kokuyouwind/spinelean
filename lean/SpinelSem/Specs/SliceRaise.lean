import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SliceRaise
import SpinelSem.SliceErrLemmas
import SpinelSem.RotateLemmas
import SpinelSem.Specs.SliceMap

/-!
# tests/programs/slice_raise_rotate.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SliceRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`SliceRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SliceRaise.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SliceRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/slice_raise_rotate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SliceRaise.program =
      { stdout := "[3, 2]\n[3, 1]\nerror: negative\n3\n8\n4\n[3, 4, 5, 1, 2]\n[5, 1, 2, 3, 4]\n[2, 3, 1]\n[]\n[1, 2, 3, 4]\n[2, 3, 1]\n[2, 3, 1]\n[3, 1, 2]\n[[3], [1, 2]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階80: `rotate`・`rotate!` と、`chunk_while` のブロックが例外で止まる形

`turn_call`・`turn_spec` は `xs.rotate(k)`（`RotateLemmas.lean` の `arr_rotate_n_run`・`arrRotate_getElem`）、`turn_back_call` は
`ys = xs.rotate(k); ys.rotate!(-k); ys` が `xs` と同じ中身の新しい配列を返すこと（`arrRotate_neg`）。
`run_sizes_call` は `xs.chunk_while { |a, b| raise ArgumentError, "negative" if b < 0; a <= b }.map { |r| r.size }` が、要素がどれも
0 以上なら増えていく区切りの長さの配列を返すこと（段階63 の `enumr_slice_map`）、`run_sizes_raise` は、先頭でない要素に負の数が
あれば、その手前で閉じた区切りを `map` のブロックに渡したあと ArgumentError で止まること（`SliceErrLemmas.lean` の `enumr_slice_map_err`）。
-/

open SpinelSem.Specs.SliceMap (smProc smHeap sm_procM smHeap_upd procArgsEnv one_blk_step)

/-- slice_raise_rotate.rb のメソッド表。 -/
def srMs : Methods := [SliceRaise.«run_sizes», SliceRaise.«print_runs», SliceRaise.«turn», SliceRaise.«turn_back»]

/-! #### `rotate`・`rotate!` -/

/-- **`turn` の呼び出しの仕様**: 配列 `xs`（番地 `b`）と int64 に収まる `n` について、`turn(xs, n)` は `xs` を `n` 回した列
（`arrRotate xs n`）の新しい配列をヒープの末尾に作って返す。元の配列は変えない。 -/
theorem turn_call (k b : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs)
    (hn : inInt64 n = true) :
    table srMs (k + 1) "turn" [.ref "Array" b, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (arrRotate xs n)] }) := by
  have hfb : enumFallback "Array" "rotate" false = false := by decide
  have hs := arr_rotate_n_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("k", .int n)] }) ha hn
  have hb : denote (table srMs k) SliceRaise.«turn».body c
      { st with env := ["xs", "k"].zip [Value.ref "Array" b, .int n] } =
      arraySendO c.mode b "rotate" [.int n] { st with env := [("xs", .ref "Array" b), ("k", .int n)] } := by
    rw [SliceRaise.Code.«turn_eq»]
    simp only [SliceRaise.Code.«turn», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
  rw [hs] at hb
  rw [table_call (m := SliceRaise.«turn») rfl rfl hb]

/-- **`turn` の仕様**: 返す配列の長さは `xs` と同じで、`i` 番目は `xs` の `(i + n) mod 長さ` 番目。 -/
theorem turn_spec (k b : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs)
    (hn : inInt64 n = true) :
    ∃ ys, table srMs (k + 1) "turn" [.ref "Array" b, .int n] c st =
        (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr ys] }) ∧
      ys.length = xs.length ∧ ∀ i, i < xs.length → ys[i]? = xs[(i + (n % (xs.length : Int)).toNat) % xs.length]? := by
  refine ⟨arrRotate xs n, turn_call k b xs n c st ha hn, arrRotate_length xs n, fun i hi => ?_⟩
  rw [List.getElem?_eq_getElem (by rw [arrRotate_length]; exact hi), arrRotate_getElem,
    List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]

/-- **`turn_back` の呼び出しの仕様**: 配列 `xs`（番地 `b`）と、`n`・`-n` がどちらも int64 に収まるとき、`turn_back(xs, n)` は
`xs` と同じ中身の新しい配列を返す（`rotate(n)` で作った配列を `rotate!(-n)` で戻す）。元の配列は変えない。 -/
theorem turn_back_call (k b : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some xs)
    (hn : inInt64 n = true) (hn' : inInt64 (-n) = true) :
    table srMs (k + 1) "turn_back" [.ref "Array" b, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr xs] }) := by
  have hfb : enumFallback "Array" "rotate" false = false := by decide
  have hfb' : enumFallback "Array" "rotate!" false = false := by decide
  let E0 : Env := [("xs", .ref "Array" b), ("k", .int n)]
  have hneg : evalNeg c.mode (.int n) = .ok (.int (-n)) := by
    cases hm : c.mode <;> simp [evalNeg, IntMode.check, hn']
  have hb : denote (table srMs k) SliceRaise.«turn_back».body c
      { st with env := ["xs", "k"].zip [Value.ref "Array" b, .int n] } =
      (.ok (.ref "Array" st.heap.length),
        { st with env := E0.set "ys" (.ref "Array" st.heap.length), heap := st.heap ++ [.arr xs] }) := by
    rw [SliceRaise.Code.«turn_back_eq»]
    simp only [SliceRaise.Code.«turn_back», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup]
    have hs := arr_rotate_n_run (mode := c.mode) (st := { st with env := [("xs", .ref "Array" b), ("k", .int n)] }) ha hn
    rw [hs]
    simp [allocO, bindO, assign, neg, hneg, liftE, Env.set, List.lookup, St.setHeap, E0]
    have hg : arrGet (st.heap ++ [HeapObj.arr (arrRotate xs n)]) st.heap.length = some (arrRotate xs n) := by
      simp [arrGet]
    have hs2 := arr_rotate_bang_n_run (mode := c.mode)
      (st := St.mk [("ys", Value.ref "Array" st.heap.length), ("xs", .ref "Array" b), ("k", .int n)] st.out
        (st.heap ++ [HeapObj.arr (arrRotate xs n)]) st.frames) hg hn'
    rw [hs2]
    simp [St.setHeap, arrRotate_neg]
  rw [table_call (m := SliceRaise.«turn_back») rfl rfl hb]


/-! #### `chunk_while` のブロックが例外で止まる形 -/

theorem srMs_free : EnumrFree srMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem srMs_nodef (f : String) (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Array#%chunk_while_y&",
    "Array#%chunk_while_p&", "Array#%chunk_while_e", procCallName]) : NoDef srMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `run_sizes` の Proc の本体: `raise ArgumentError, "negative" if b < 0; a <= b`。 -/
def srBody : Expr :=
  .seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.binop .le (.var "a") (.var "b"))

/-- Proc の値の真偽（Integer どうしで `a <= b`）。 -/
def srLe : Value → Value → Bool
  | .int m, .int n => decide (m ≤ n)
  | _, _ => false

/-- `b` が 0 以上なら、Proc の本体は状態を変えずに `a <= b` を返す。 -/
theorem srBody_ok (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int) (hn : 0 ≤ n) :
    denote (table srMs k') srBody c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.ok (.bool (srLe (.int m) (.int n))), { s with env := procArgsEnv pa0 m n s.heap }) := by
  have : ¬ n < 0 := by omega
  simp [srBody, srLe, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_le, evalBinOp_lt, this]

/-- `b` が負なら、Proc の本体は状態を変えずに ArgumentError で止まる。 -/
theorem srBody_err (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int) (hn : n < 0) :
    denote (table srMs k') srBody c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.error (.exc "ArgumentError" "negative"), { s with env := procArgsEnv pa0 m n s.heap }) := by
  simp [srBody, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_lt, hn, raiseCE]


/-- **`xs.chunk_while { |a, b| srBody }` の Enumerator を作る**: Proc・組の配列・Enumerator をヒープの末尾に足し、Enumerator を返す
（段階65 の `SliceMap.sm_slice_enumr` を表 `srMs` で。Proc の呼び出しの前提は、ここでは Proc がヒープにあることだけを返す）。 -/
theorem sr_slice_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    ∃ fs, dispatch (table srMs (k + 5)) (.ref "Array" pa0) "%chunk_while_e" [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [smProc srBody pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := smHeap srBody st.heap pa0 fs }) ∧
      fieldsGet (smHeap srBody st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym (sliceYName true) ∧
      arrGet (smHeap srBody st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (smHeap srBody st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (smHeap srBody st.heap pa0 fs)[st.heap.length]? = some (smProc srBody pa0) := by
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [smProc srBody pa0] }
  have hE : NoDef srMs (methodKey "Array" (sliceEName true)) := srMs_nodef _ (by simp [methodKey, sliceEName, chunkWhileEName])
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr true (ms := srMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    srMs_free hE
  rw [show sliceEName true = "%chunk_while_e" from rfl] at hd
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, smHeap, L]
  · simpa [smHeap, S1, L] using hfs
  · simp [smHeap, arrGet]
  · have := arrGet_append_list ha [smProc srBody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [smHeap] using this
  · simp [smHeap, L, List.getElem?_append_right]

/-- Proc（ヒープの番地 `L`）を Integer `m`・`n` で呼ぶ: `n` が 0 以上なら状態を変えずに `m <= n` を返す。 -/
theorem sr_proc_ok {H : Heap} {L pa0 : Nat} (hH : H[L]? = some (smProc srBody pa0)) (k' : Nat) (c' : Ctx) (s : St)
    (hu : HeapUpd (fun j => H.length ≤ j) H s.heap) (m n : Int) (hn : 0 ≤ n) :
    table srMs (k' + 1) procCallName [.ref "Proc" L, .int m, .int n] c' s = (.ok (.bool (srLe (.int m) (.int n))), s) := by
  obtain ⟨h1, h2, h3⟩ := srMs_nodef procCallName (by simp)
  have hl : L < H.length := by
    rcases Nat.lt_or_ge L H.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hH; cases hH
  have hh := hu.getElem? (by omega) hH
  have := table_proc_call (k := k') (c := c') h1 h2 h3 hh (srBody_ok pa0 k' c' s m n hn) rfl
  simpa using this

/-- Proc を Integer `m`・`n` で呼ぶ: `n` が負なら、状態を変えずに ArgumentError で止まる。 -/
theorem sr_proc_err {H : Heap} {L pa0 : Nat} (hH : H[L]? = some (smProc srBody pa0)) (k' : Nat) (c' : Ctx) (s : St)
    (hu : HeapUpd (fun j => H.length ≤ j) H s.heap) (m n : Int) (hn : n < 0) :
    table srMs (k' + 1) procCallName [.ref "Proc" L, .int m, .int n] c' s = (.error (.exc "ArgumentError" "negative"), s) := by
  obtain ⟨h1, h2, h3⟩ := srMs_nodef procCallName (by simp)
  have hl : L < H.length := by
    rcases Nat.lt_or_ge L H.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hH; cases hH
  have hh := hu.getElem? (by omega) hH
  have := table_proc_call_exc (k := k') (c := c') h1 h2 h3 hh (srBody_err pa0 k' c' s m n hn) rfl
  simpa using this

/-- `r.size` のブロックの本体（表 `srMs`）。 -/
theorem sr_size_body (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do dispatch (table srMs k) (← var "r") "size" [] : RubyM Value) c s = (.ok (.int run.length), s) := by
  simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq]

/-- **`run_sizes` の呼び出しの仕様（例外にならない形）**: 要素がどれも 0 以上の Integer の配列 `xs`（番地 `pa`）について、
`run_sizes(xs)` は新しい配列を返し、その中身は `xs` を `a <= b` が続くところで区切った区切りの長さの列。出力は変えない。 -/
theorem run_sizes_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hpos : ∀ x ∈ xs, 0 ≤ x) :
    ∃ st', table srMs (k + 6) "run_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) =
        some ((sliceRuns (sliceCut true srLe) (xs.map .int)).map (fun r => .int r.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table srMs (k + 5)) SliceRaise.«run_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 3) =
        some ((sliceRuns (sliceCut true srLe) (xs.map .int)).map (fun r => .int r.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [SliceRaise.Code.«run_sizes_eq»]
    simp only [SliceRaise.Code.«run_sizes», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hpr⟩ := sr_slice_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [show (Expr.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil)
      (.binop .le (.var "a") (.var "b"))) = srBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := smHeap srBody st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, smHeap, L]
    let ys : List Value := xs.map .int
    let runs := sliceRuns (sliceCut true srLe) ys
    let f : List Value → Value := fun r => .int r.length
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧
      (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none) ∧ vs = (runs.take i).map f
    have hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => H.length ≤ j) H s.heap →
        table srMs (k' + 1) procCallName [.ref "Proc" L, a, x] c' s = (.ok (.bool (srLe a x)), s) := by
      intro a hai x hxi k' c' s _ hu
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hxi
      exact sr_proc_ok hpr k' c' s hu m n (hpos n hn)
    have hmap := enumr_slice_map true (ms := srMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c) (h := H)
      (ys := ys) (g := srLe) (srMs_nodef _ (by simp)) (srMs_nodef _ (by simp))
      (srMs_nodef _ (by simp [blockName, methodKey, sliceYName, chunkWhileYName]))
      (srMs_nodef _ (by simp [blockName, methodKey, slicePName, chunkWhilePName])) hfs hrecv hmeth hw ha' (by simp [ys]; omega) hcall
      (yieldBlkO ["r"] ["r"] ((do dispatch (table srMs (k + 5)) (← var "r") "size" [] : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0]⟩, by simp⟩ (by
        intro i hi vs s v ⟨ho, ⟨E, hF, hEr⟩, hvs⟩ _ _ ⟨hi', q, hvq, _, hq⟩
        subst hvq
        obtain ⟨E', hy, hEr', -⟩ := one_blk_step (H' := s.heap) c hF hEr
          (sr_size_body (k + 5) c (s := { s with env := E.set "r" (.ref "Array" q), frames := F0 }) hq
            (by dsimp only; rw [lookup_set_self]))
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
    · exact (smHeap_upd srBody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := SliceRaise.«run_sizes») rfl rfl hb, ho, hq, hu⟩

/-- **`run_sizes` が ArgumentError で止まる**: Integer の配列 `xs`（番地 `pa`）で、先頭でない `m` 番目の要素が負で、その手前の
（先頭でない）要素がどれも 0 以上なら、`run_sizes(xs)` は ArgumentError で止まる。それまでに、先頭 `m` 個で閉じた区切りを
`map` のブロックに渡している（段階80 の `enumr_slice_map_err`）。出力は変えない。 -/
theorem run_sizes_raise (k pa m : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm0 : 0 < m) (hml : m < xs.length) (hneg : xs[m] < 0)
    (hpre : ∀ i (hi : i < m), 0 < i → 0 ≤ xs[i]'(by omega)) :
    ∃ st', table srMs (k + 6) "run_sizes" [.ref "Array" pa] c st = (.error (.exc "ArgumentError" "negative"), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table srMs (k + 5)) SliceRaise.«run_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error (.exc "ArgumentError" "negative"), S2) ∧
      S2.out = st.out := by
    rw [SliceRaise.Code.«run_sizes_eq»]
    simp only [SliceRaise.Code.«run_sizes», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hpr⟩ := sr_slice_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [show (Expr.seq (.ite (.binop .lt (.var "b") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil)
      (.binop .le (.var "a") (.var "b"))) = srBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := smHeap srBody st.heap pa fs
    let ys : List Value := xs.map .int
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let J : Nat → List Value → St → Prop := fun _ _ s => s.out = st.out ∧
      (∃ E, s.frames = E :: F0 ∧ List.lookup "r" E = none)
    have hp : SliceProcErr (fun j => H.length ≤ j) srMs c.mode H L ys srLe m "ArgumentError" "negative" .nil := by
      refine ⟨hm0, by simp [ys]; exact hml, ?_, ?_⟩
      · intro i h0 hi k' c' s _ hu
        simp only [ys, List.getElem_map]
        exact ⟨_, sr_proc_ok hpr k' c' s hu _ _ (hpre i hi h0), by cases srLe (Value.int xs[i - 1]) (Value.int xs[i]) <;> rfl⟩
      · intro k' c' s _ hu
        simp only [ys, List.getElem_map]
        exact ⟨s, sr_proc_err hpr k' c' s hu _ _ hneg, rfl, [], by simp⟩
    obtain ⟨s', hrun, -, vs, e, F, ho, -⟩ := enumr_slice_map_err true (ms := srMs) (k := k) (a := L + 2) (w := L + 1) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) (g := srLe) (srMs_nodef _ (by simp)) (srMs_nodef _ (by simp))
      (srMs_nodef _ (by simp [blockName, methodKey, sliceYName, chunkWhileYName]))
      (srMs_nodef _ (by simp [blockName, methodKey, slicePName, chunkWhilePName])) hfs hrecv hmeth hw ha'
      (by simp [ys]; omega) hp
      (yieldBlkO ["r"] ["r"] ((do dispatch (table srMs (k + 5)) (← var "r") "size" [] : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
        intro i hi vs s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
        subst hvq
        obtain ⟨E', hy, hEr', -⟩ := one_blk_step (H' := s.heap) c hF hEr
          (sr_size_body (k + 5) c (s := { s with env := E.set "r" (.ref "Array" q), frames := F0 }) hq
            (by dsimp only; rw [lookup_set_self]))
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEr'⟩⟩)
    have hcb := callBlockO_exc (st := St.mk E0 st.out H F0) hrun
    try simp only [show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    refine ⟨_, hcb, ?_⟩
    simpa [excFix, popFrameSt] using ho
  obtain ⟨S2, hb, ho⟩ := hb
  refine ⟨_, table_call_error (m := SliceRaise.«run_sizes») rfl rfl hb, ?_⟩
  simpa [excFix] using ho

end SpinelSem.Specs.SliceRaise
