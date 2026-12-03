import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumrPartition
import SpinelSem.PartitionLemmas
import SpinelSem.Specs.SliceMap

/-!
# tests/programs/enumr_partition.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumrPartition.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumrPartition.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumrPartition.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumrPartition

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumr_partition.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumrPartition.program =
      { stdout := "[[[1, 2, 5], [4, 6]], [[3], [0]]]\n[[], []]\n[3, 1]\n[4, 2]\n[]\n[4, 5]\n[1, 2]\n[[[2]], [[1, 1], [3, 3]]]\n[[2, 4], [1, 3]]\n[[5, 6]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階66: Enumerator の `partition`・`take_while`

`split_ascents` は `slice_when` の Enumerator の `partition`（`PartitionLemmas.lean` の `enumr_slice_partition_sel`）、
`positive_prefix`・`before_multiple_of_3` は配列・Range の `each` の Enumerator の `take_while`（`enumr_arr_take_while`・
`enumr_range_take_while`）を使う。区切りのモデルは段階62 の `ascRuns`（`slice_when { |a, b| b <= a }`）。
-/

open SpinelSem.Specs.SliceEach (ascRuns leVal)
open SpinelSem.Specs.SliceMap (smProc smHeap sm_procM SliceAt smHeap_upd ascRuns_seg procArgsEnv)

/-- enumr_partition.rb のメソッド表。 -/
def pmMs : Methods :=
  [EnumrPartition.«split_ascents», EnumrPartition.«positive_prefix», EnumrPartition.«before_multiple_of_3»]

theorem pmMs_free : EnumrFree pmMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem pmMs_nodef (f : String) (hf : f ∈ ["Enumerator#partition&", "Enumerator#take_while&", "Enumerator#%each_pack&",
    "Array#%slice_when_y&", "Array#%slice_when_p&", "Array#%slice_when_e", procCallName, "Range#each"]) :
    NoDef pmMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 1つの引数 `|z|` のブロック（本体 `body`）の1回: 渡された値を `z` に入れて本体を動かし、その値を返す。 -/
theorem blk_step1 (z : String) {body : RubyM Value} (c : Ctx) {s : St} {E : Env} {F : List Env} {v w : Value} {H' : Heap}
    (hF : s.frames = E :: F) (hr : List.lookup z E = none)
    (hbody : body c { s with env := E.set z v, frames := F } = (.ok w, { s with env := E.set z v, frames := F, heap := H' })) :
    ∃ E', yieldBlkO [z] [z] (body c) [v] s = (.ok w, { s with heap := H', frames := E' :: F }) ∧
      List.lookup z E' = none := by
  refine ⟨restoreVars E [z] (E.set z v), ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, hbody, handleO, retToO, excO]
  · exact restoreVars_lookup_none _ hr _ (.inr (by simp))

/-! #### `split_ascents`（`slice_when` の Enumerator の `partition`） -/

/-- `b <= a` の Proc は、Integer どうしで状態を変えずに `leVal` の値を返す（表 `pmMs`）。 -/
theorem leProc_okP (pa0 k' : Nat) (c' : Ctx) (s : St) (m n : Int) :
    denote (table pmMs k') (.binop .le (.var "b") (.var "a")) c' { s with env := procArgsEnv pa0 m n s.heap } =
      (.ok (.bool (leVal (.int m) (.int n))), { s with env := procArgsEnv pa0 m n s.heap }) := by
  simp [leVal, denote, rubym, bindParams, yieldArgs, var_run, Env.lookup_set_self, Env.lookup_set_of_ne, binopM_int,
    binop, binopO, liftE, evalBinOp_le]

/-- `xs.slice_when { |a, b| b <= a }` の Enumerator を作る（`SliceMap.sm_slice_enumr` を表 `pmMs` で）。 -/
theorem pm_slice_enumr (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    let pbody : Expr := .binop .le (.var "b") (.var "a")
    ∃ fs, dispatch (table pmMs (k + 5)) (.ref "Array" pa0) (sliceEName false) [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [smProc pbody pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := smHeap pbody st.heap pa0 fs }) ∧
      fieldsGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym (sliceYName false) ∧
      arrGet (smHeap pbody st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (smHeap pbody st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ a, a ∈ xs.map Value.int → ∀ x, x ∈ xs.map Value.int → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (smHeap pbody st.heap pa0 fs).length ≤ j) (smHeap pbody st.heap pa0 fs) s.heap →
        table pmMs (k' + 1) procCallName [.ref "Proc" st.heap.length, a, x] c' s = (.ok (.bool (leVal a x)), s)) := by
  intro pbody
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [smProc pbody pa0] }
  have hE : NoDef pmMs (methodKey "Array" (sliceEName false)) := pmMs_nodef _ (by simp [methodKey, sliceEName, sliceWhenEName])
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_slice_enumr false (ms := pmMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    pmMs_free hE
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, smHeap, L]
  · simpa [smHeap, S1, L] using hfs
  · simp [smHeap, arrGet]
  · have := arrGet_append_list ha [smProc pbody pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [smHeap] using this
  · intro a hai x hxi k' c' s _ hu
    obtain ⟨h1, h2, h3⟩ := pmMs_nodef procCallName (by simp)
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hai
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hxi
    have hH : (smHeap pbody st.heap pa0 fs)[L]? = some (smProc pbody pa0) := by
      simp [smHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [smHeap, L]) hH
    have := table_proc_call (k := k') (c := c') h1 h2 h3 hh (leProc_okP pa0 k' c' s m n) rfl
    simpa using this

/-- `r.size >= 2` のブロックの本体（表 `pmMs`）。 -/
theorem size_ge2_bodyP (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "r" s.env = some (.ref "Array" q)) :
    (do binop .ge (← dispatch (table pmMs k) (← var "r") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (2 ≤ run.length))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) ≥ 2) = decide (2 ≤ run.length) := by
    by_cases h2 : 2 ≤ run.length
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-- **`split_ascents` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、
`xs.slice_when { |a, b| b <= a }.partition { |r| r.size >= 2 }` は新しい配列の組 `[ts, fs]` を返し、`ts` は増えていく区切り
（`ascRuns xs`）のうち長さが2以上のもの、`fs` はそれ以外を、どちらも順に並べたもの。出力は変えず、呼び出す前からある
ヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem split_ascents_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ q st' ts fs, table pmMs (k + 6) "split_ascents" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧
      arrGet st'.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet st'.heap (st.heap.length + 4) = some ts ∧
      SliceAt st'.heap ts ((ascRuns xs).filter (fun r => decide (2 ≤ r.length))) ∧
      arrGet st'.heap (st.heap.length + 3) = some fs ∧
      SliceAt st'.heap fs ((ascRuns xs).filter (fun r => !decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let pbody : Expr := .binop .le (.var "b") (.var "a")
  have hb : ∃ q S2 ts fs, denote (table pmMs (k + 5)) EnumrPartition.«split_ascents».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" q), S2) ∧
      S2.out = st.out ∧
      arrGet S2.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet S2.heap (st.heap.length + 4) = some ts ∧
      SliceAt S2.heap ts ((ascRuns xs).filter (fun r => decide (2 ≤ r.length))) ∧
      arrGet S2.heap (st.heap.length + 3) = some fs ∧
      SliceAt S2.heap fs ((ascRuns xs).filter (fun r => !decide (2 ≤ r.length))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EnumrPartition.Code.«split_ascents_eq»]
    simp only [EnumrPartition.Code.«split_ascents», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sm_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hcall⟩ := pm_slice_enumr k pa xs c st [("xs", Value.ref "Array" pa)] ha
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
    have hsel := enumr_slice_partition_sel false (ms := pmMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c)
      (h := H) (ys := xs.map .int) (g := leVal) (sel := fun r => decide (2 ≤ r.length))
      (pmMs_nodef _ (by simp)) (pmMs_nodef _ (by simp)) (pmMs_nodef _ (by simp [blockName, methodKey, sliceYName, sliceWhenYName]))
      (pmMs_nodef _ (by simp [blockName, methodKey, slicePName, sliceWhenPName])) hfs hrecv hmeth hw ha'
      (by simp; omega) hcall
      (yieldBlkO ["r"] ["r"] ((do binop .ge (← dispatch (table pmMs (k + 5)) (← var "r") "size" []) (← lit 2) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEr⟩⟩ _ _ ⟨hi', q, hvq, _, hq⟩
        subst hvq
        obtain ⟨E', hy, hEr'⟩ := blk_step1 "r" c hF hEr
          (size_ge2_bodyP (k + 5) c (s := { s with env := E.set "r" (.ref "Array" q), frames := F0 }) hq
            (by dsimp only; rw [lookup_set_self]))
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, E', rfl, hEr'⟩, by
          by_cases h2 : 2 ≤ (sliceRuns (sliceCut false leVal) (List.map Value.int xs))[i].length <;> simp [Value.truthy, h2]⟩)
    obtain ⟨q, ts, fs', s', hrun, he', ⟨ho, ⟨E, hF, -⟩⟩, hq, hpa, hta, hfa, hT, hF', hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hpa hta hfa hT hF' hq
    refine ⟨q, _, ts, fs', hcb, ho, hpa, hta, Specs.SliceMap.SliceAtF.toSliceAt hT, hfa,
      Specs.SliceMap.SliceAtF.toSliceAt hF', ?_⟩
    exact (smHeap_upd pbody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨q, S2, ts, fs, hb, ho, hpa, hta, hT, hfa, hF, hu⟩ := hb
  exact ⟨q, _, ts, fs, table_call (m := EnumrPartition.«split_ascents») rfl rfl hb, ho, hpa, hta, hT, hfa, hF, hu⟩

theorem filter_len_add {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have := filter_len_add p l
    cases h : p a <;> simp [h] <;> omega

/-- **`split_ascents` の仕様**（区切りのモデルを使わない形）: 組の1つ目の区切りは、どれも `xs` の連続した部分 `seg` で、長さが2以上で
狭義に増えていく。2つ目の区切りは、どれも `xs` の1つの要素だけの配列。2つを合わせた数は、増えていく区切りの数と同じ。 -/
theorem split_ascents_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ts fs : List Value) (rt rf : List (List Value)),
      table pmMs (k + 6) "split_ascents" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet st'.heap (st.heap.length + 4) = some ts ∧ SliceAt st'.heap ts rt ∧
      arrGet st'.heap (st.heap.length + 3) = some fs ∧ SliceAt st'.heap fs rf ∧
      rt.length + rf.length = (ascRuns xs).length ∧
      (∀ r ∈ rt, ∃ l seg m, xs = l ++ seg ++ m ∧ r = seg.map .int ∧ 2 ≤ seg.length ∧ AdjAll (· < ·) seg) ∧
      (∀ r ∈ rf, ∃ x ∈ xs, r = [.int x]) := by
  obtain ⟨q, st', ts, fs, hrun, ho, hpa, hta, hT, hfa, hF, -⟩ := split_ascents_call k pa xs c st ha hfuel
  refine ⟨q, st', ts, fs, _, _, hrun, ho, hpa, hta, hT, hfa, hF, ?_, ?_, ?_⟩
  · exact filter_len_add _ _
  · intro r hr
    obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
    obtain ⟨l, seg, m, h1, h2, -, h4⟩ := ascRuns_seg xs r hr1
    subst h2
    exact ⟨l, seg, m, h1, rfl, by simpa using hr2, h4⟩
  · intro r hr
    obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
    obtain ⟨l, seg, m, h1, h2, hne, -⟩ := ascRuns_seg xs r hr1
    subst h2
    have hl : seg.length = 1 := by
      have := List.length_pos_iff.2 hne; simp at hr2; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    exact ⟨x, by rw [h1]; simp, rfl⟩

/-! #### `positive_prefix`・`before_multiple_of_3`（配列・Range の `each` の Enumerator の `take_while`） -/

theorem takeWhile_eq_take {α : Type} {p : α → Bool} : ∀ {l : List α} {i : Nat} (hi : i < l.length),
    (∀ j (hj : j < i), p (l[j]'(by omega)) = true) → p l[i] = false → l.takeWhile p = l.take i
  | [], _, hi, _, _ => by simp at hi
  | a :: l, 0, _, _, hn => by simp at hn; simp [List.takeWhile_cons, hn]
  | a :: l, i + 1, hi, hall, hn => by
    have ha : p a = true := hall 0 (by omega)
    simp only [List.takeWhile_cons, ha, ite_true, List.take_succ_cons]
    exact congrArg _ (takeWhile_eq_take (by simpa using hi) (fun j hj => hall (j + 1) (by omega))
      (by simpa using hn))

theorem takeWhile_eq_self {α : Type} {p : α → Bool} : ∀ {l : List α},
    (∀ j (hj : j < l.length), p l[j] = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, hall => by
    have ha : p a = true := hall 0 (by simp)
    simp only [List.takeWhile_cons, ha, ite_true]
    exact congrArg _ (takeWhile_eq_self (fun j hj => hall (j + 1) (by simp; omega)))

theorem take_succ_getElem {α : Type} {l : List α} {i : Nat} (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- `take_while` のブロックの仕様をまとめた不変条件: 先頭の `i` 個を集め、どれも `p` を満たす。 -/
def TwJ (out : List String) (ys : List Value) (p : Value → Bool) (z : String) : Nat → List Value → St → Prop :=
  fun i vs s => s.out = out ∧ (∃ E F, s.frames = E :: F ∧ List.lookup z E = none) ∧ vs = ys.take i ∧
    ∀ j (hj : j < i), j < ys.length → ∀ (h : j < ys.length), p ys[j] = true

/-- `take_while` で止まったとき: 集めたものは `ys.takeWhile p`。 -/
def TwS (out : List String) (ys : List Value) (p : Value → Bool) (z : String) : List Value → St → Prop :=
  fun vs s => s.out = out ∧ (∃ E F, s.frames = E :: F ∧ List.lookup z E = none) ∧ vs = ys.takeWhile p

/-- `take_while` のブロックの1回（一般の形）: 本体が状態を変えずに `p ys[i]` を返すなら、`TwJ` を進めるか `TwS` で止まる。 -/
theorem tw_step {out : List String} {ys : List Value} {p : Value → Bool} {z : String} {body : RubyM Value} (c : Ctx)
    (hbody : ∀ i (hi : i < ys.length) (s : St), List.lookup z s.env = some ys[i] →
      body c s = (.ok (.bool (p ys[i])), s))
    {i : Nat} (hi : i < ys.length) {vs : List Value} {s : St} (hJ : TwJ out ys p z i vs s) :
    ∃ v' s', yieldBlkO [z] [z] (body c) [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧
      s'.frames.length = s.frames.length ∧ (∃ t, s'.heap = s.heap ++ t) ∧
      (if v'.truthy then TwJ out ys p z (i + 1) (vs ++ [ys[i]]) s' else TwS out ys p z vs s') := by
  obtain ⟨ho, ⟨E, F, hF, hEz⟩, hvs, hall⟩ := hJ
  obtain ⟨E', hy, hEz'⟩ := blk_step1 z c hF hEz (hbody i hi { s with env := E.set z ys[i], frames := F }
    (by dsimp only; rw [lookup_set_self]))
  refine ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ?_⟩
  by_cases hp : p ys[i] = true
  · simp only [Value.truthy, hp, ite_true]
    refine ⟨ho, ⟨E', F, rfl, hEz'⟩, by rw [hvs, take_succ_getElem hi], fun j hj _ h => ?_⟩
    by_cases hji : j < i
    · exact hall j hji h h
    · have : j = i := by omega
      subst this; exact hp
  · simp only [Value.truthy, hp, Bool.false_eq_true, ite_false]
    refine ⟨ho, ⟨E', F, rfl, hEz'⟩, ?_⟩
    rw [hvs, takeWhile_eq_take hi (fun j hj => hall j hj (by omega) _) (by simpa using hp)]

/-- `TwJ` で最後まで回ったときも、集めたものは `ys.takeWhile p`。 -/
theorem tw_end {out : List String} {ys : List Value} {p : Value → Bool} {z : String} {vs : List Value} {s : St}
    (hJ : TwJ out ys p z ys.length vs s) : TwS out ys p z vs s := by
  obtain ⟨ho, hf, hvs, hall⟩ := hJ
  refine ⟨ho, hf, ?_⟩
  rw [hvs, List.take_of_length_le (Nat.le_refl _), takeWhile_eq_self (fun j hj => hall j hj hj hj)]

/-- 正の Integer か（`x > 0`）。 -/
def posVal : Value → Bool
  | .int x => decide (0 < x)
  | _ => false

/-- `x > 0` のブロックの本体。 -/
theorem gt0_body (c : Ctx) {s : St} {n : Int} (hv : List.lookup "x" s.env = some (.int n)) :
    (do binop .gt (← var "x") (← lit 0) : RubyM Value) c s = (.ok (.bool (posVal (.int n))), s) := by
  have hl : evalLit c.mode 0 = .ok (.int 0) := by cases c.mode <;> rfl
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, lit, binop_run, evalBinOp_gt, liftE, posVal]

/-- **`positive_prefix` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、`xs.each.take_while { |x| x > 0 }` は新しい配列を返し、
その中身は `xs` の先頭から続く正の数（`xs.takeWhile (0 < ·)`）。出力は変えず、呼び出す前からあるヒープのオブジェクトも変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem positive_prefix_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table pmMs (k + 6) "positive_prefix" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 1)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 1) = some ((xs.takeWhile (fun x => decide (0 < x))).map .int) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let ys := xs.map Value.int
  have hys : ys.takeWhile posVal = (xs.takeWhile (fun x => decide (0 < x))).map .int := by
    simp only [ys, List.takeWhile_map]; rfl
  have hb : ∃ S2, denote (table pmMs (k + 5)) EnumrPartition.«positive_prefix».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 1) = some (ys.takeWhile posVal) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EnumrPartition.Code.«positive_prefix_eq»]
    simp only [EnumrPartition.Code.«positive_prefix», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    obtain ⟨fs, hd, hE⟩ := arr_each_enumr (ms := pmMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := [("xs", Value.ref "Array" pa)] }) pmMs_free
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    obtain ⟨fs', hf', hrecv, hmeth, -, -, -⟩ := hE
    let H := st.heap ++ [HeapObj.fields fs]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    have htw := enumr_arr_take_while (k := k) (h := H) (ys := ys) pmMs_free (pmMs_nodef _ (by simp)) hf' hrecv hmeth
      (arrGet_append_list ha _) (by simpa [ys] using hfuel)
      (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← lit 0) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) (TwJ st.out ys posVal "x") (TwS st.out ys posVal "x") rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, ⟨E0, F0, rfl, by simp [E0]⟩, by simp, fun j hj => absurd hj (by omega)⟩
      (fun i hi vs s hJ _ _ => tw_step c (fun i hi s hv => by
          simp only [ys, List.getElem_map] at hv ⊢; exact gt0_body c hv) hi hJ)
    obtain ⟨vs, s', hrun, he', hva, hu, hfin⟩ := htw
    have hS : TwS st.out ys posVal "x" vs s' := hfin.elim tw_end id
    obtain ⟨ho, ⟨E, F, hF, -⟩, hvs⟩ := hS
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    have hHl : H.length = st.heap.length + 1 := by simp [H]
    rw [hHl] at hcb hva
    simp only [show ("Enumerator#" ++ "take_while") = "Enumerator#take_while" from rfl]
    refine ⟨_, hcb, ho, by rw [hva, hvs], ?_⟩
    exact (HeapUpd.append _ _ _).trans (HeapUpd.mono (fun j hj => by simp [H] at hj; omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EnumrPartition.«positive_prefix») rfl rfl hb, ho, by rw [hq, hys], hu⟩

/-- 3 の倍数でない Integer か（`x % 3 != 0`。割る数が正なので Ruby の `%` は `Int.emod` と同じ）。 -/
def notMul3 : Value → Bool
  | .int x => decide (x % 3 ≠ 0)
  | _ => true

/-- `x % 3 != 0` のブロックの本体。 -/
theorem notMul3_body (c : Ctx) {s : St} {n : Int} (hv : List.lookup "x" s.env = some (.int n)) :
    (do binop .ne (← binop .mod (← var "x") (← lit 3)) (← lit 0) : RubyM Value) c s =
      (.ok (.bool (notMul3 (.int n))), s) := by
  have h0 : evalLit c.mode 0 = .ok (.int 0) := by cases c.mode <;> rfl
  have h3 : evalLit c.mode 3 = .ok (.int 3) := by cases c.mode <;> rfl
  have hfm : n.fmod 3 = n % 3 := Int.fmod_eq_emod_of_nonneg n (by omega)
  have hfit : Fits c.mode (n.fmod 3) := fits_of_le (by rw [hfm]; unfold int64Min; omega) (by rw [hfm]; unfold int64Max; omega)
  simp [h0, h3, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, lit, binop_run, evalBinOp_mod (by decide) hfit,
    evalBinOp_ne, liftE, notMul3, hfm]

/-- **`before_multiple_of_3` の呼び出しの仕様**: どんな Integer `lo`・`hi` でも、`(lo..hi).each.take_while { |x| x % 3 != 0 }` は
新しい配列を返し、その中身は `lo, lo + 1, ..., hi` の先頭から続く 3 の倍数でない数。出力は変えず、呼び出す前からある
ヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem before_multiple_of_3_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    ∃ st', table pmMs (k + 6) "before_multiple_of_3" [.int lo, .int hi] c st =
        (.ok (.ref "Array" (st.heap.length + 1)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 1) = some ((rangeVals lo hi false).takeWhile notMul3) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let ys := rangeVals lo hi false
  have hb : ∃ S2, denote (table pmMs (k + 5)) EnumrPartition.«before_multiple_of_3».body c
      { st with env := ["lo", "hi"].zip [Value.int lo, Value.int hi] } = (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 1) = some (ys.takeWhile notMul3) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EnumrPartition.Code.«before_multiple_of_3_eq»]
    simp only [EnumrPartition.Code.«before_multiple_of_3», RubyM.bind_run, var_run, bindO_ok, rangeM_run]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("lo" == "lo") = true from rfl,
      show ("hi" == "lo") = false from rfl, show ("hi" == "hi") = true from rfl, bindO_ok, rangeM_run]
    obtain ⟨fs, hd, hE⟩ := range_each_enumr (ms := pmMs) (k := k + 3) (lo := lo) (up := hi) (x := false) (c := c)
      (st := { st with env := [("lo", Value.int lo), ("hi", Value.int hi)] }) pmMs_free (pmMs_nodef _ (by simp))
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    obtain ⟨fs', hf', hrecv, hmeth, -⟩ := hE
    let H := st.heap ++ [HeapObj.fields fs]
    let E0 : Env := [("lo", Value.int lo), ("hi", Value.int hi)]
    let F0 := st.frames
    have htw := enumr_range_take_while (k := k) (h := H) pmMs_free (pmMs_nodef _ (by simp)) hf' hrecv hmeth hfuel
      (yieldBlkO ["x"] ["x"] ((do binop .ne (← binop .mod (← var "x") (← lit 3)) (← lit 0) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) (TwJ st.out ys notMul3 "x") (TwS st.out ys notMul3 "x") rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, ⟨E0, F0, rfl, by simp [E0]⟩, by simp, fun j hj => absurd hj (by omega)⟩
      (fun i hi vs s hJ _ _ => by
        have hi' : i < ys.length := by simpa [ys] using hi
        have := tw_step (ys := ys) c (fun i hi s hv => by
          simp only [ys, rangeVals_getElem] at hv ⊢; exact notMul3_body c hv) hi' hJ
        simpa [ys] using this)
    obtain ⟨vs, s', hrun, he', hva, hu, hfin⟩ := htw
    have hS : TwS st.out ys notMul3 "x" vs s' := hfin.elim (fun h => tw_end (by simpa [ys] using h)) id
    obtain ⟨ho, ⟨E, F, hF, -⟩, hvs⟩ := hS
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    have hHl : H.length = st.heap.length + 1 := by simp [H]
    rw [hHl] at hcb hva
    simp only [show ("Enumerator#" ++ "take_while") = "Enumerator#take_while" from rfl]
    refine ⟨_, hcb, ho, by rw [hva, hvs], ?_⟩
    exact (HeapUpd.append _ _ _).trans (HeapUpd.mono (fun j hj => by simp [H] at hj; omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EnumrPartition.«before_multiple_of_3») rfl rfl hb, ho, hq, hu⟩

end SpinelSem.Specs.EnumrPartition
