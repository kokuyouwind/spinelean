import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkKeyWhile
import SpinelSem.ChunkKeyWhileLemmas
import SpinelSem.Specs.ChunkSelect

/-!
# tests/programs/chunk_key_while.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkKeyWhile.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkKeyWhile.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkKeyWhile.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkKeyWhile

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_key_while.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkKeyWhile.program =
      { stdout := "[[:pos, [1, 2]], [:pos, [3]]]\n[]\n[]\n[[:neg, [-1]], [:pos, [4]], [:neg, [-2]]]\n[]\n[[[:odd, [1, 3]], [:odd, [5, 7, 9]]], [[:even, [2]], [:even, [4]]]]\n[[], []]\n[[:n, [1]]]\n[[false, [2]], [true, [3]]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


set_option linter.unusedSimpArgs false

/-!
### 段階72: キーが Symbol・nil の `chunk` の Enumerator の `take_while`・`drop_while`・`partition`

`head_pos_runs`・`after_pos_runs` は、0 を捨て（キーが nil）、符号を Symbol のキー（`:pos`・`:neg`）にした区切り `signRuns xs` の
`take_while`・`drop_while`（`ChunkKeyWhileLemmas.lean` の `enumr_chunk_take_whileK`・`enumr_chunk_drop_whileK`）、`split_runs` は
偶奇を Symbol のキーにした区切り `parRuns xs` の `partition`（`enumr_chunk_partition_selK`）を使う。区切りのモデルは段階70 の
`chunkRunsK`。`*_spec` は区切りのモデルを使わずに、返す区切りの中身（どの要素も正、など）を述べる。
-/

open SpinelSem.Specs.ChunkSelect (RunsAt)

/-- chunk_key_while.rb のメソッド表。 -/
def ckwMs : Methods := [ChunkKeyWhile.«head_pos_runs», ChunkKeyWhile.«after_pos_runs», ChunkKeyWhile.«split_runs»]

theorem ckwMs_free : EnumrFree ckwMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ckwMs_nodef (f : String) (hf : f ∈ ["Enumerator#take_while&", "Enumerator#drop_while&", "Enumerator#partition&",
    "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&", "Array#%chunk_e", procCallName]) : NoDef ckwMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-! #### キーの Proc と Enumerator -/

/-- `x == 0 ? nil : (x > 0 ? :pos : :neg)` のキー。 -/
def signKey (n : Int) : Value := if n = 0 then .nil else if 0 < n then .sym "pos" else .sym "neg"
/-- `x.even? ? :even : :odd` のキー。 -/
def parKey (n : Int) : Value := if n % 2 = 0 then .sym "even" else .sym "odd"

/-- 符号の区切り（0 は捨てる）。 -/
def signRuns (xs : List Int) : List (Value × List Value) := chunkRunsK ((xs.map signKey).zip (xs.map .int))
/-- 偶奇の区切り。 -/
def parRuns (xs : List Int) : List (Value × List Value) := chunkRunsK ((xs.map parKey).zip (xs.map .int))

/-- 区切りのキーが `:pos` か。 -/
def isPos (r : Value × List Value) : Bool := decide (r.1 = .sym "pos")
/-- 区切りの長さが2以上か。 -/
def longR (r : Value × List Value) : Bool := decide (2 ≤ r.2.length)

def signBody : Expr := .ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg"))
def parBody : Expr := .ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")

theorem sign_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] signBody P0)) :
    table ckwMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (signKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckwMs_nodef procCallName (by simp)
  have hb : denote (table ckwMs k') signBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (signKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n = 0
    · simp [signBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, signKey, binopM_int, binop, binopO,
        evalBinOp, intBinOp, liftE, symLit]
    · by_cases hp : 0 < n <;>
        simp [signBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, hp, signKey, binopM_int, binop, binopO,
          evalBinOp, intBinOp, liftE, symLit]
  rw [table_proc_call h1 h2 h3 hh hb]

theorem par_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] parBody P0)) :
    table ckwMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (parKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckwMs_nodef procCallName (by simp)
  have hb : denote (table ckwMs k') parBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (parKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n % 2 = 0 <;>
      simp [parBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, dispatch, dispatchO, primSendO, evalSend_even,
        liftE, denoteArgs_nil, h0, parKey, symLit] <;>
      (intro h; exact absurd h (by simp [Value.className, isBuiltinMethod, builtinMethodNames]))
  rw [table_proc_call h1 h2 h3 hh hb]

theorem signKey_ok (n : Int) : ChunkKey (signKey n) := by
  unfold signKey; split
  · exact .inr (.inl rfl)
  · split
    · exact .inl (.inr ⟨_, rfl, by unfold OrdSym; decide⟩)
    · exact .inl (.inr ⟨_, rfl, by unfold OrdSym; decide⟩)

theorem parKey_ok (n : Int) : ChunkKey (parKey n) := by
  unfold parKey; split
  · exact .inl (.inr ⟨_, rfl, by unfold OrdSym; decide⟩)
  · exact .inl (.inr ⟨_, rfl, by unfold OrdSym; decide⟩)

/-- `proc { |x| e }`（`xs` をとらえる）。 -/
def kProc (e : Expr) (pa0 : Nat) : HeapObj := .proc false ["x"] e (procEnv [("xs", Value.ref "Array" pa0)] [])

/-- `xs.chunk { |x| e }` を作ったあとのヒープ: Proc、組の配列 `[xs, Proc]`、Enumerator のインスタンス変数の表。 -/
def kHeap (e : Expr) (H : Heap) (pa0 : Nat) (fs : List (String × Value)) : Heap :=
  H ++ [kProc e pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" H.length], HeapObj.fields fs]

theorem k_procM (e : Expr) (pa0 : Nat) (c : Ctx) (st : St) :
    procM false ["x"] [] e c { st with env := [("xs", Value.ref "Array" pa0)] } =
      (.ok (.ref "Proc" st.heap.length),
        { st with env := [("xs", Value.ref "Array" pa0)], heap := st.heap ++ [kProc e pa0] }) := by
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set, kProc]

theorem kHeap_upd (e : Expr) (H : Heap) (pa0 : Nat) (fs : List (String × Value)) :
    HeapUpd (fun j => H.length ≤ j) H (kHeap e H pa0 fs) := by
  have := HeapUpd.append (fun j => H.length ≤ j) H
    [kProc e pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" H.length], HeapObj.fields fs]
  simpa [kHeap] using this

/-- **`xs.chunk { |x| e }` の Enumerator を作る**（キーの Proc が状態を変えずに `κ n` を返す場合）。 -/
theorem ckw_chunk_enumr {e : Expr} {κ : Int → Value}
    (hcall : ∀ {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int), s.heap[L]? = some (.proc false ["x"] e P0) →
      table ckwMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (κ n), s))
    (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St) (E : Env)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) :
    ∃ fs, dispatch (table ckwMs (k + 5)) (.ref "Array" pa0) "%chunk_e" [.ref "Proc" st.heap.length] c
          { st with env := E, heap := st.heap ++ [kProc e pa0] } =
        (.ok (.ref "Enumerator" (st.heap.length + 2)), { st with env := E, heap := kHeap e st.heap pa0 fs }) ∧
      fieldsGet (kHeap e st.heap pa0 fs) (st.heap.length + 2) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" (st.heap.length + 1) ∧ Env.lookup fs enumrMeth = .sym "%chunk_y" ∧
      arrGet (kHeap e st.heap pa0 fs) (st.heap.length + 1) = some [.ref "Array" pa0, .ref "Proc" st.heap.length] ∧
      arrGet (kHeap e st.heap pa0 fs) pa0 = some (xs.map .int) ∧
      (∀ i (hi : i < (xs.map Value.int).length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (kHeap e st.heap pa0 fs).length ≤ j) (kHeap e st.heap pa0 fs) s.heap →
        table ckwMs (k' + 1) procCallName [.ref "Proc" st.heap.length, (xs.map Value.int)[i]] c' s =
          (.ok ((xs.map κ)[i]'(by simpa using hi)), s)) := by
  let L := st.heap.length
  let S1 : St := { st with env := E, heap := st.heap ++ [kProc e pa0] }
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := ckwMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    ckwMs_free (ckwMs_nodef _ (by simp))
  refine ⟨fs, ?_, ?_, by simpa [S1] using hrecv, hmeth, ?_, ?_, ?_⟩
  · rw [hd]
    simp [S1, kHeap, L]
  · simpa [kHeap, S1, L] using hfs
  · simp [kHeap, arrGet]
  · have := arrGet_append_list ha [kProc e pa0, HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
    simpa [kHeap] using this
  · intro i hi k' c' s _ hu
    have hH : (kHeap e st.heap pa0 fs)[L]? = some (kProc e pa0) := by
      simp [kHeap, L, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [kHeap, L]) hH
    simp only [List.getElem_map]
    exact hcall _ hh

/-! #### 区切りのキーと中身 -/

theorem mem_zip_map {f g : Int → Value} : ∀ {xs : List Int} {a b : Value}, (a, b) ∈ (xs.map f).zip (xs.map g) →
    ∃ n ∈ xs, a = f n ∧ b = g n
  | [], _, _, h => by simp at h
  | n :: xs, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨n, by simp, rfl, rfl⟩
    · obtain ⟨m, hm, h1, h2⟩ := mem_zip_map h
      exact ⟨m, by simp [hm], h1, h2⟩

/-- 区切りの中の要素 `x` は、キー `r.1` を返した `xs` の要素 `n`（`x = .int n`）。 -/
theorem keyRuns_elem {κ : Int → Value} {xs : List Int} {r : Value × List Value}
    (hr : r ∈ chunkRunsK ((xs.map κ).zip (xs.map Value.int))) {x : Value} (hx : x ∈ r.2) :
    ∃ n ∈ xs, r.1 = κ n ∧ x = .int n :=
  mem_zip_map (chunkRunsK_mem _ r hr x hx)

/-- 区切りのキーは、どれも `xs` のある要素のキーで、nil・`:_separator` でない。 -/
theorem keyRuns_key {κ : Int → Value} {xs : List Int} {r : Value × List Value}
    (hr : r ∈ chunkRunsK ((xs.map κ).zip (xs.map Value.int))) : ∃ n ∈ xs, r.1 = κ n ∧ ¬ DropKey r.1 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (chunkRunsK_ne_nil _ r hr)
  obtain ⟨n, hn, hk, -⟩ := keyRuns_elem hr hx
  exact ⟨n, hn, hk, (chunkRunsK_ok _ r hr).1⟩

theorem signRuns_norm {xs : List Int} {r : Value × List Value} (hr : r ∈ signRuns xs) : NormKey r.1 := by
  obtain ⟨n, -, hk, hd⟩ := keyRuns_key hr
  rw [hk] at hd ⊢
  unfold signKey at hd ⊢
  split
  · rename_i h0; simp [h0, DropKey] at hd
  · split
    · exact .inr ⟨_, rfl, by unfold OrdSym; decide⟩
    · exact .inr ⟨_, rfl, by unfold OrdSym; decide⟩

/-- `k == :pos` のブロックの本体（`k` は区切りのキー）。 -/
theorem pos_body (k : Nat) (c : Ctx) {s : St} {kv : Value} (hN : NormKey kv) (hk : List.lookup "k" s.env = some kv) :
    (do binop .eq (← var "k") (← symLit "pos") : RubyM Value) c s = (.ok (.bool (decide (kv = .sym "pos"))), s) := by
  simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hk, symLit_run, normKey_binop_sym hN]

/-- `v.size >= 2` のブロックの本体（`v` は区切りの配列）。 -/
theorem size_ge2_body (k : Nat) (c : Ctx) {s : St} {q : Nat} {run : List Value} (hq : arrGet s.heap q = some run)
    (hv : List.lookup "v" s.env = some (.ref "Array" q)) :
    (do binop .ge (← dispatch (table ckwMs k) (← var "v") "size" []) (← lit 2) : RubyM Value) c s =
      (.ok (.bool (decide (2 ≤ run.length))), s) := by
  have hl : evalLit c.mode 2 = .ok (.int 2) := by cases c.mode <;> rfl
  have : decide ((run.length : Int) ≥ 2) = decide (2 ≤ run.length) := by
    by_cases h2 : 2 ≤ run.length
    · simp [h2]; omega
    · simp [h2]; omega
  simp [hl, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hq, lit, binop_run,
    evalBinOp, intBinOp, liftE, this]

/-! #### `head_pos_runs`（`take_while`） -/

/-- **`head_pos_runs` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、
`xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.take_while { |k, _v| k == :pos }` は新しい配列を返し、その中身は
符号の区切り（0 は捨てる）のうち、先頭から続くキーが `:pos` のものを順に `[キー, 要素の配列]` で並べたもの。出力は変えず、
呼び出す前からあるヒープのオブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem head_pos_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ckwMs (k + 6) "head_pos_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ RunsAt st'.heap vs ((signRuns xs).takeWhile isPos)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ckwMs (k + 5)) ChunkKeyWhile.«head_pos_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ RunsAt S2.heap vs ((signRuns xs).takeWhile isPos)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeyWhile.Code.«head_pos_runs_eq»]
    simp only [ChunkKeyWhile.Code.«head_pos_runs», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [show (Expr.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg")))
      = signBody from rfl, k_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ :=
      ckw_chunk_enumr sign_proc_call k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := kHeap signBody st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, kHeap, L]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map signKey
    have hlen : ks.length = ys.length := by simp [ks, ys]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "k" E = none ∧ List.lookup "_v" E = none ∧ List.lookup "xs" E = some (.ref "Array" pa))
    have hsel := enumr_chunk_take_whileK (ms := ckwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c) (h := H)
      (ys := ys) (ks := ks) (sel := isPos) (ckwMs_nodef _ (by simp))
      (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
      (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact signKey_ok n)
      (yieldBlkO ["k", "_v"] ["k", "_v"] ((do binop .eq (← var "k") (← symLit "pos") : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0], by simp [E0], by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
        subst hvq
        let run := (chunkRunsK (ks.zip ys))[i]
        have hN : NormKey run.1 := signRuns_norm (xs := xs) (List.getElem_mem hi')
        have hbody := pos_body (k + 5) c (s := { s with env := (E.set "k" run.1).set "_v" (.ref "Array" r), frames := F0 })
          hN (by dsimp only; rw [lookup_set_ne _ _ (by decide), lookup_set_self])
        obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step (H' := s.heap) c hF hEa hEb hq hbody
        refine ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ (by decide) (by decide), hEx]⟩⟩, ?_⟩
        by_cases hP : (chunkRunsK (ks.zip ys))[i].1 = .sym "pos" <;> simp [isPos, Value.truthy, run, hP])
    obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hva, hR, hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hcb hva hR
    refine ⟨_, hcb, ho, ⟨vs, hva, Specs.ChunkSelect.RunsAtF.toRunsAt hR⟩, ?_⟩
    exact (kHeap_upd signBody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkKeyWhile.«head_pos_runs») rfl rfl hb, ho, hq, hu⟩

theorem mem_takeWhile_pred' {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
      cases hp : p a
      · simp [List.takeWhile, hp] at h
      · simp only [List.takeWhile, hp, List.mem_cons] at h
        rcases h with rfl | h
        · exact hp
        · exact mem_takeWhile_pred' h

/-- **`head_pos_runs` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は区切り `[キー, 要素の配列]` の列で、どのキーも
`:pos`、どの区切りも空でなく、中の要素はどれも `xs` の正の要素。 -/
theorem head_pos_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (Value × List Value)),
      table ckwMs (k + 6) "head_pos_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ RunsAt st'.heap vs runs ∧ runs = (signRuns xs).takeWhile isPos ∧
      ∀ r ∈ runs, r.1 = .sym "pos" ∧ r.2 ≠ [] ∧ ∀ x ∈ r.2, ∃ n ∈ xs, x = .int n ∧ 0 < n := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := head_pos_runs_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, _, hrun, ho, hva, hR, rfl, ?_⟩
  intro r hr
  have hr1 : r ∈ signRuns xs := (List.takeWhile_prefix _).subset hr
  have hp : r.1 = .sym "pos" := by simpa [isPos] using mem_takeWhile_pred' hr
  refine ⟨hp, chunkRunsK_ne_nil _ r hr1, ?_⟩
  intro x hx
  obtain ⟨n, hn, hk, rfl⟩ := keyRuns_elem hr1 hx
  refine ⟨n, hn, rfl, ?_⟩
  rw [hp] at hk
  unfold signKey at hk
  split at hk
  · simp at hk
  · split at hk
    · assumption
    · simp at hk

/-! #### `after_pos_runs`（`drop_while`） -/

/-- **`after_pos_runs` の呼び出しの仕様**: `xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.drop_while { |k, _v| k == :pos }`
は新しい配列を返し、その中身は、符号の区切りのうち先頭から続くキーが `:pos` のものを捨てた残り。 -/
theorem after_pos_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ckwMs (k + 6) "after_pos_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ RunsAt st'.heap vs ((signRuns xs).dropWhile isPos)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ckwMs (k + 5)) ChunkKeyWhile.«after_pos_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ RunsAt S2.heap vs ((signRuns xs).dropWhile isPos)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeyWhile.Code.«after_pos_runs_eq»]
    simp only [ChunkKeyWhile.Code.«after_pos_runs», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [show (Expr.ite (.binop .eq (.var "x") (.int 0)) .nil (.ite (.binop .gt (.var "x") (.int 0)) (.sym "pos") (.sym "neg")))
      = signBody from rfl, k_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ :=
      ckw_chunk_enumr sign_proc_call k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := kHeap signBody st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, kHeap, L]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map signKey
    have hlen : ks.length = ys.length := by simp [ks, ys]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "k" E = none ∧ List.lookup "_v" E = none ∧ List.lookup "xs" E = some (.ref "Array" pa))
    have hsel := enumr_chunk_drop_whileK (ms := ckwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c) (h := H)
      (ys := ys) (ks := ks) (sel := isPos) (ckwMs_nodef _ (by simp))
      (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
      (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact signKey_ok n)
      (yieldBlkO ["k", "_v"] ["k", "_v"] ((do binop .eq (← var "k") (← symLit "pos") : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0], by simp [E0], by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
        subst hvq
        let run := (chunkRunsK (ks.zip ys))[i]
        have hN : NormKey run.1 := signRuns_norm (xs := xs) (List.getElem_mem hi')
        have hbody := pos_body (k + 5) c (s := { s with env := (E.set "k" run.1).set "_v" (.ref "Array" r), frames := F0 })
          hN (by dsimp only; rw [lookup_set_ne _ _ (by decide), lookup_set_self])
        obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step (H' := s.heap) c hF hEa hEb hq hbody
        refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ (by decide) (by decide), hEx]⟩⟩, ?_⟩
        by_cases hP : (chunkRunsK (ks.zip ys))[i].1 = .sym "pos" <;> simp [isPos, Value.truthy, run, hP])
    obtain ⟨vs, s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hva, hR, hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hcb hva hR
    refine ⟨_, hcb, ho, ⟨vs, hva, Specs.ChunkSelect.RunsAtF.toRunsAt hR⟩, ?_⟩
    exact (kHeap_upd signBody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkKeyWhile.«after_pos_runs») rfl rfl hb, ho, hq, hu⟩

theorem head_dropWhile_not {α : Type} {p : α → Bool} : ∀ {l : List α} {r : α}, (l.dropWhile p).head? = some r → p r = false
  | [], _, h => by simp at h
  | a :: l, r, h => by
      cases hp : p a
      · simp [List.dropWhile, hp] at h; subst h; exact hp
      · simp only [List.dropWhile, hp] at h
        exact head_dropWhile_not h

/-- **`after_pos_runs` の仕様**（`head_pos_runs` との関係）: `head_pos_runs` の区切りのあとに `after_pos_runs` の区切りを
つなぐと、符号の区切り全体になる。`after_pos_runs` の区切りの先頭は（あれば）キーが `:pos` でない。 -/
theorem after_pos_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value) (runs : List (Value × List Value)),
      table ckwMs (k + 6) "after_pos_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some vs ∧ RunsAt st'.heap vs runs ∧
      (signRuns xs).takeWhile isPos ++ runs = signRuns xs ∧ ∀ r, runs.head? = some r → r.1 ≠ .sym "pos" := by
  obtain ⟨st', hrun, ho, ⟨vs, hva, hR⟩, -⟩ := after_pos_runs_call k pa xs c st ha hfuel
  refine ⟨_, st', vs, _, hrun, ho, hva, hR, List.takeWhile_append_dropWhile, ?_⟩
  intro r hr
  have := head_dropWhile_not hr
  simpa [isPos] using this

/-! #### `split_runs`（`partition`） -/

/-- **`split_runs` の呼び出しの仕様**: `xs.chunk { |x| x.even? ? :even : :odd }.partition { |_k, v| v.size >= 2 }` は新しい配列の組
`[ts, fs]` を返し、`ts` は偶奇の区切りのうち長さ2以上のもの、`fs` はそれ以外を、どちらも順に `[キー, 要素の配列]` で並べたもの。 -/
theorem split_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ q st' ts fs, table ckwMs (k + 6) "split_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧
      arrGet st'.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet st'.heap (st.heap.length + 4) = some ts ∧ RunsAt st'.heap ts ((parRuns xs).filter longR) ∧
      arrGet st'.heap (st.heap.length + 3) = some fs ∧ RunsAt st'.heap fs ((parRuns xs).filter (fun r => !longR r)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ q S2 ts fs, denote (table ckwMs (k + 5)) ChunkKeyWhile.«split_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" q), S2) ∧
      S2.out = st.out ∧
      arrGet S2.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet S2.heap (st.heap.length + 4) = some ts ∧ RunsAt S2.heap ts ((parRuns xs).filter longR) ∧
      arrGet S2.heap (st.heap.length + 3) = some fs ∧ RunsAt S2.heap fs ((parRuns xs).filter (fun r => !longR r)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeyWhile.Code.«split_runs_eq»]
    simp only [ChunkKeyWhile.Code.«split_runs», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [show (Expr.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")) = parBody from rfl, k_procM]
    simp only [bindO_ok]
    obtain ⟨fs, hd, hfs, hrecv, hmeth, hw, ha', hkey⟩ :=
      ckw_chunk_enumr par_proc_call k pa xs c st [("xs", Value.ref "Array" pa)] ha
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let L := st.heap.length
    let H := kHeap parBody st.heap pa fs
    have hHl : H.length = L + 3 := by simp [H, kHeap, L]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map parKey
    have hlen : ks.length = ys.length := by simp [ks, ys]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    let F0 := st.frames
    let I : St → Prop := fun s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "_k" E = none ∧ List.lookup "v" E = none ∧ List.lookup "xs" E = some (.ref "Array" pa))
    have hsel := enumr_chunk_partition_selK (ms := ckwMs) (k := k) (a := L + 2) (w := L + 1) (b := pa) (p := L) (c := c)
      (h := H) (ys := ys) (ks := ks) (sel := longR) (ckwMs_nodef _ (by simp))
      (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) (ckwMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen
      (by simp [ys]; omega) (fun i hi k' c' s hm hu => hkey i hi k' c' s hm hu)
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact parKey_ok n)
      (yieldBlkO ["_k", "v"] ["_k", "v"]
        ((do binop .ge (← dispatch (table ckwMs (k + 5)) (← var "v") "size" []) (← lit 2) : RubyM Value) c))
      (St.mk E0 st.out H (E0 :: F0)) I rfl
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0], by simp [E0], by simp [E0]⟩⟩ (by
        intro i hi s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
        subst hvq
        let run := (chunkRunsK (ks.zip ys))[i]
        have hbody := size_ge2_body (k + 5) c (s := { s with env := (E.set "_k" run.1).set "v" (.ref "Array" r), frames := F0 })
          hr (by dsimp only; rw [lookup_set_self])
        obtain ⟨E', hy, hEa', hEb', hE'⟩ := chunk_pair_blk_step (H' := s.heap) c hF hEa hEb hq hbody
        refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ⟨ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ (by decide) (by decide), hEx]⟩⟩, ?_⟩
        by_cases hP : 2 ≤ (chunkRunsK (ks.zip ys))[i].2.length <;> simp [longR, Value.truthy, run, hP])
    obtain ⟨q, ts, fs', s', hrun, he', ⟨ho, ⟨E, hF, -, -, -⟩⟩, hq, hpa, hta, hfa, hT, hF', hu⟩ := hsel
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hpa hta hfa hT hF' hq
    refine ⟨q, _, ts, fs', hcb, ho, hpa, hta, Specs.ChunkSelect.RunsAtF.toRunsAt hT, hfa,
      Specs.ChunkSelect.RunsAtF.toRunsAt hF', ?_⟩
    exact (kHeap_upd parBody st.heap pa fs).trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨q, S2, ts, fs, hb, ho, hpa, hta, hT, hfa, hF, hu⟩ := hb
  exact ⟨q, _, ts, fs, table_call (m := ChunkKeyWhile.«split_runs») rfl rfl hb, ho, hpa, hta, hT, hfa, hF, hu⟩

theorem filter_len_add' {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have := filter_len_add' p l
    cases h : p a <;> simp [h] <;> omega

/-- **`split_runs` の仕様**（区切りのモデルを使わない形）: 組の1つ目の区切りはどれも長さ2以上、2つ目の区切りはどれも要素1つ。
どの区切りもキーは `:even` か `:odd` で、中の要素はどれも `xs` の要素でキーどおりの偶奇。2つを合わせた数は偶奇の区切りの数。 -/
theorem split_runs_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ts fs : List Value) (rt rf : List (Value × List Value)),
      table ckwMs (k + 6) "split_runs" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧ st'.out = st.out ∧
      arrGet st'.heap q = some [.ref "Array" (st.heap.length + 4), .ref "Array" (st.heap.length + 3)] ∧
      arrGet st'.heap (st.heap.length + 4) = some ts ∧ RunsAt st'.heap ts rt ∧
      arrGet st'.heap (st.heap.length + 3) = some fs ∧ RunsAt st'.heap fs rf ∧
      rt.length + rf.length = (parRuns xs).length ∧
      (∀ r ∈ rt, 2 ≤ r.2.length) ∧ (∀ r ∈ rf, r.2.length = 1) ∧
      (∀ r ∈ rt ++ rf, ∀ x ∈ r.2, ∃ n ∈ xs, x = .int n ∧
        r.1 = (if n % 2 = 0 then .sym "even" else .sym "odd")) := by
  obtain ⟨q, st', ts, fs, hrun, ho, hpa, hta, hT, hfa, hF, -⟩ := split_runs_call k pa xs c st ha hfuel
  refine ⟨q, st', ts, fs, _, _, hrun, ho, hpa, hta, hT, hfa, hF, filter_len_add' _ _, ?_, ?_, ?_⟩
  · intro r hr
    simpa [longR] using (List.mem_filter.1 hr).2
  · intro r hr
    obtain ⟨hr1, hr2⟩ := List.mem_filter.1 hr
    have hne := chunkRunsK_ne_nil _ r hr1
    have := List.length_pos_iff.2 hne
    simp [longR] at hr2; omega
  · intro r hr x hx
    have hr1 : r ∈ parRuns xs := by
      rcases List.mem_append.1 hr with h | h
      · exact (List.mem_filter.1 h).1
      · exact (List.mem_filter.1 h).1
    obtain ⟨n, hn, hk, rfl⟩ := keyRuns_elem hr1 hx
    exact ⟨n, hn, rfl, hk⟩

end SpinelSem.Specs.ChunkKeyWhile
