import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkRaise
import SpinelSem.TakeWhileErrLemmas
import SpinelSem.Specs.EndlessTake

/-!
# tests/programs/chunk_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkRaise.program =
      { stdout := "[[true, [2, 4]], [false, [1, 3]], [true, [6]]]\n[[true, [2, 4]], [true, [6]]]\n[[[true, [2, 2]]], [[false, [1]], [false, [5]]]]\nruns: negative\neven_runs: negative\nsplit_runs: negative\nruns: negative\neven_runs: negative\nsplit_runs: negative\nruns: negative\neven_runs: negative\nsplit_runs: negative\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階87: `chunk` のブロックが例外を起こすときの `to_a`・`select`・`partition`

3つのメソッドは、どれも `xs.chunk { |x| raise ArgumentError, "negative" if x < 0; x.even? }` の Enumerator を回す。`xs` に負の数が
あれば、最初の負の数より前で閉じた区切りを集める（`to_a`）か、ブロックに渡したあと（`select`・`partition`）、ArgumentError で止まり、
出力は変わらない。補題は `ChunkKeyIndexLemmas.lean` の `enumr_chunk_to_a_errG`・`enumr_chunk_select_errG`・`enumr_chunk_partition_errG`。
ブロックの本体 `ckBody` とキー `evenKey` は段階86 の `Specs/EndlessTake.lean` と同じ。
-/

open SpinelSem.Specs.ChunkKeys (pair_blk_step)
open SpinelSem.Specs.EndlessTake (ckBody evenKey)

/-- chunk_raise.rb のメソッド表。 -/
def crMs : Methods := [ChunkRaise.«runs», ChunkRaise.«even_runs», ChunkRaise.«split_runs»]

theorem crMs_free : EnumrFree crMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem crMs_nodef (f : String) (hf : f ∈ ["Enumerator#to_a", "Enumerator#select&", "Enumerator#partition&",
    "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&", "Array#%chunk_e", procCallName]) : NoDef crMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- ブロックの Proc を 0 以上の Integer で呼ぶと、状態を変えずに `x.even?` を返す。 -/
theorem ck_proc_ok {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int) (hn : 0 ≤ n)
    (hh : s.heap[L]? = some (.proc false ["x"] ckBody P0)) :
    table crMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (evenKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := crMs_nodef procCallName (by simp)
  have h0 : ¬ n < 0 := by omega
  have hb : denote (table crMs k') ckBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (evenKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [ckBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, evenKey, binop, binopO,
      evalBinOp, intBinOp, liftE, dispatch, dispatchO, primSendO, evalSend_even, denoteArgs_nil]
    have hbm : isBuiltinMethod (Value.int n).className "even?" = true := by
      simp [Value.className, isBuiltinMethod, builtinMethodNames]
    simp [hbm]
    rfl
  rw [table_proc_call h1 h2 h3 hh hb]

/-- ブロックの Proc を負の Integer で呼ぶと、状態を変えずに ArgumentError で止まる。 -/
theorem ck_proc_err {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int) (hn : n < 0)
    (hh : s.heap[L]? = some (.proc false ["x"] ckBody P0)) :
    table crMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.error (.exc "ArgumentError" "negative"), s) := by
  obtain ⟨h1, h2, h3⟩ := crMs_nodef procCallName (by simp)
  have hb : denote (table crMs k') ckBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.error (.exc "ArgumentError" "negative"), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [ckBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, binop, binopO, liftE, evalBinOp_lt, hn]
  have := table_proc_call_exc h1 h2 h3 hh hb
  simpa using this

/-- `chunk` の Enumerator を作ったあとのヒープ: 元のヒープ `h0` の後ろに、ブロックの Proc（番地 `h0.length`）、
`[xs, Proc]` の配列（番地 `h0.length + 1`）、Enumerator のフィールド（番地 `h0.length + 2`）。 -/
def ckHeap (h0 : Heap) (pa : Nat) (P0 : Env) (fs : List (String × Value)) : Heap :=
  (h0 ++ [HeapObj.proc false ["x"] ckBody P0]) ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" h0.length], HeapObj.fields fs]

/-- **3つのメソッドに共通の前提**: `xs` に負の数があれば、最初の負の数より前の要素のキー `ks`（どれも `ChunkKey`）を返したあと、
最初の負の数でブロックが ArgumentError を起こす（`ChunkStop`）。 -/
theorem ck_facts (pa : Nat) (xs : List Int) (c : Ctx) (h0 : Heap) (P0 : Env) (fs : List (String × Value))
    (ha : arrGet h0 pa = some (xs.map .int)) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ (ks : List Value) (hj : ks.length < (xs.map Value.int).length),
      arrGet (ckHeap h0 pa P0 fs) (h0 ++ [HeapObj.proc false ["x"] ckBody P0]).length =
        some [.ref "Array" pa, .ref "Proc" h0.length] ∧
      arrGet (ckHeap h0 pa P0 fs) pa = some (xs.map .int) ∧
      (∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => (ckHeap h0 pa P0 fs).length ≤ j) (ckHeap h0 pa P0 fs) s.heap →
        table crMs (k' + 1) procCallName [.ref "Proc" h0.length, (xs.map Value.int)[i]'(by omega)] c' s = (.ok ks[i], s)) ∧
      ChunkStop (fun j => (ckHeap h0 pa P0 fs).length ≤ j) crMs c.mode (ckHeap h0 pa P0 fs) h0.length
        (xs.map Value.int)[ks.length] (.exc "ArgumentError" "negative") ∧
      (∀ v ∈ ks, ChunkKey v) := by
  let H := ckHeap h0 pa P0 fs
  let L := h0.length
  let j := xs.findIdx (fun n => decide (n < 0))
  have hj : j < xs.length := List.findIdx_lt_length_of_exists (by obtain ⟨x, hx, hx0⟩ := hneg; exact ⟨x, hx, by simpa using hx0⟩)
  have hjneg : xs[j] < 0 := by simpa using List.findIdx_getElem (w := hj)
  have hpre : ∀ i (hi : i < j), ¬ xs[i]'(by omega) < 0 := by
    intro i hi; simpa using List.not_of_lt_findIdx hi
  let ks : List Value := (xs.take j).map evenKey
  have hkl : ks.length = j := by simp [ks]; omega
  have hH : H[L]? = some (.proc false ["x"] ckBody P0) := by simp [H, ckHeap, L]
  refine ⟨ks, by simp; omega, by simp [ckHeap, arrGet], ?_, ?_, ?_, ?_⟩
  · have := arrGet_append_list ha ([HeapObj.proc false ["x"] ckBody P0] ++
      [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
    simpa [ckHeap] using this
  · intro i hi k' c' s _ hu
    have hh := hu.getElem? (by simp [ckHeap, L]) hH
    have hki : ks[i] = evenKey (xs[i]'(by omega)) := by simp [ks]
    simp only [List.getElem_map, hki]
    exact ck_proc_ok _ (by have := hpre i (by omega); omega) hh
  · refine .inr ⟨"ArgumentError", "negative", .nil, rfl, fun k' c' s _ hu => ⟨s, ?_, rfl, [], by simp⟩⟩
    have hh := hu.getElem? (by simp [ckHeap, L]) hH
    have hyi : (xs.map Value.int)[ks.length]'(by simp; omega) = .int (xs[j]) := by simp [hkl]
    rw [hyi]
    exact ck_proc_err _ hjneg hh
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hki : ks[i] = evenKey (xs[i]'(by simp [ks] at hi; omega)) := by simp [ks]
    rw [hki]
    exact .inl (.inl (.inr (.inl ⟨_, rfl⟩)))

/-- **`runs` が ArgumentError で止まる**: `xs` に負の数があれば、`e = xs.chunk { ... }; e.to_a` は ArgumentError で止まり、
出力は変わらない。 -/
theorem runs_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table crMs (k + 6) "runs" [.ref "Array" pa] c st = (.error (.exc "ArgumentError" "negative"), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table crMs (k + 5)) ChunkRaise.«runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error (.exc "ArgumentError" "negative"), S2) ∧
      S2.out = st.out := by
    rw [ChunkRaise.Code.«runs_eq»]
    simp only [ChunkRaise.Code.«runs», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup]
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] ckBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := crMs) (k := k + 3) (b := pa) (p := st.heap.length)
      (c := c) (st := S1) crMs_free (crMs_nodef _ (by simp))
    simp only [show Expr.seq ((Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite
        (Expr.raiseC "ArgumentError" (Expr.str "negative")) Expr.nil) ((Expr.var "x").send "even?" []) = ckBody from rfl]
    rw [hd]
    simp only [bindO_ok, assign_run]
    have he : List.lookup "e" (S1.env.set "e" (.ref "Enumerator" (S1.heap.length + 1))) =
        some (.ref "Enumerator" (S1.heap.length + 1)) := lookup_set_self _ _ _
    simp only [he]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    obtain ⟨ks, hj, hw, ha', hkey, hstop, hck⟩ := ck_facts pa xs c st.heap P0 fs ha hneg
    obtain ⟨s', hrun, ho, -⟩ := enumr_chunk_to_a_errG (ms := crMs) (k := k) (a := S1.heap.length + 1)
      (w := S1.heap.length) (b := pa) (p := st.heap.length) (c := c) (h := ckHeap st.heap pa P0 fs) (f := "to_a")
      builtinEnumTarget_enumrToA (crMs_nodef _ (by simp)) (by decide)
      (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) hfs hrecv hmeth hw ha'
      hj (by simp; omega) hkey hstop hck
      { S1 with env := S1.env.set "e" (.ref "Enumerator" (S1.heap.length + 1)), heap := ckHeap st.heap pa P0 fs } rfl
    exact ⟨s', hrun, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := ChunkRaise.«runs») rfl rfl hb, by simp [ho]⟩

/-- `select`・`partition` のブロック `{ |k, _v| k }` は、渡された `[キー, 区切りの配列]` のキーを返す。変数の積み（`frames`）の
形は保つ。 -/
theorem k_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {q : Nat} {kv rv : Value}
    (hF : s.frames = E :: F) (ha : List.lookup "k" E = none) (hb : List.lookup "_v" E = none)
    (hq : arrGet s.heap q = some [kv, rv]) :
    ∃ E', yieldBlkO ["k", "_v"] ["k", "_v"] ((var "k" : RubyM Value) { c with blk := c.blk }) [.ref "Array" q] s =
        (.ok kv, { s with frames := E' :: F }) ∧ List.lookup "k" E' = none ∧ List.lookup "_v" E' = none := by
  obtain ⟨E', hy, h1, h2, -⟩ := pair_blk_step (body := fun c s => (var "k" : RubyM Value) c s) { c with blk := c.blk }
    hF ha hb hq (H' := s.heap) (w := kv) (by
      simp only [var_run]
      rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide : "k" ≠ "_v"), lookup_set_self])])
  exact ⟨E', hy, h1, h2⟩

/-- **`even_runs` が ArgumentError で止まる**: `xs` に負の数があれば、`xs.chunk { ... }.select { |k, _v| k }` は、最初の負の数より
前で閉じた区切りをブロックに渡したあと ArgumentError で止まり、出力は変わらない。 -/
theorem even_runs_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table crMs (k + 6) "even_runs" [.ref "Array" pa] c st = (.error (.exc "ArgumentError" "negative"), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table crMs (k + 5)) ChunkRaise.«even_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error (.exc "ArgumentError" "negative"), S2) ∧
      S2.out = st.out := by
    rw [ChunkRaise.Code.«even_runs_eq»]
    simp only [ChunkRaise.Code.«even_runs», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup]
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] ckBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := crMs) (k := k + 3) (b := pa) (p := st.heap.length)
      (c := c) (st := S1) crMs_free (crMs_nodef _ (by simp))
    simp only [show Expr.seq ((Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite
        (Expr.raiseC "ArgumentError" (Expr.str "negative")) Expr.nil) ((Expr.var "x").send "even?" []) = ckBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
    obtain ⟨ks, hj, hw, ha', hkey, hstop, hck⟩ := ck_facts pa xs c st.heap P0 fs ha hneg
    let H := ckHeap st.heap pa P0 fs
    let Y : Blk := yieldBlkO ["k", "_v"] ["k", "_v"] ((var "k" : RubyM Value) { c with blk := c.blk })
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → List Value → St → Prop := fun _ _ s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "k" E = none ∧ List.lookup "_v" E = none)
    have hsel := enumr_chunk_select_errG (ms := crMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := st.heap.length) (c := c) (h := H) (f := "select") builtinEnumTarget_enumrSelect (crMs_nodef _ (by simp [blockName]))
      (by decide) (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) hfs hrecv hmeth hw ha'
      hj (by simp; omega) hkey hstop hck
      Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0, S1], by simp [E0, S1]⟩⟩ (by
        intro i hi vs s v ⟨ho, ⟨E, hF, hEa, hEb⟩⟩ _ _ ⟨_, q, r, hvq, _, _, hq, _⟩
        subst hvq
        obtain ⟨E', hy, hEa', hEb'⟩ := k_blk_step c hF hEa hEb hq
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEa', hEb'⟩⟩)
    obtain ⟨s', hrun, -, vs, e', F', ho, -⟩ := hsel
    have hcb := callBlockO_exc (st := St.mk E0 S1.out H F0) hrun
    erw [hcb]
    exact ⟨_, rfl, by simpa [popFrameSt, excFix] using ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := ChunkRaise.«even_runs») rfl rfl hb, by simp [ho]⟩

/-- **`split_runs` が ArgumentError で止まる**: `xs` に負の数があれば、`xs.chunk { ... }.partition { |k, _v| k }` は、最初の負の数
より前で閉じた区切りをブロックに渡して2つに分けたあと ArgumentError で止まり、出力は変わらない。 -/
theorem split_runs_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table crMs (k + 6) "split_runs" [.ref "Array" pa] c st = (.error (.exc "ArgumentError" "negative"), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table crMs (k + 5)) ChunkRaise.«split_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error (.exc "ArgumentError" "negative"), S2) ∧
      S2.out = st.out := by
    rw [ChunkRaise.Code.«split_runs_eq»]
    simp only [ChunkRaise.Code.«split_runs», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup]
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] ckBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := crMs) (k := k + 3) (b := pa) (p := st.heap.length)
      (c := c) (st := S1) crMs_free (crMs_nodef _ (by simp))
    simp only [show Expr.seq ((Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite
        (Expr.raiseC "ArgumentError" (Expr.str "negative")) Expr.nil) ((Expr.var "x").send "even?" []) = ckBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
    obtain ⟨ks, hj, hw, ha', hkey, hstop, hck⟩ := ck_facts pa xs c st.heap P0 fs ha hneg
    let H := ckHeap st.heap pa P0 fs
    let Y : Blk := yieldBlkO ["k", "_v"] ["k", "_v"] ((var "k" : RubyM Value) { c with blk := c.blk })
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → List Value → List Value → St → Prop := fun _ _ _ s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "k" E = none ∧ List.lookup "_v" E = none)
    have hpart := enumr_chunk_partition_errG (ms := crMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length)
      (b := pa) (p := st.heap.length) (c := c) (h := H) (crMs_nodef _ (by simp))
      (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) (crMs_nodef _ (by simp)) hfs hrecv hmeth hw ha'
      hj (by simp; omega) hkey hstop hck
      Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0, S1], by simp [E0, S1]⟩⟩ (by
        intro i hi ts fs' s v ⟨ho, ⟨E, hF, hEa, hEb⟩⟩ _ _ ⟨_, q, r, hvq, _, _, hq, _⟩
        subst hvq
        obtain ⟨E', hy, hEa', hEb'⟩ := k_blk_step c hF hEa hEb hq
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEa', hEb'⟩⟩)
    obtain ⟨s', hrun, -, ts, fs', e', F', ho, -⟩ := hpart
    have hcb := callBlockO_exc (st := St.mk E0 S1.out H F0) hrun
    erw [hcb]
    exact ⟨_, rfl, by simpa [popFrameSt, excFix] using ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := ChunkRaise.«split_runs») rfl rfl hb, by simp [ho]⟩

end SpinelSem.Specs.ChunkRaise
