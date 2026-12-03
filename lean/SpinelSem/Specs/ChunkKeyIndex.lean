import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkKeyIndex
import SpinelSem.ChunkKeyIndexLemmas
import SpinelSem.Specs.ChunkReserved

/-!
# tests/programs/chunk_key_index.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkKeyIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkKeyIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkKeyIndex.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkKeyIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_key_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkKeyIndex.program =
      { stdout := "0: even 2\n1: even 1\n2: even 3\n[2, 3]\n[]\n[[false, [1, 3]], [true, [2, 4, 6]]]\nsymbols beginning with an underscore are reserved\n[[true, [2, 4]]]\nsymbols beginning with an underscore are reserved\n[[[false, [1, 3]], [false, [5, 7, 9]]], [[true, [2]], [true, [4]]]]\nsymbols beginning with an underscore are reserved\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


set_option linter.unusedSimpArgs false

/-!
### 段階74: Enumerator を変数に入れてから `to_a` で回す `chunk` が予約された Symbol のキーで止まる

`runs_of` は `e = xs.chunk { |x| x < 0 ? :_neg : x.even? }; e.to_a`。`xs` に負の数があれば、最初の負の数より前の要素で閉じた
区切りを結果の配列に集めたあと、RuntimeError（`chunkReservedError`。`ChunkKeyIndexLemmas.lean` の `enumr_chunk_to_a_errK`）で止まる。
`each_with_index`・`filter_map`・`select`・`partition` は全体の出力の定理（`program_output`）で確かめる。
-/

open SpinelSem.Specs.ChunkReserved (negKey negBody negKey_ok reserved_neg)

/-- chunk_key_index.rb のメソッド表。 -/
def ckiMs : Methods := [ChunkKeyIndex.«show_even_runs», ChunkKeyIndex.«long_even_sizes», ChunkKeyIndex.«runs_of»,
  ChunkKeyIndex.«even_runs», ChunkKeyIndex.«split_runs»]

theorem ckiMs_free : EnumrFree ckiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ckiMs_nodef (f : String) (hf : f ∈ ["Enumerator#to_a", "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&",
    "Array#%chunk_e", procCallName]) : NoDef ckiMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem neg_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] negBody P0)) :
    table ckiMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (negKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckiMs_nodef procCallName (by simp)
  have hb : denote (table ckiMs k') negBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (negKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n < 0
    · simp [negBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, negKey, binopM_int, binop, binopO,
        evalBinOp, intBinOp, liftE, symLit]
    · simp [negBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, negKey, binopM_int, binop, binopO,
        evalBinOp, intBinOp, liftE, symLit, dispatch, dispatchO, primSendO, evalSend_even, denoteArgs_nil]
      have hbm : isBuiltinMethod (Value.int n).className "even?" = true := by
        simp [Value.className, isBuiltinMethod, builtinMethodNames]
      simp [hbm]
      rfl
  rw [table_proc_call h1 h2 h3 hh hb]

/-- **`runs_of` が RuntimeError で止まる**: `xs` に負の数があれば、`e = xs.chunk { |x| x < 0 ? :_neg : x.even? }; e.to_a` は
RuntimeError（`chunkReservedError`）で止まり、出力は変わらない。 -/
theorem runs_of_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table ckiMs (k + 6) "runs_of" [.ref "Array" pa] c st = (.error chunkReservedError, st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table ckiMs (k + 5)) ChunkKeyIndex.«runs_of».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error chunkReservedError, S2) ∧ S2.out = st.out := by
    rw [ChunkKeyIndex.Code.«runs_of_eq»]
    simp only [ChunkKeyIndex.Code.«runs_of», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] negBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := ckiMs) (k := k + 3) (b := pa) (p := L) (c := c) (st := S1)
      ckiMs_free (ckiMs_nodef _ (by simp))
    simp only [show (Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite (Expr.sym "_neg") ((Expr.var "x").send "even?" [])
      = negBody from rfl]
    rw [hd]
    simp only [bindO_ok, assign_run, var_run]
    have he : List.lookup "e" (S1.env.set "e" (.ref "Enumerator" (S1.heap.length + 1))) =
        some (.ref "Enumerator" (S1.heap.length + 1)) := lookup_set_self _ _ _
    simp only [he]
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "to_a") = "Enumerator#to_a" from rfl]
    -- 最初の負の数の位置
    let j := xs.findIdx (fun n => decide (n < 0))
    have hj : j < xs.length := List.findIdx_lt_length_of_exists (by obtain ⟨x, hx, hx0⟩ := hneg; exact ⟨x, hx, by simpa using hx0⟩)
    have hjneg : xs[j] < 0 := by simpa using List.findIdx_getElem (w := hj)
    have hpre : ∀ i (hi : i < j), ¬ xs[i]'(by omega) < 0 := by
      intro i hi; simpa using List.not_of_lt_findIdx hi
    let ys : List Value := xs.map .int
    let ks : List Value := (xs.take j).map negKey
    let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
    have hw : arrGet H S1.heap.length = some [.ref "Array" pa, .ref "Proc" L] := by simp [H, arrGet]
    have ha' : arrGet H pa = some ys := by
      have := arrGet_append_list ha ([HeapObj.proc false ["x"] negBody P0] ++
        [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    have hkl : ks.length = j := by simp [ks]; omega
    have hH : H[L]? = some (.proc false ["x"] negBody P0) := by
      simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
    have hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => H.length ≤ j) H s.heap →
        table ckiMs (k' + 1) procCallName [.ref "Proc" L, ys[i]'(by simp [ys]; omega)] c' s = (.ok ks[i], s) := by
      intro i hi k' c' s _ hu
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[i]'(by simp [ys]; omega) = .int (xs[i]'(by omega)) := by simp [ys]
      have hki : ks[i] = negKey (xs[i]'(by omega)) := by simp [ks]
      rw [hyi, hki]
      exact neg_proc_call _ hh
    have hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => H.length ≤ j) H s.heap →
        table ckiMs (k' + 1) procCallName [.ref "Proc" L, ys[ks.length]'(by simp [ys]; omega)] c' s = (.ok (.sym "_neg"), s) := by
      intro k' c' s _ hu
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[ks.length]'(by simp [ys]; omega) = .int (xs[j]) := by simp [ys, hkl]
      rw [hyi, neg_proc_call _ hh]
      simp [negKey, hjneg]
    have hck : ∀ v ∈ ks, ChunkKey v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hki : ks[i] = negKey (xs[i]'(by simp [ks] at hi; omega)) := by simp [ks]
      rw [hki]
      exact negKey_ok (hpre i (by simp [ks] at hi; omega))
    obtain ⟨s', hrun, ho, -⟩ := enumr_chunk_to_a_errK (ms := ckiMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length)
      (b := pa) (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (r := "_neg") (f := "to_a") builtinEnumTarget_enumrToA
      (ckiMs_nodef _ (by simp)) (by decide)
      (ckiMs_nodef _ (by simp)) (ckiMs_nodef _ (by simp)) (ckiMs_nodef _ (by simp)) hfs hrecv hmeth hw ha'
      (by simp [ys]; omega) (by simp [ys]; omega) hkey hkeyr hck reserved_neg
      { S1 with env := S1.env.set "e" (.ref "Enumerator" (S1.heap.length + 1)), heap := H } rfl
    exact ⟨s', hrun, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := ChunkKeyIndex.«runs_of») rfl rfl hb, by simp [chunkReservedError, ho]⟩

end SpinelSem.Specs.ChunkKeyIndex
