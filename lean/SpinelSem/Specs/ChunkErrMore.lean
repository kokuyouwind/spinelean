import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkErrMore
import SpinelSem.ChunkErrMoreLemmas
import SpinelSem.Specs.ChunkReserved
import SpinelSem.Specs.ChunkKeys

/-!
# tests/programs/chunk_err_more.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkErrMore.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkErrMore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkErrMore.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkErrMore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_err_more.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkErrMore.program =
      { stdout := "[[false, [1, 3]], [false, [5]]]\nsymbols beginning with an underscore are reserved\n0: false 2\n1: true 3\n2: false 1\n0: false 1\nsymbols beginning with an underscore are reserved\n[[false, [1]]]\nsymbols beginning with an underscore are reserved\n[[true, [2]], [false, [5]]]\nsymbols beginning with an underscore are reserved\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階76: `reject` で回す `chunk` が予約された Symbol のキーで止まる

`odd_runs` は `xs.chunk { |x| x < 0 ? :_neg : x.even? }.reject { |k, _v| k }`。`xs` に負の数があれば、最初の負の数より前の要素で
閉じた区切りをブロックに渡したあと、RuntimeError（`chunkReservedError`。`ChunkErrMoreLemmas.lean` の `enumr_chunk_reject_errK`）で止まる。
`each_with_index`・`take_while`・`drop_while` は全体の出力の定理（`program_output`）で確かめる。
-/

open SpinelSem.Specs.ChunkReserved (negKey negBody negKey_ok reserved_neg)
open SpinelSem.Specs.ChunkKeys (pair_blk_step)

/-- chunk_err_more.rb のメソッド表。 -/
def cemMs : Methods := [ChunkErrMore.«odd_runs», ChunkErrMore.«show_runs», ChunkErrMore.«short_prefix», ChunkErrMore.«drop_odd»]

theorem cemMs_free : EnumrFree cemMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem cemMs_nodef (f : String) (hf : f ∈ ["Enumerator#reject&", "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&",
    "Array#%chunk_e", procCallName]) : NoDef cemMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem neg_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] negBody P0)) :
    table cemMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (negKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := cemMs_nodef procCallName (by simp)
  have hb : denote (table cemMs k') negBody c'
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

/-- **`odd_runs` が RuntimeError で止まる**: `xs` に負の数があれば、`xs.chunk { |x| x < 0 ? :_neg : x.even? }.reject { |k, _v| k }`
は RuntimeError（`chunkReservedError`）で止まり、出力は変わらない。 -/
theorem odd_runs_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table cemMs (k + 6) "odd_runs" [.ref "Array" pa] c st = (.error chunkReservedError, st') ∧ st'.out = st.out := by
  have hb : ∃ S2, denote (table cemMs (k + 5)) ChunkErrMore.«odd_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error chunkReservedError, S2) ∧ S2.out = st.out := by
    rw [ChunkErrMore.Code.«odd_runs_eq»]
    simp only [ChunkErrMore.Code.«odd_runs», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] negBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := cemMs) (k := k + 3) (b := pa) (p := L) (c := c) (st := S1)
      cemMs_free (cemMs_nodef _ (by simp))
    simp only [show (Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite (Expr.sym "_neg") ((Expr.var "x").send "even?" [])
      = negBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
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
    have hL : ys.length = xs.length := by simp [ys]
    have hH : H[L]? = some (.proc false ["x"] negBody P0) := by
      simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
    have hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => H.length ≤ j) H s.heap →
        table cemMs (k' + 1) procCallName [.ref "Proc" L, ys[i]'(by omega)] c' s = (.ok ks[i], s) := by
      intro i hi k' c' s _ hu
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[i]'(by omega) = .int (xs[i]'(by omega)) := by simp [ys]
      have hki : ks[i] = negKey (xs[i]'(by omega)) := by simp [ks]
      rw [hyi, hki]
      exact neg_proc_call _ hh
    have hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd (fun j => H.length ≤ j) H s.heap →
        table cemMs (k' + 1) procCallName [.ref "Proc" L, ys[ks.length]'(by omega)] c' s = (.ok (.sym "_neg"), s) := by
      intro k' c' s _ hu
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[ks.length]'(by omega) = .int (xs[j]) := by simp [ys, hkl]
      rw [hyi, neg_proc_call _ hh]
      simp [negKey, hjneg]
    have hck : ∀ v ∈ ks, ChunkKey v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hki : ks[i] = negKey (xs[i]'(by omega)) := by simp [ks]
      rw [hki]
      exact negKey_ok (hpre i (by omega))
    let Y : Blk := yieldBlkO ["k", "_v"] ["k", "_v"] ((var "k" : RubyM Value) { c with blk := c.blk })
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → List Value → St → Prop := fun _ _ s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "k" E = none ∧ List.lookup "_v" E = none)
    have hrej := enumr_chunk_reject_errK (ms := cemMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (r := "_neg") (cemMs_nodef _ (by simp)) (cemMs_nodef _ (by simp))
      (cemMs_nodef _ (by simp)) (cemMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' (by omega) (by omega) hkey hkeyr hck
      reserved_neg Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0, S1], by simp [E0, S1]⟩⟩ (by
        intro i hi vs s v ⟨ho, ⟨E, hF, hEa, hEb⟩⟩ _ _ ⟨hi', q, r, hvq, _, _, hq, hr⟩
        subst hvq
        obtain ⟨E', hy, hEa', hEb', -⟩ := pair_blk_step (body := fun c s => (var "k" : RubyM Value) c s)
          { c with blk := c.blk } hF hEa hEb hq (H' := s.heap) (w := ((chunkAccK (ks.zip ys)).2[i]'hi').1)
          (by simp [var_run, lookup_set_ne, lookup_set_self, Env.lookup_of_lookup])
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEa', hEb'⟩⟩)
    obtain ⟨s', hrun, -, vs, e', F', ho, -⟩ := hrej
    have hcb := callBlockO_exc (st := St.mk E0 S1.out H F0) hrun
    simp only [show ("Enumerator" ++ "#" ++ "reject") = "Enumerator#reject" from rfl]
    erw [hcb]
    exact ⟨_, rfl, by simpa [popFrameSt, chunkReservedError] using ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := ChunkErrMore.«odd_runs») rfl rfl hb, by simp [chunkReservedError, ho]⟩

end SpinelSem.Specs.ChunkErrMore
