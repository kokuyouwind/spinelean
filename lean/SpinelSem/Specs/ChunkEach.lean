import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkEach
import SpinelSem.ChunkEachLemmas

/-!
# tests/programs/chunk_each.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkEach.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkEach.program =
      { stdout := "[[1, 2], [2, 1], [3, 3], [1, 1]]\n[]\n3\n3\n1-2\n4-5\n7\n[2, 2, 1]\n[1, 7, 17]\n[[0, [1, 2]], [1, [3, 4, 5]], [2, [6]]]\n[\"a:2\", \"b:1\", \"c:2\"]\n3\n[[0, false, 1], [1, true, 2]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階60: ブロックを覚える `chunk` の Enumerator の `each`

`count_runs` は `xs.chunk { |x| x.even? }` の Enumerator を `each` で回し、区切りの数を数える。`%chunk_e` が組の配列と Enumerator を
作ること（`arr_chunk_enumr`）と、その Enumerator の `each` が区切りを順に渡すこと（`enumr_chunk_each_yields`）を組み合わせる。
ブロック `{ |_k, _v| n += 1 }` は、`each` を呼ぶときに積んだ呼び出し元の変数（`frames` の先頭）の `n` を増やす。
-/

/-- chunk_each.rb のメソッド表。 -/
def ceMs : Methods := [ChunkEach.«run_lengths», ChunkEach.«longest_run», ChunkEach.«count_runs»]

theorem ceMs_free : EnumrFree ceMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ceMs_nodef (f : String) (hf : f ∈ ["Enumerator#each&", "Array#%chunk_y&", "Array#%chunk_p&", "Array#%chunk_e", procCallName]) :
    NoDef ceMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 偶奇をキーにした区切り。 -/
def evenRuns (xs : List Int) : List (Value × List Value) :=
  chunkRuns ((xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map .int))

/-- `count_runs` のブロック `{ |_k, _v| n += 1 }` の1回: 呼び出し元の変数（`frames` の先頭）の `n` を1つ増やす。 -/
theorem count_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {i : Nat} {q : Nat} {kv rv : Value}
    (hF : s.frames = E :: F) (hn : List.lookup "n" E = some (.int i)) (hk : List.lookup "_k" E = none)
    (hv : List.lookup "_v" E = none) (hq : arrGet s.heap q = some [kv, rv]) (hfit : Fits c.mode ((i : Int) + 1)) :
    ∃ E', yieldBlkO ["_k", "_v"] ["_k", "_v"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c) [.ref "Array" q] s =
      (.ok (.int ((i : Int) + 1)), { s with frames := E' :: F }) ∧
      List.lookup "n" E' = some (.int ((i : Int) + 1)) ∧ List.lookup "_k" E' = none ∧ List.lookup "_v" E' = none := by
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let B : Env := (E.set "_k" kv).set "_v" rv
  have hnB : List.lookup "n" B = some (.int i) := by
    simp only [B]; rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hn]
  refine ⟨restoreVars E ["_k", "_v"] (B.set "n" (.int ((i : Int) + 1))), ?_, ?_, ?_, ?_⟩
  · have hnB' : ((E.set "_k" kv).set "_v" rv).lookup "n" = .int i := Env.lookup_of_lookup hnB
    rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs, hq, RubyM.bind_run, var_run, lit_run h1, bindO_ok,
      binop, binopO, liftE, assign_run, hnB', evalBinOp_add hfit, handleO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]
  · exact restoreVars_lookup_none _ hk _ (.inr (by simp))
  · exact restoreVars_lookup_none _ hv _ (.inr (by simp))

/-- **`count_runs` の仕様**: どんな Integer の配列 `xs` でも、`xs.chunk { |x| x.even? }.each { |_k, _v| n += 1 }` で数えた
区切りの数は、偶奇をキーにした `chunk` の区切りのモデル `evenRuns xs` の長さ。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem count_runs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table ceMs (k + 5) "count_runs" [.ref "Array" pa] c st = (.ok (.int (evenRuns xs).length), st') ∧
      st'.out = st.out := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2, denote (table ceMs (k + 4)) ChunkEach.«count_runs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.int (evenRuns xs).length), S2) ∧ S2.out = st.out := by
    rw [ChunkEach.Code.«count_runs_eq»]
    simp only [ChunkEach.Code.«count_runs», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
    let L := st.heap.length
    let P0 : Env := procEnv [("n", Value.int 0), ("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("n", Value.int 0), ("xs", Value.ref "Array" pa)] st.out
      (st.heap ++ [HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := ceMs) (k := k + 2) (b := pa) (p := L) (c := c) (st := S1)
      ceMs_free (ceMs_nodef _ (by simp))
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM]
    let ys : List Value := xs.map .int
    let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
    let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
    have hw : arrGet H S1.heap.length = some [.ref "Array" pa, .ref "Proc" L] := by simp [H, arrGet]
    have ha' : arrGet H pa = some ys := by
      have := arrGet_append_list ha ([HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0] ++
        [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    have hlen : ks.length = ys.length := by simp [ks, ys]
    have hL : ys.length = xs.length := by simp [ys]
    have hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = H ++ t) →
        table ceMs (k' + 1) procCallName [.ref "Proc" L, ys[i]] c' s = (.ok (ks[i]'(by omega)), s) := by
      intro i hi k' c' s _ ⟨t, ht⟩
      obtain ⟨h1, h2, h3⟩ := ceMs_nodef procCallName (by simp)
      have hh : s.heap[L]? = some (.proc false ["x"] ((Expr.var "x").send "even?" []) P0) := by
        rw [ht]; simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
      have hyi : ys[i] = .int (xs[i]'(by omega)) := by simp [ys]
      have hki : ks[i]'(by omega) = .bool (xs[i]'(by omega) % 2 == 0) := by simp [ks]
      have hb : denote (table ceMs k') ((Expr.var "x").send "even?" []) c'
          { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [ys[i]] s.heap) } =
          (.ok (ks[i]'(by omega)), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [ys[i]] s.heap) }) := by
        rw [yieldArgs_one, hyi, hki]
        simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, dispatch, dispatchO, primSendO, evalSend_even, liftE,
          denoteArgs_nil]
        intro h; exact absurd h (by simp [Value.className, isBuiltinMethod, builtinMethodNames])
      rw [table_proc_call h1 h2 h3 hh hb]
    let Y : Blk := yieldBlkO ["_k", "_v"] ["_k", "_v"] ((do
        let a ← var "n"
        let b ← lit 1
        let r ← binop BinOp.add a b
        assign "n" r : RubyM Value) c)
    have hcy := enumr_chunk_each_yields (ms := ceMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (ceMs_nodef _ (by simp)) (ceMs_nodef _ (by simp))
      (ceMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen (by omega) hkey
      (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: F0 ∧
      List.lookup "n" E = some (.int (i : Int)) ∧ List.lookup "_k" E = none ∧ List.lookup "_v" E = none
    have hruns : (chunkRuns (ks.zip ys)).length ≤ xs.length := by
      have := chunkRuns_length_le (ks.zip ys); simpa [ks, ys] using this
    obtain ⟨r, s', hrun, -, -, hJn⟩ := hcy Y (St.mk E0 S1.out H (E0 :: F0)) J trivial ⟨[], by simp⟩
      (fun _ _ _ h => h) (fun _ _ _ h => h) ⟨rfl, E0, rfl, rfl, rfl, rfl⟩ (by
        intro i hi s v ⟨ho, E, hF, hn, hk, hv⟩ _ ⟨_, q, r, hvq, hq, _⟩
        subst hvq
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, hn', hk', hv'⟩ := count_blk_step c hF hn hk hv hq hfit
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, E', rfl, by simpa using hn', hk', hv'⟩)
    obtain ⟨ho, E, hF, hn, -, -⟩ := hJn
    have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
    refine ⟨{ s' with env := E, frames := F0 }, ?_, ?_⟩
    · erw [hcb]
      simp [bindO_ok, hn]
      rfl
    · exact ho
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ChunkEach.«count_runs») rfl rfl hb, ho⟩

end SpinelSem.Specs.ChunkEach
