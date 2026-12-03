import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkMap
import SpinelSem.ChunkMapLemmas

/-!
# tests/programs/chunk_map.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkMap.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkMap.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkMap.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkMap

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_map.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkMap.program =
      { stdout := "[2, 3, 1]\n[]\n[true, false, true]\n[[false, 2], [true, 1], [false, 1]]\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階63: ブロックを覚える `chunk` の Enumerator の `map`

`run_sizes` は `xs.chunk { |x| x.even? }` の Enumerator を `map { |_k, v| v.size }` で回し、区切りの長さの配列を返す。
`%chunk_e` が組の配列と Enumerator を作ること（`arr_chunk_enumr`）と、その Enumerator の `map` が区切りを順にブロックに渡して
値を集めること（`enumr_chunk_map`）を組み合わせる。
-/

/-- chunk_map.rb のメソッド表。 -/
def cmMs : Methods := [ChunkMap.«run_sizes», ChunkMap.«run_keys», ChunkMap.«run_pairs»]

theorem cmMs_free : EnumrFree cmMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem cmMs_nodef (f : String) (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&",
    "Array#%chunk_e", procCallName]) : NoDef cmMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 偶奇をキーにした区切り。 -/
def evenRuns (xs : List Int) : List (Value × List Value) :=
  chunkRuns ((xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map .int))

/-- 2つの引数 `|a, b|` のブロック（本体 `body`）の1回: 区切りの組の配列を分解して受け取り、本体の値を返す。呼び出し元の変数
（`frames` の先頭）は、ブロックの引数の名前のものがなければ変わらない（ブロックの中だけの変数は消える）。本体はヒープを `H'` にしてよい。 -/
theorem pair_blk_step {pa pb : String} {body : RubyM Value} (c : Ctx) {s : St} {E : Env} {F : List Env}
    {q : Nat} {kv rv w : Value} {H' : Heap} (hF : s.frames = E :: F) (ha : List.lookup pa E = none) (hb : List.lookup pb E = none)
    (hq : arrGet s.heap q = some [kv, rv])
    (hbody : body c { s with env := (E.set pa kv).set pb rv, frames := F } =
      (.ok w, { s with env := (E.set pa kv).set pb rv, frames := F, heap := H' })) :
    ∃ E', yieldBlkO [pa, pb] [pa, pb] (body c) [.ref "Array" q] s = (.ok w, { s with heap := H', frames := E' :: F }) ∧
      List.lookup pa E' = none ∧ List.lookup pb E' = none ∧ ∀ z, z ≠ pa → z ≠ pb → List.lookup z E' = List.lookup z E := by
  refine ⟨restoreVars E [pa, pb] ((E.set pa kv).set pb rv), ?_, ?_, ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs, hq, hbody, handleO, retToO, excO]
  · exact restoreVars_lookup_none _ ha _ (.inr (by simp))
  · exact restoreVars_lookup_none _ hb _ (.inr (by simp))
  · intro z hza hzb
    rw [restoreVars_lookup_notin _ (by simp [hza, hzb]), lookup_set_ne _ _ hzb, lookup_set_ne _ _ hza]


/-- `x.even?` を本体にした Proc（`xs.chunk { |x| x.even? }` のブロック）を、配列の要素で呼ぶ: 状態を変えずに偶奇を返す。 -/
theorem even_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} {n : Int}
    (hh : s.heap[L]? = some (.proc false ["x"] ((Expr.var "x").send "even?" []) P0)) :
    table cmMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (.bool (n % 2 == 0)), s) := by
  obtain ⟨h1, h2, h3⟩ := cmMs_nodef procCallName (by simp)
  have hb : denote (table cmMs k') ((Expr.var "x").send "even?" []) c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (.bool (n % 2 == 0)), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, dispatch, dispatchO, primSendO, evalSend_even, liftE,
      denoteArgs_nil]
    intro h; exact absurd h (by simp [Value.className, isBuiltinMethod, builtinMethodNames])
  rw [table_proc_call h1 h2 h3 hh hb]

/-- **`map` で区切りから値を作るメソッドの仕様の骨組み**: `xs.chunk { |x| x.even? }.map { |a, b| body }` の値は新しい配列で、
中身は区切りごとに `f` を当てたもの。前提は、ブロックの本体がヒープと出力を変えずに `f` の値を返すこと。 -/
theorem even_chunk_map {pa pb : String} (hab : pa ≠ pb) (hpa : pa ≠ "xs") (hpb : pb ≠ "xs")
    {body : RubyM Value} {f : Value × List Value → Value} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (kv : Value) (r : Nat) (run : Value × List Value), arrGet s.heap r = some run.2 → kv = run.1 →
      List.lookup pb s.env = some (.ref "Array" r) → List.lookup pa s.env = some kv →
      body c s = (.ok (f run), s)) :
    ∃ st', (do
        sendBlock (table cmMs (k + 5)) (← dispatch (table cmMs (k + 5)) (← var "xs") "%chunk_e"
          [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "map" [] (blockM [pa, pb] [pa, pb] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) = some ((evenRuns xs).map f) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
  let L := st.heap.length
  let P0 : Env := procEnv [("xs", Value.ref "Array" pa0)] []
  let S1 : St := St.mk [("xs", Value.ref "Array" pa0)] st.out
    (st.heap ++ [HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0]) st.frames
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := cmMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    cmMs_free (cmMs_nodef _ (by simp))
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let ys : List Value := xs.map .int
  let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
  let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
  have hHl : H.length = st.heap.length + 3 := by simp [H, S1]
  have hw : arrGet H S1.heap.length = some [.ref "Array" pa0, .ref "Proc" L] := by simp [H, arrGet]
  have ha' : arrGet H pa0 = some ys := by
    have := arrGet_append_list ha ([HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0] ++
      [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
    simpa [H, S1] using this
  have hlen : ks.length = ys.length := by simp [ks, ys]
  have hL : ys.length = xs.length := by simp [ys]
  have hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => H.length ≤ j) H s.heap →
      table cmMs (k' + 1) procCallName [.ref "Proc" L, ys[i]] c' s = (.ok (ks[i]'(by omega)), s) := by
    intro i hi k' c' s _ hu
    have hH : H[L]? = some (.proc false ["x"] ((Expr.var "x").send "even?" []) P0) := by
      simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [H, S1, L]) hH
    have hyi : ys[i] = .int (xs[i]'(by omega)) := by simp [ys]
    have hki : ks[i]'(by omega) = .bool (xs[i]'(by omega) % 2 == 0) := by simp [ks]
    rw [hyi, hki]
    exact even_proc_call hh
  let runs := evenRuns xs
  let Y : Blk := yieldBlkO [pa, pb] [pa, pb] (body { c with blk := c.blk })
  let E0 := S1.env
  let F0 := S1.frames
  let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
    List.lookup pa E = none ∧ List.lookup pb E = none ∧ List.lookup "xs" E = some (.ref "Array" pa0)) ∧
    vs = (runs.take i).map f
  have hmap := enumr_chunk_map (ms := cmMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa0)
    (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (cmMs_nodef _ (by simp)) (cmMs_nodef _ (by simp))
    (cmMs_nodef _ (by simp)) (cmMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen (by omega) hkey
    (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
    Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    ⟨rfl, ⟨E0, rfl, by simp [E0, S1, hpa], by simp [E0, S1, hpb], by simp [E0, S1]⟩, by simp⟩ (by
      intro i hi vs s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩, hvs⟩ _ _ ⟨hi', q, r, hvq, hq, hr⟩
      subst hvq
      obtain ⟨E', hy, hEa', hEb', hE'⟩ := pair_blk_step (body := body) { c with blk := c.blk } hF hEa hEb hq
        (hbody _ _ r runs[i] hr rfl (by dsimp only; rw [lookup_set_self]) (by dsimp only; rw [lookup_set_ne _ _ hab, lookup_set_self]; rfl))
      refine ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ hpa.symm hpb.symm, hEx]⟩, ?_⟩
      subst hvs
      have hi2 : i < runs.length := hi'
      rw [List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, List.map_append]
      rfl)
  obtain ⟨vs, s', hrun, he', hvl, hva, hu, ho, ⟨E, hF, -, -, -⟩, hvs⟩ := hmap
  have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
  simp only [show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
  rw [hHl] at hcb hva
  refine ⟨_, hcb, ho, ?_, ?_⟩
  · rw [hva, hvs]
    have : (chunkRuns (ks.zip ys)).length = runs.length := rfl
    rw [this, List.take_of_length_le (Nat.le_refl _)]
  · have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
      have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
        ([HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0] ++
          [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)


/-- **`map` のブロックが新しい配列を作る形**: `xs.chunk { |x| x.even? }.map { |a, b| [...] }` の値は新しい配列で、
その `j` 番目は、中身が `j` 番目の区切りに `g` を当てたものの配列。前提は、ブロックの本体が出力を変えずに、ヒープの末尾に
中身が `g` の値の配列を1つ作って返すこと。 -/
theorem even_chunk_map_alloc {pa pb : String} (hab : pa ≠ pb) (hpa : pa ≠ "xs") (hpb : pb ≠ "xs")
    {body : RubyM Value} {g : Value × List Value → List Value} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (kv : Value) (r : Nat) (run : Value × List Value), arrGet s.heap r = some run.2 → kv = run.1 →
      List.lookup pb s.env = some (.ref "Array" r) → List.lookup pa s.env = some kv →
      body c s = (.ok (.ref "Array" s.heap.length), { s with heap := s.heap ++ [.arr (g run)] })) :
    ∃ st', (do
        sendBlock (table cmMs (k + 5)) (← dispatch (table cmMs (k + 5)) (← var "xs") "%chunk_e"
          [← procM false ["x"] [] (.send (.var "x") "even?" [])]) "map" [] (blockM [pa, pb] [pa, pb] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ vs.length = (evenRuns xs).length ∧
        ∀ j (hj : j < vs.length) (hj' : j < (evenRuns xs).length), ∃ a, vs[j] = .ref "Array" a ∧
          arrGet st'.heap a = some (g (evenRuns xs)[j])) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
  let L := st.heap.length
  let P0 : Env := procEnv [("xs", Value.ref "Array" pa0)] []
  let S1 : St := St.mk [("xs", Value.ref "Array" pa0)] st.out
    (st.heap ++ [HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0]) st.frames
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := cmMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    cmMs_free (cmMs_nodef _ (by simp))
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let ys : List Value := xs.map .int
  let ks : List Value := xs.map (fun n => Value.bool (n % 2 == 0))
  let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
  have hHl : H.length = st.heap.length + 3 := by simp [H, S1]
  have hw : arrGet H S1.heap.length = some [.ref "Array" pa0, .ref "Proc" L] := by simp [H, arrGet]
  have ha' : arrGet H pa0 = some ys := by
    have := arrGet_append_list ha ([HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0] ++
      [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
    simpa [H, S1] using this
  have hlen : ks.length = ys.length := by simp [ks, ys]
  have hL : ys.length = xs.length := by simp [ys]
  have hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => H.length ≤ j) H s.heap →
      table cmMs (k' + 1) procCallName [.ref "Proc" L, ys[i]] c' s = (.ok (ks[i]'(by omega)), s) := by
    intro i hi k' c' s _ hu
    have hH : H[L]? = some (.proc false ["x"] ((Expr.var "x").send "even?" []) P0) := by
      simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [H, S1, L]) hH
    have hyi : ys[i] = .int (xs[i]'(by omega)) := by simp [ys]
    have hki : ks[i]'(by omega) = .bool (xs[i]'(by omega) % 2 == 0) := by simp [ks]
    rw [hyi, hki]
    exact even_proc_call hh
  let runs := evenRuns xs
  let Y : Blk := yieldBlkO [pa, pb] [pa, pb] (body { c with blk := c.blk })
  let E0 := S1.env
  let F0 := S1.frames
  let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
    List.lookup pa E = none ∧ List.lookup pb E = none ∧ List.lookup "xs" E = some (.ref "Array" pa0)) ∧
    vs.length = i ∧ ∀ j (hj : j < vs.length), ∃ a r, vs[j] = .ref "Array" a ∧ H.length < a ∧ runs[j]? = some r ∧
      arrGet s.heap a = some (g r)
  have hmap := enumr_chunk_map (ms := cmMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa0)
    (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (cmMs_nodef _ (by simp)) (cmMs_nodef _ (by simp))
    (cmMs_nodef _ (by simp)) (cmMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen (by omega) hkey
    (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact .inr (.inl ⟨_, rfl⟩))
    Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
    (fun _ _ _ _ h => h)
    (fun _ _ _ t ⟨ho, hf, hl, hall⟩ => ⟨ho, hf, hl, fun j hj => by
      obtain ⟨a, r, h1, h2, h3, h4⟩ := hall j hj
      exact ⟨a, r, h1, h2, h3, arrGet_append_list h4 t⟩⟩)
    (fun _ _ _ o ⟨ho, hf, hl, hall⟩ => ⟨ho, hf, hl, fun j hj => by
      obtain ⟨a, r, h1, h2, h3, h4⟩ := hall j hj
      refine ⟨a, r, h1, h2, h3, ?_⟩
      dsimp only
      rw [arrGet_set_ne (Nat.ne_of_lt h2)]; exact h4⟩)
    ⟨rfl, ⟨E0, rfl, by simp [E0, S1, hpa], by simp [E0, S1, hpb], by simp [E0, S1]⟩, rfl,
      fun j hj => absurd hj (by simp)⟩ (by
      intro i hi vs s v ⟨ho, ⟨E, hF, hEa, hEb, hEx⟩, hvl, hall⟩ _ hlt ⟨hi', q, r, hvq, hq, hr⟩
      subst hvq
      obtain ⟨E', hy, hEa', hEb', hE'⟩ := pair_blk_step (body := body) { c with blk := c.blk } hF hEa hEb hq
        (hbody _ _ r runs[i] hr rfl (by dsimp only; rw [lookup_set_self]) (by dsimp only; rw [lookup_set_ne _ _ hab, lookup_set_self]; rfl))
      refine ⟨_, _, hy, rfl, ⟨_, rfl⟩, ho, ⟨E', rfl, hEa', hEb', by rw [hE' _ hpa.symm hpb.symm, hEx]⟩, by simp [hvl], ?_⟩
      intro j hj
      have hi2 : i < runs.length := hi'
      by_cases hjl : j < vs.length
      · obtain ⟨a, r', h1, h2, h3, h4⟩ := hall j hjl
        exact ⟨a, r', by rw [List.getElem_append_left hjl]; exact h1, h2, h3, arrGet_append_list h4 _⟩
      · have hji : j = vs.length := by simp at hj; omega
        refine ⟨s.heap.length, runs[i], ?_, hlt, ?_, by simp [arrGet]; rfl⟩
        · rw [List.getElem_append_right (by omega)]; simp [hji]
        · rw [hji, hvl]; exact List.getElem?_eq_getElem hi2)
  obtain ⟨vs, s', hrun, he', hvl, hva, hu, ho, ⟨E, hF, -, -, -⟩, -, hall⟩ := hmap
  have hcb := callBlockO_ok (st := St.mk E0 S1.out H F0) hrun hF
  simp only [show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
  rw [hHl] at hcb hva
  refine ⟨_, hcb, ho, ⟨vs, hva, hvl, fun j hj hj2 => ?_⟩, ?_⟩
  · obtain ⟨a, r, h1, -, h3, h4⟩ := hall j hj
    rw [List.getElem?_eq_getElem hj2] at h3
    cases h3
    exact ⟨a, h1, h4⟩
  · have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
      have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
        ([HeapObj.proc false ["x"] ((Expr.var "x").send "even?" []) P0] ++
          [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)

/-- **`run_sizes` の呼び出しの仕様**: どんな Integer の配列 `xs` でも、`xs.chunk { |x| x.even? }.map { |_k, v| v.size }` は
新しい配列を返し、その中身は偶奇をキーにした区切り `evenRuns xs` のそれぞれの長さ。出力は変えず、呼び出す前からあるヒープの
オブジェクトも変えない。前提は、要素の数が繰り返しの上限より小さいこと（足し算をしないので Spinel モードでも数の範囲の前提はいらない）。 -/
theorem run_sizes_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table cmMs (k + 6) "run_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((evenRuns xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table cmMs (k + 5)) ChunkMap.«run_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((evenRuns xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkMap.Code.«run_sizes_eq»]
    exact even_chunk_map (pa := "_k") (pb := "v") (by decide) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run hr _ hv _ => by
        simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hr])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkMap.«run_sizes») rfl rfl hb, ho, hq, hu⟩

/-- **`run_sizes` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は正の Integer の列で、その和は `xs` の要素の数。 -/
theorem run_sizes_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ns : List Nat), table cmMs (k + 6) "run_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some (ns.map (fun n => .int (n : Int))) ∧
      ns.sum = xs.length ∧ ∀ n ∈ ns, 0 < n := by
  obtain ⟨st', hrun, ho, hq, -⟩ := run_sizes_call k pa xs c st ha hfuel
  refine ⟨_, st', (evenRuns xs).map (·.2.length), hrun, ho, by rw [List.map_map]; exact hq, ?_, ?_⟩
  · have := chunkRuns_sum_length ((xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map .int))
    simpa [evenRuns] using this
  · intro n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    exact List.length_pos_iff.2 (chunkRuns_ne_nil _ r hr)

/-- **`run_keys` の呼び出しの仕様**: `xs.chunk { |x| x.even? }.map { |k, _v| k }` は、区切りのキーを集めた新しい配列を返す。 -/
theorem run_keys_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table cmMs (k + 6) "run_keys" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((evenRuns xs).map (·.1)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table cmMs (k + 5)) ChunkMap.«run_keys».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((evenRuns xs).map (·.1)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkMap.Code.«run_keys_eq»]
    exact even_chunk_map (pa := "k") (pb := "_v") (by decide) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run _ hkv _ hk => by subst hkv; simp [var_run, Env.lookup_of_lookup hk])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkMap.«run_keys») rfl rfl hb, ho, hq, hu⟩

/-- **`run_keys` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は true / false の列で、となりどうしが違う（偶数の区切りと
奇数の区切りが交互に並ぶ）。数は `xs` の要素の数以下。 -/
theorem run_keys_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (bs : List Bool), table cmMs (k + 6) "run_keys" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some (bs.map .bool) ∧ AdjAll (· ≠ ·) bs ∧ bs.length ≤ xs.length := by
  obtain ⟨st', hrun, ho, hq, -⟩ := run_keys_call k pa xs c st ha hfuel
  let kxs := (xs.map (fun n => Value.bool (n % 2 == 0))).zip (xs.map Value.int)
  have hbool : ∀ r ∈ chunkRuns kxs, ∃ b, r.1 = .bool b := by
    intro r hr
    have hm := chunkRuns_key_mem kxs r hr
    obtain ⟨kx, hkx, he⟩ := List.mem_map.1 hm
    have := List.of_mem_zip hkx
    obtain ⟨n, -, hn⟩ := List.mem_map.1 this.1
    exact ⟨_, by rw [← he, ← hn]⟩
  let toB : Value → Bool := fun v => match v with | .bool b => b | _ => false
  have hvals : (chunkRuns kxs).map (·.1) = ((chunkRuns kxs).map (fun r => toB r.1)).map .bool := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    obtain ⟨b, hb⟩ := hbool r hr
    simp [hb, toB]
  refine ⟨_, st', (chunkRuns kxs).map (fun r => toB r.1), hrun, ho, by rw [← hvals]; exact hq, ?_, ?_⟩
  · have hadj := chunkRuns_keys_adj kxs
    rw [hvals, adjAll_map] at hadj
    exact adjAll_imp (fun a b h e => h (by rw [e])) _ hadj
  · have := chunkRuns_length_le kxs
    simpa [kxs] using this

/-- **`run_pairs` の呼び出しの仕様**: `xs.chunk { |x| x.even? }.map { |k, v| [k, v.size] }` は新しい配列を返し、その `j` 番目は
`[j 番目の区切りのキー, その長さ]` の新しい配列。ブロックがヒープに配列を作る形の例。 -/
theorem run_pairs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table cmMs (k + 6) "run_pairs" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧
      (∃ vs, arrGet st'.heap (st.heap.length + 3) = some vs ∧ vs.length = (evenRuns xs).length ∧
        ∀ j (hj : j < vs.length) (hj' : j < (evenRuns xs).length), ∃ a, vs[j] = .ref "Array" a ∧
          arrGet st'.heap a = some [(evenRuns xs)[j].1, .int (evenRuns xs)[j].2.length]) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table cmMs (k + 5)) ChunkMap.«run_pairs».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧
      (∃ vs, arrGet S2.heap (st.heap.length + 3) = some vs ∧ vs.length = (evenRuns xs).length ∧
        ∀ j (hj : j < vs.length) (hj' : j < (evenRuns xs).length), ∃ a, vs[j] = .ref "Array" a ∧
          arrGet S2.heap a = some [(evenRuns xs)[j].1, .int (evenRuns xs)[j].2.length]) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkMap.Code.«run_pairs_eq»]
    exact even_chunk_map_alloc (pa := "k") (pb := "v") (g := fun run => [run.1, .int run.2.length]) (by decide)
      (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run hr hkv hv hk => by
        subst hkv
        simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, Env.lookup_of_lookup hk, dispatch_array, arraySendO, hr,
          arrLit, allocO])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkMap.«run_pairs») rfl rfl hb, ho, hq, hu⟩

end SpinelSem.Specs.ChunkMap
