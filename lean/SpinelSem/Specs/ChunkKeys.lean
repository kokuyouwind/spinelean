import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkKeys
import SpinelSem.ChunkKeyLemmas

/-!
# tests/programs/chunk_keys.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkKeys.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkKeys.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkKeys.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkKeys

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_keys.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkKeys.program =
      { stdout := "[2, 1, 1]\n[]\n[:odd, :even, :odd]\n[2, 1, 1, 1, 1]\n[[false, [1]], [false, [3]], [true, [4]], [true, [6]]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


set_option linter.unusedSimpArgs false

/-!
### 段階70: キーに nil・Symbol・`:_alone` を返す `chunk` の Enumerator の `map`

`ChunkMap.lean`（段階63）の `even_chunk_map` を、キーの Proc の本体 `e` とキーの関数 `κ` で一般にした `key_chunk_map` を作り、
3つのメソッドに当てる。区切りは特別なキーを含むモデル `chunkRunsK`（`ChunkKeyLemmas.lean`）。
-/

/-- chunk_keys.rb のメソッド表。 -/
def ckMs : Methods := [ChunkKeys.«nonzero_sizes», ChunkKeys.«parity_keys», ChunkKeys.«alone_sizes»]

theorem ckMs_free : EnumrFree ckMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ckMs_nodef (f : String) (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Array#%chunk_y&", "Array#%chunk_p&",
    "Array#%chunk_e", procCallName]) : NoDef ckMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- キーの関数 `κ` で作った区切り。 -/
def keyRuns (κ : Int → Value) (xs : List Int) : List (Value × List Value) :=
  chunkRunsK ((xs.map κ).zip (xs.map .int))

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


/-- **`map` で区切りから値を作るメソッドの仕様の骨組み**: `xs.chunk { |x| e }.map { |a, b| body }` の値は新しい配列で、
中身は区切りごとに `f` を当てたもの。前提は、キーの Proc が状態を変えずに `κ n`（`ChunkKey`）を返すことと、ブロックの本体がヒープと出力を変えずに `f` の値を返すこと。 -/
theorem key_chunk_map {e : Expr} {κ : Int → Value}
    (hcall : ∀ {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int), s.heap[L]? = some (.proc false ["x"] e P0) →
      table ckMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (κ n), s))
    (hκ : ∀ n, ChunkKey (κ n)) {pa pb : String} (hab : pa ≠ pb) (hpa : pa ≠ "xs") (hpb : pb ≠ "xs")
    {body : RubyM Value} {f : Value × List Value → Value} (k pa0 : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa0 = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hbody : ∀ (s : St) (kv : Value) (r : Nat) (run : Value × List Value), arrGet s.heap r = some run.2 → kv = run.1 →
      List.lookup pb s.env = some (.ref "Array" r) → List.lookup pa s.env = some kv →
      body c s = (.ok (f run), s)) :
    ∃ st', (do
        sendBlock (table ckMs (k + 5)) (← dispatch (table ckMs (k + 5)) (← var "xs") "%chunk_e"
          [← procM false ["x"] [] e]) "map" [] (blockM [pa, pb] [pa, pb] body) : RubyM Value) c
        { st with env := ["xs"].zip [Value.ref "Array" pa0] } =
        (.ok (.ref "Array" (st.heap.length + 3)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 3) = some ((keyRuns κ xs).map f) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  simp only [RubyM.bind_run, var_run, bindO_ok]
  simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup, Env.set]
  let L := st.heap.length
  let P0 : Env := procEnv [("xs", Value.ref "Array" pa0)] []
  let S1 : St := St.mk [("xs", Value.ref "Array" pa0)] st.out
    (st.heap ++ [HeapObj.proc false ["x"] e P0]) st.frames
  obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := ckMs) (k := k + 3) (b := pa0) (p := L) (c := c) (st := S1)
    ckMs_free (ckMs_nodef _ (by simp))
  rw [hd]
  simp only [bindO_ok]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  let ys : List Value := xs.map .int
  let ks : List Value := xs.map (fun n => κ n)
  let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs]
  have hHl : H.length = st.heap.length + 3 := by simp [H, S1]
  have hw : arrGet H S1.heap.length = some [.ref "Array" pa0, .ref "Proc" L] := by simp [H, arrGet]
  have ha' : arrGet H pa0 = some ys := by
    have := arrGet_append_list ha ([HeapObj.proc false ["x"] e P0] ++
      [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
    simpa [H, S1] using this
  have hlen : ks.length = ys.length := by simp [ks, ys]
  have hL : ys.length = xs.length := by simp [ys]
  have hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => H.length ≤ j) H s.heap →
      table ckMs (k' + 1) procCallName [.ref "Proc" L, ys[i]] c' s = (.ok (ks[i]'(by omega)), s) := by
    intro i hi k' c' s _ hu
    have hH : H[L]? = some (.proc false ["x"] e P0) := by
      simp [H, S1, L, List.getElem?_append_left, List.getElem?_append_right]
    have hh := hu.getElem? (by simp [H, S1, L]) hH
    have hyi : ys[i] = .int (xs[i]'(by omega)) := by simp [ys]
    have hki : ks[i]'(by omega) = κ (xs[i]'(by omega)) := by simp [ks]
    rw [hyi, hki]
    exact hcall _ hh
  let runs := keyRuns κ xs
  let Y : Blk := yieldBlkO [pa, pb] [pa, pb] (body { c with blk := c.blk })
  let E0 := S1.env
  let F0 := S1.frames
  let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
    List.lookup pa E = none ∧ List.lookup pb E = none ∧ List.lookup "xs" E = some (.ref "Array" pa0)) ∧
    vs = (runs.take i).map f
  have hmap := enumr_chunk_mapK (ms := ckMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa0)
    (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (ckMs_nodef _ (by simp)) (ckMs_nodef _ (by simp))
    (ckMs_nodef _ (by simp)) (ckMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' hlen (by omega) hkey
    (by intro v hv; obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact hκ n)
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
    have : (chunkRunsK (ks.zip ys)).length = runs.length := rfl
    rw [this, List.take_of_length_le (Nat.le_refl _)]
  · have hst : HeapUpd (fun j => st.heap.length ≤ j) st.heap H := by
      have := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
        ([HeapObj.proc false ["x"] e P0] ++
          [HeapObj.arr [Value.ref "Array" pa0, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    exact hst.trans (HeapUpd.mono (fun j hj => by omega) hu)



/-! #### キーの Proc の呼び出し -/

/-- `x == 0 ? nil : true` のキー。 -/
def nzKey (n : Int) : Value := if n = 0 then .nil else .bool true
/-- `x.even? ? :even : :odd` のキー。 -/
def parKey (n : Int) : Value := if n % 2 = 0 then .sym "even" else .sym "odd"
/-- `x == 0 ? :_alone : x > 0` のキー。 -/
def aloneKey (n : Int) : Value := if n = 0 then .sym "_alone" else .bool (decide (0 < n))

theorem nz_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] (.ite (.binop .eq (.var "x") (.int 0)) .nil (.bool true)) P0)) :
    table ckMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (nzKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckMs_nodef procCallName (by simp)
  have hb : denote (table ckMs k') (.ite (.binop .eq (.var "x") (.int 0)) .nil (.bool true)) c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (nzKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n = 0 <;>
      simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, nzKey, binopM_int, binop, binopO, evalBinOp,
        intBinOp, liftE]
  rw [table_proc_call h1 h2 h3 hh hb]

theorem par_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")) P0)) :
    table ckMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (parKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckMs_nodef procCallName (by simp)
  have hb : denote (table ckMs k') (.ite (.send (.var "x") "even?" []) (.sym "even") (.sym "odd")) c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (parKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n % 2 = 0 <;>
      simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, dispatch, dispatchO, primSendO, evalSend_even, liftE,
        denoteArgs_nil, h0, parKey, symLit] <;>
      (intro h; exact absurd h (by simp [Value.className, isBuiltinMethod, builtinMethodNames]))
  rw [table_proc_call h1 h2 h3 hh hb]

theorem alone_proc_call {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int)
    (hh : s.heap[L]? = some (.proc false ["x"] (.ite (.binop .eq (.var "x") (.int 0)) (.sym "_alone")
      (.binop .gt (.var "x") (.int 0))) P0)) :
    table ckMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (aloneKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := ckMs_nodef procCallName (by simp)
  have hb : denote (table ckMs k') (.ite (.binop .eq (.var "x") (.int 0)) (.sym "_alone")
      (.binop .gt (.var "x") (.int 0))) c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (aloneKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    by_cases h0 : n = 0 <;>
      simp [denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, aloneKey, binopM_int, binop, binopO, evalBinOp,
        intBinOp, liftE, symLit]
  rw [table_proc_call h1 h2 h3 hh hb]

theorem nzKey_ok (n : Int) : ChunkKey (nzKey n) := by
  unfold nzKey; split
  · exact .inr (.inl rfl)
  · exact .inl (.inl (.inr (.inl ⟨_, rfl⟩)))

theorem parKey_norm (n : Int) : NormKey (parKey n) := by
  unfold parKey; split
  · exact .inr ⟨_, rfl, by unfold OrdSym; decide⟩
  · exact .inr ⟨_, rfl, by unfold OrdSym; decide⟩

theorem aloneKey_ok (n : Int) : ChunkKey (aloneKey n) := by
  unfold aloneKey; split
  · exact .inr (.inr (.inr rfl))
  · exact .inl (.inl (.inr (.inl ⟨_, rfl⟩)))

/-! #### メソッドの仕様 -/

/-- 区切りの長さの和は、キーが nil・`:_separator` でない要素の数。 -/
theorem keyRuns_sum_length (κ : Int → Value) (xs : List Int) :
    ((keyRuns κ xs).map (·.2.length)).sum = (xs.filter (fun n => !decide (DropKey (κ n)))).length := by
  have h := congrArg List.length (chunkRunsK_flatten ((xs.map κ).zip (xs.map .int)))
  rw [List.length_flatten] at h
  have hz : ∀ ys : List Int, (((ys.map κ).zip (ys.map Value.int)).filter (fun kx => !decide (DropKey kx.1))).length =
      (ys.filter (fun n => !decide (DropKey (κ n)))).length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons n ys ih => by_cases hd : DropKey (κ n) <;> simp [List.filter_cons, hd, ih]
  simpa [keyRuns, Function.comp_def, hz] using h

/-- 区切りの長さはどれも正。 -/
theorem keyRuns_pos (κ : Int → Value) (xs : List Int) : ∀ n ∈ (keyRuns κ xs).map (·.2.length), 0 < n := by
  intro n hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
  exact List.length_pos_iff.2 (chunkRunsK_ne_nil _ r hr)

/-- **`nonzero_sizes` の呼び出しの仕様**: `xs.chunk { |x| x == 0 ? nil : true }.map { |_k, v| v.size }` は新しい配列を返し、
中身は区切り `keyRuns nzKey xs` のそれぞれの長さ（キーが nil の 0 は捨てる）。 -/
theorem nonzero_sizes_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ckMs (k + 6) "nonzero_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((keyRuns nzKey xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ckMs (k + 5)) ChunkKeys.«nonzero_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((keyRuns nzKey xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeys.Code.«nonzero_sizes_eq»]
    exact key_chunk_map nz_proc_call nzKey_ok (pa := "_k") (pb := "v") (by decide) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run hr _ hv _ => by
        simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hr])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkKeys.«nonzero_sizes») rfl rfl hb, ho, hq, hu⟩

/-- **`nonzero_sizes` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は正の Integer の列で、その和は `xs` の 0 でない
要素の数。 -/
theorem nonzero_sizes_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ns : List Nat), table ckMs (k + 6) "nonzero_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some (ns.map (fun n => .int (n : Int))) ∧
      ns.sum = (xs.filter (· ≠ 0)).length ∧ ∀ n ∈ ns, 0 < n := by
  obtain ⟨st', hrun, ho, hq, -⟩ := nonzero_sizes_call k pa xs c st ha hfuel
  refine ⟨_, st', (keyRuns nzKey xs).map (·.2.length), hrun, ho, by rw [List.map_map]; exact hq, ?_, keyRuns_pos _ _⟩
  have hf : xs.filter (fun n => !decide (DropKey (nzKey n))) = xs.filter (· ≠ 0) := by
    apply List.filter_congr
    intro n _
    by_cases h0 : n = 0 <;> simp [h0, nzKey, DropKey]
  rw [keyRuns_sum_length, hf]

/-- **`parity_keys` の呼び出しの仕様**: `xs.chunk { |x| x.even? ? :even : :odd }.map { |k, _v| k }` は、区切りのキーを集めた
新しい配列を返す。 -/
theorem parity_keys_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ckMs (k + 6) "parity_keys" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((keyRuns parKey xs).map (·.1)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ckMs (k + 5)) ChunkKeys.«parity_keys».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((keyRuns parKey xs).map (·.1)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeys.Code.«parity_keys_eq»]
    exact key_chunk_map par_proc_call (fun n => (parKey_norm n).chunkKey) (pa := "k") (pb := "_v") (by decide) (by decide)
      (by decide) k pa xs c st ha hfuel
      (fun s kv r run _ hkv _ hk => by subst hkv; simp [var_run, Env.lookup_of_lookup hk])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkKeys.«parity_keys») rfl rfl hb, ho, hq, hu⟩

/-- **`parity_keys` の仕様**（区切りのモデルを使わない形）: 返す配列の中身は `:even`・`:odd` の列で、となりどうしが違う
（Symbol のキーもふつうのキーなので、段階63 の `chunkRuns_keys_adj` がそのまま使える）。数は `xs` の要素の数以下。 -/
theorem parity_keys_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (vs : List Value), table ckMs (k + 6) "parity_keys" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some vs ∧ AdjAll (· ≠ ·) vs ∧
      (∀ v ∈ vs, v = .sym "even" ∨ v = .sym "odd") ∧ vs.length ≤ xs.length := by
  obtain ⟨st', hrun, ho, hq, -⟩ := parity_keys_call k pa xs c st ha hfuel
  let kxs := (xs.map parKey).zip (xs.map Value.int)
  have hn : keyRuns parKey xs = chunkRuns kxs :=
    chunkRunsK_eq_of_norm (fun kx hkx => by
      obtain ⟨n, -, hn⟩ := List.mem_map.1 (List.of_mem_zip hkx).1
      rw [← hn]; exact parKey_norm n)
  refine ⟨_, st', _, hrun, ho, hq, ?_, ?_, ?_⟩
  · rw [hn]; exact chunkRuns_keys_adj kxs
  · intro v hv
    rw [hn] at hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    obtain ⟨kx, hkx, he⟩ := List.mem_map.1 (chunkRuns_key_mem kxs r hr)
    obtain ⟨n, -, hn'⟩ := List.mem_map.1 (List.of_mem_zip hkx).1
    rw [← he, ← hn']
    unfold parKey; split <;> simp
  · rw [hn, List.length_map]
    have := chunkRuns_length_le kxs
    simpa [kxs] using this

/-- **`alone_sizes` の呼び出しの仕様**: `xs.chunk { |x| x == 0 ? :_alone : x > 0 }.map { |_k, v| v.size }` は新しい配列を返し、
中身は区切り `keyRuns aloneKey xs`（0 はそれだけの区切り）のそれぞれの長さ。 -/
theorem alone_sizes_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ckMs (k + 6) "alone_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" (st.heap.length + 3)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 3) = some ((keyRuns aloneKey xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table ckMs (k + 5)) ChunkKeys.«alone_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (.ref "Array" (st.heap.length + 3)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 3) = some ((keyRuns aloneKey xs).map (fun r => .int r.2.length)) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [ChunkKeys.Code.«alone_sizes_eq»]
    exact key_chunk_map alone_proc_call aloneKey_ok (pa := "_k") (pb := "v") (by decide) (by decide) (by decide) k pa xs c st ha hfuel
      (fun s kv r run hr _ hv _ => by
        simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, dispatch_array, arraySendO, hr])
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := ChunkKeys.«alone_sizes») rfl rfl hb, ho, hq, hu⟩

/-- **`alone_sizes` の仕様**: 返す配列の中身は正の Integer の列で、その和は `xs` の要素の数（`:_alone` は要素を捨てない）。
`:_alone` の区切り（0 の区切り）は長さ1。 -/
theorem alone_sizes_spec (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ (q : Nat) (st' : St) (ns : List Nat), table ckMs (k + 6) "alone_sizes" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧ arrGet st'.heap q = some (ns.map (fun n => .int (n : Int))) ∧
      ns.sum = xs.length ∧ (∀ n ∈ ns, 0 < n) ∧
      ∀ r ∈ keyRuns aloneKey xs, r.1 = .sym "_alone" → r.2.length = 1 := by
  obtain ⟨st', hrun, ho, hq, -⟩ := alone_sizes_call k pa xs c st ha hfuel
  refine ⟨_, st', (keyRuns aloneKey xs).map (·.2.length), hrun, ho, by rw [List.map_map]; exact hq, ?_, keyRuns_pos _ _,
    chunkRunsK_alone _⟩
  have hf : xs.filter (fun n => !decide (DropKey (aloneKey n))) = xs := by
    rw [List.filter_eq_self]
    intro n _
    unfold aloneKey; split <;> simp [DropKey]
  rw [keyRuns_sum_length, hf]

end SpinelSem.Specs.ChunkKeys
