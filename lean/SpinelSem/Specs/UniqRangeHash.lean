import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UniqRangeHash
import SpinelSem.UniqEnumLemmas
import SpinelSem.Specs.UniqStateful

/-!
# tests/programs/uniq_range_hash.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UniqRangeHash.Code.<メソッド名>`）と、
それが評価器と一致すること（`UniqRangeHash.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UniqRangeHash.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UniqRangeHash

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/uniq_range_hash.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UniqRangeHash.program =
      { stdout := "[1, 4, 7]\n[5, 6]\n[[4, 5, 6], 6]\n[[], 0]\n[[7], 1]\n[[[1, \"a\"], [2, \"b\"], [4, \"c\"]], [1, 2, 3, 4]]\n[[[\"x\", 1]], [\"x\", \"y\"]]\n[[[5, nil]], [5]]\n1=10\n2=20\n3=30\n4=40\n[[1, 10], [2, 20], [4, 40]]\n[[3, 4], 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 状態を変えるブロックを渡す Range・include Enumerable の `uniq`

`range_batch_heads(lo, hi, k)` のブロック `{ |x| i += 1; (i - 1) / k }` は `batch_heads`（uniq_stateful.rb）と同じで、呼び出し元の
変数 `i`（`frames` の先頭）を書き換える。ブロックの1回は `UniqStateful.batch_blk_step` をそのまま使い、一般の仕様
`range_uniq_blk_inv` に不変条件「`i` 番目を渡す前は `frames` の先頭の `i` が `i`」を渡す。

`trio_uniq_count(t)` は `include Enumerable` のクラス `Trio` の `uniq` を呼ぶ。`Trio#each` がブロックに状態を変えさせてよい形で
3つの値を順に渡すこと（`each_yieldsW`）を示し、一般の仕様 `enum_uniq_blk_inv` に渡す。
-/

/-- uniq_range_hash.rb のメソッド表（トップレベルのメソッドと `Trio`）。 -/
def urhMs : Methods := [UniqRangeHash.«range_batch_heads», UniqRangeHash.«range_uniq_mod_count», UniqRangeHash.«hash_uniq_seen»,
  UniqRangeHash.«hash_uniq_logged», UniqRangeHash.«trio_uniq_count»] ++ UniqRangeHash.«Trio».methodsIn []

theorem urhMs_runiq : NoDef urhMs "Range#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`range_batch_heads` の仕様**: Integer の `lo`・`hi` と正の Integer `kk` について、`range_batch_heads(lo, hi, kk)`
（`i = 0; (lo..hi).uniq { |x| i += 1; (i - 1) / kk }`）は、`j` 番目の値のキーを `j / kk` とした `uniqKeysL` の新しい配列を返す
（`kk` 個ずつの組の先頭だけが残る。値が1つ以下でもブロックを呼ぶ）。出力は変えず、ヒープは末尾が伸びるだけ。前提は、範囲の長さが
繰り返しの上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem range_batch_heads_call (k : Nat) (lo hi : Int) (kk : Nat) (c : Ctx) (st : St) (hkk : 0 < kk)
    (hfuel : rangeLen lo hi false < c.fuel) (hm : c.mode = .cruby ∨ rangeLen lo hi false < 9223372036854775807) :
    ∃ st', table urhMs (k + 2) "range_batch_heads" [.int lo, .int hi, .int kk] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧ (∃ t, st'.heap = st.heap ++ t) ∧
      arrGet st'.heap (st.heap.length + 1) = some (uniqKeysL (rangeVals lo hi false)
        ((List.range (rangeLen lo hi false)).map fun j => Value.int ((j / kk : Nat) : Int))) := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hfb : enumFallback "Range" "uniq" true = true := by decide
  have hb : ∃ S2, denote (table urhMs (k + 1)) UniqRangeHash.«range_batch_heads».body c
      { st with env := ["lo", "hi", "k"].zip [Value.int lo, .int hi, .int kk] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧ (∃ t, S2.heap = st.heap ++ t) ∧
      arrGet S2.heap (st.heap.length + 1) = some (uniqKeysL (rangeVals lo hi false)
        ((List.range (rangeLen lo hi false)).map fun j => Value.int ((j / kk : Nat) : Int))) := by
    rw [UniqRangeHash.Code.«range_batch_heads_eq»]
    simp -implicitDefEqProofs only [UniqRangeHash.Code.«range_batch_heads», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, Env.set, List.lookup, rangeM_run]
    simp -implicitDefEqProofs only [blockM]
    let E0 : Env := [("i", .int 0), ("lo", .int lo), ("hi", .int hi), ("k", .int kk)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (UniqStateful.batchBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "i" E = some (.int i) ∧ List.lookup "k" E = some (.int kk) ∧ List.lookup "x" E = none
    let ks : List Value := (List.range (rangeLen lo hi false)).map fun j => Value.int ((j / kk : Nat) : Int)
    obtain ⟨s', hrun, -, hu, hag, ho, E, hF, -⟩ := range_uniq_blk_inv (ms := urhMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J) (ks := ks) urhMs_runiq rfl rfl
      (by simpa using hfuel) (by simp [ks]) (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; rfl)
      (by rw [List.countP_eq_zero.2 (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; simp [isNaNKey])]; omega)
      (fun _ h => h.elim) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl, rfl⟩ (by
        intro i hix s ⟨ho, E, hF, hiE, hk, hx⟩ _
        have hix' : i < rangeLen lo hi false := by simpa using hix
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, hi', hk', hx'⟩ := UniqStateful.batch_blk_step c (rangeVals lo hi false)[i] hF hiE hk hx hkk hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hi', hk', hx'⟩
        simpa [ks] using hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hu
    have hks : ks.map keyNorm = ks := by simp [ks, List.map_map, Function.comp_def, keyNorm]
    rw [hks] at hag
    refine ⟨{ s' with env := E, frames := st.frames }, ?_, ho, ⟨t, ht⟩, hag⟩
    erw [hcb]
  obtain ⟨S2, hb, ho, hh, hag⟩ := hb
  exact ⟨_, table_call (m := UniqRangeHash.«range_batch_heads») rfl rfl hb, ho, hh, hag⟩

/-- **`Trio#each` の仕様**（高階、ブロックが状態を変えてよい形）: 3つの値 `@a`・`@b`・`@c` を順に1回ずつブロックに渡す。 -/
theorem each_yieldsW (fs : List (String × Value)) (k : Nat) (c : Ctx) :
    EachYieldsW urhMs k "Trio" (.obj "Trio" fs) [Env.lookup fs "@a", Env.lookup fs "@b", Env.lookup fs "@c"] c := by
  intro y st J hJ h0 hy
  have hcb : ({ c with blk := some y } : Ctx).blk = some y := rfl
  let S0 : St := { st with env := (blockMarker, .bool true) :: [selfKey].zip [Value.obj "Trio" fs] }
  have hcur : ∀ s : St, s.env = S0.env → curFields s.env = some fs := fun s h => by
    rw [h]; simp [S0, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hmk : ∀ s : St, s.env = S0.env → List.lookup blockMarker s.env = some (.bool true) := fun s h => by
    rw [h]; simp [S0, List.lookup]
  obtain ⟨v1, s1, h1, he1, hJ1⟩ := hy 0 (by simp) S0 (hJ 0 st _ h0)
  obtain ⟨v2, s2, h2, he2, hJ2⟩ := hy 1 (by simp) s1 hJ1
  obtain ⟨v3, s3, h3, he3, hJ3⟩ := hy 2 (by simp) s2 hJ2
  have hb : denote (table urhMs k) UniqRangeHash.Trio.«each».body { c with blk := some y } S0 =
      (.ok v3, s3) := by
    rw [UniqRangeHash.Code.Trio.«each_eq»]
    simp -implicitDefEqProofs only [UniqRangeHash.Code.Trio.«each», RubyM.bind_run, ivar_run_of (st := S0) "@a" (hcur S0 rfl), bindO_ok,
      yieldM_run hcb (hmk S0 rfl)]
    simp -implicitDefEqProofs only [List.getElem_cons_zero] at h1
    rw [h1]; simp -implicitDefEqProofs only [bindO_ok]
    rw [ivar_run_of (st := s1) "@b" (hcur s1 he1)]; simp -implicitDefEqProofs only [bindO_ok]
    rw [yieldM_run hcb (hmk s1 he1)]
    simp -implicitDefEqProofs only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    rw [h2]; simp -implicitDefEqProofs only [bindO_ok]
    rw [ivar_run_of (st := s2) "@c" (hcur s2 (he2.trans he1))]; simp -implicitDefEqProofs only [bindO_ok]
    rw [yieldM_run hcb (hmk s2 (he2.trans he1))]
    simp -implicitDefEqProofs only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
    exact h3
  exact ⟨_, { s3 with env := st.env }, table_block_call rfl rfl (by with_unfolding_all rfl) rfl hb, rfl, hJ _ _ _ hJ3⟩

/-- `trio_uniq_count` のブロックの本体。 -/
def cntBody : RubyM Value := do
  let _ ← assign "calls" (← binop .add (← var "calls") (← lit 1))
  binop .mod (← var "x") (← lit 2)

/-- `trio_uniq_count` のブロック `{ |x| calls += 1; x % 2 }` の1回: 呼び出し元の変数（`frames` の先頭）の `calls` を1つ増やし、
`x` を 2 で割った余りを返す。 -/
theorem cnt_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {j : Nat} (x : Int)
    (hF : s.frames = E :: F) (hcl : List.lookup "calls" E = some (.int j)) (hx : List.lookup "x" E = none)
    (hfit : Fits c.mode ((j : Int) + 1)) :
    ∃ E', yieldBlkO ["x"] ["x"] (cntBody c) [.int x] s = (.ok (.int (x.fmod 2)), { s with frames := E' :: F }) ∧
      List.lookup "calls" E' = some (.int ((j : Int) + 1)) ∧ List.lookup "x" E' = none := by
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have h2 : Fits c.mode 2 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hm : Fits c.mode (x.fmod 2) := fits_of_or (.inr ⟨Int.fmod_nonneg_of_pos _ (by decide),
    by have := Int.fmod_lt_of_pos x (show (0 : Int) < 2 by decide); omega⟩)
  let B : Env := E.set "x" (.int x)
  have hcB : List.lookup "calls" B = some (.int j) := by simp -implicitDefEqProofs only [B]; rw [lookup_set_ne _ _ (by decide), hcl]
  refine ⟨restoreVars E ["x"] ((B.set "calls" (.int ((j : Int) + 1)))), ?_, ?_, ?_⟩
  · have hcB' : (E.set "x" (.int x)).lookup "calls" = .int j := Env.lookup_of_lookup hcB
    have hxB : ((E.set "x" (.int x)).set "calls" (.int ((j : Int) + 1))).lookup "x" = .int x := by
      apply Env.lookup_of_lookup; rw [lookup_set_ne _ _ (by decide), lookup_set_self]
    rw [yieldBlkO_cons hF]
    simp [cntBody, bindParams, yieldArgs_one, RubyM.bind_run, var_run, lit_run h1, lit_run h2, bindO_ok, binop, binopO, liftE,
      assign_run, handleO, hcB', evalBinOp_add hfit, hxB, evalBinOp_mod (show (2 : Int) ≠ 0 by decide) hm, retToO, excO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]
  · exact restoreVars_lookup_none _ hx _ (.inr (by simp))

/-- 値が Integer `x`・`y`・`z` の `Trio`。 -/
abbrev trio (x y z : Int) : Value := .obj "Trio" [("@a", .int x), ("@b", .int y), ("@c", .int z)]

/-- **`trio_uniq_count` の仕様**: Integer `x`・`y`・`z` の `Trio` について、`trio_uniq_count(t)`
（`calls = 0; r = t.uniq { |x| calls += 1; x % 2 }; [r, calls]`）は、`[r, 3]` の新しい配列を返す。`r` は 2 で割った余りが
はじめて出た値だけを残した `uniqKeysL` の新しい配列。出力は変えない。 -/
theorem trio_uniq_count_call (k : Nat) (x y z : Int) (c : Ctx) (st : St) :
    ∃ st' p, table urhMs (k + 3) "trio_uniq_count" [trio x y z] c st = (.ok (.ref "Array" p), st') ∧ st'.out = st.out ∧
      arrGet st'.heap p = some [.ref "Array" (st.heap.length + 1), .int 3] ∧
      arrGet st'.heap (st.heap.length + 1) =
        some (uniqKeysL [.int x, .int y, .int z] ([.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)] : List Value)) := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2 p, denote (table urhMs (k + 2)) UniqRangeHash.«trio_uniq_count».body c
      { st with env := ["t"].zip [trio x y z] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Array" (st.heap.length + 1), .int 3] ∧
      arrGet S2.heap (st.heap.length + 1) =
        some (uniqKeysL [.int x, .int y, .int z] ([.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)] : List Value)) := by
    rw [UniqRangeHash.Code.«trio_uniq_count_eq»]
    simp -implicitDefEqProofs only [UniqRangeHash.Code.«trio_uniq_count», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [Env.lookup, Env.set, List.lookup]
    rw [sendBlock_obj _ _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM]
    let E0 : Env := [("calls", .int 0), ("t", trio x y z)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (cntBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "calls" E = some (.int i) ∧ List.lookup "x" E = none
    have e1 : Env.lookup [("@a", Value.int x), ("@b", Value.int y), ("@c", Value.int z)] "@a" = .int x := rfl
    have e2 : Env.lookup [("@a", Value.int x), ("@b", Value.int y), ("@c", Value.int z)] "@b" = .int y := rfl
    have e3 : Env.lookup [("@a", Value.int x), ("@b", Value.int y), ("@c", Value.int z)] "@c" = .int z := rfl
    have he := each_yieldsW [("@a", .int x), ("@b", .int y), ("@c", .int z)] k c'
    rw [e1, e2, e3] at he
    obtain ⟨s', hrun, -, hu, hag, ho, E, hF, hcl, -⟩ := enum_uniq_blk_inv (ms := urhMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J)
      (ks := [.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl he rfl
      (by simp [hashKeyLike, hashKeyOk]) (by simp [isNaNKey]) (fun _ h => h.elim) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl⟩ (by
        intro i hi s ⟨ho, E, hF, hcl, hx⟩ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by simp at hi; omega⟩)
        have hxi : ∃ n : Int, [Value.int x, .int y, .int z][i] = .int n ∧
            ([Value.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)][i]'(by simp at hi ⊢; omega)) = .int (n.fmod 2) := by
          rcases i with _ | _ | _ | i
          · exact ⟨x, rfl, rfl⟩
          · exact ⟨y, rfl, rfl⟩
          · exact ⟨z, rfl, rfl⟩
          · simp at hi; omega
        obtain ⟨n, hn, hkn⟩ := hxi
        obtain ⟨E', hy, hcl', hx'⟩ := cnt_blk_step c n hF hcl hx hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hcl', hx'⟩
        rw [hn, hkn]; exact hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    have hks : ([Value.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)] : List Value).map keyNorm =
        [.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)] := rfl
    rw [hks] at hag
    erw [hcb]
    have hcl3 : List.lookup "calls" (List.filter (fun x => x.fst != "r") E) = some (.int 3) := by
      rw [lookup_filter_ne _ (by decide)]; simpa using hcl
    simp [bindO, hcl3, arrLit, allocO]
    have hlt : st.heap.length + 1 < s'.heap.length := by
      have := arrGet_lt hag; simpa [S0] using this
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, by simp [arrGet, S0], ?_⟩
    simpa [arrGet, S0, List.getElem?_append_left hlt] using hag
  obtain ⟨S2, p, hb, ho, hp, hag⟩ := hb
  exact ⟨_, p, table_call (m := UniqRangeHash.«trio_uniq_count») rfl rfl hb, ho, hp, hag⟩

/-- `hash_uniq_seen` のブロックの本体。 -/
def seenBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "seen") "<<" [← var "k"]
  var "v"

/-- `hash_uniq_seen` のブロック `{ |k, v| seen << k; v }` の1回: 組の配列 `[k0, v0]`（番地 `p`）を分解して受け、呼び出し元の
変数 `seen` の配列（番地 `q`）の末尾に `k0` を足し、`v0` を返す。ローカル変数は変えない。 -/
theorem seen_blk_step (call : Callee) (c : Ctx) {s : St} {E : Env} {F : List Env} {p q : Nat} {ys : List Value} {k0 v0 : Value}
    (hF : s.frames = E :: F) (hq : List.lookup "seen" E = some (.ref "Array" q)) (hk : List.lookup "k" E = none)
    (hv : List.lookup "v" E = none) (hp : arrGet s.heap p = some [k0, v0]) (hys : arrGet s.heap q = some ys) :
    yieldBlkO ["k", "v"] ["k", "v"] (seenBody call c) [.ref "Array" p] s =
      (.ok v0, { s with heap := s.heap.set q (.arr (ys ++ [k0])) }) := by
  rw [yieldBlkO_cons hF]
  have hsq : Env.lookup ((E.set "k" k0).set "v" v0) "seen" = .ref "Array" q := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hq]
  have hkk : Env.lookup ((E.set "k" k0).set "v" v0) "k" = k0 := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  simp [seenBody, yieldArgs, hp, bindParams, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, hsq, hkk, dispatch,
    dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, hys, St.setHeap, retToO, handleO, excO]
  have hr : restoreVars E ["k", "v"] ((E.set "k" k0).set "v" v0) = E := by
    simp -implicitDefEqProofs only [restoreVars, hk, hv, Env.set, List.filter_cons]
    simp [filter_ne_of_lookup_none hk, filter_ne_of_lookup_none hv]
  rw [hr, ← hF]

theorem urhMs_huniq : NoDef urhMs "Hash#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`hash_uniq_seen` の仕様**: 値がどれも Hash のキーにできる値（`hashKeyOk`）の Hash（番地 `a`、組 `es`）について、
`hash_uniq_seen(h)`（`seen = []; r = h.uniq { |k, v| seen << k; v }; [r, seen]`）は、`[r, seen]` の新しい配列を返す。`seen` は
キーを順に全部集めた配列、`r` は組ごとに作った配列（番地の列 `ps` が `es` を順に指す）のうち、値がはじめて出たものだけを残した
`uniqKeysL` の配列。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_uniq_seen_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (es, d, n)) (hkey : ∀ kv ∈ es, hashKeyOk kv.2 = true) (hfuel : es.length < c.fuel) :
    ∃ st' p ps, table urhMs (k + 2) "hash_uniq_seen" [.ref "Hash" a] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some [.ref "Array" (st.heap.length + 2), .ref "Array" st.heap.length] ∧
      arrGet st'.heap st.heap.length = some (es.map Prod.fst) ∧ PairsAt st'.heap ps es ∧
      arrGet st'.heap (st.heap.length + 2) = some (uniqKeysL (ps.map (.ref "Array")) (es.map Prod.snd)) := by
  have hb : ∃ S2 p ps, denote (table urhMs (k + 1)) UniqRangeHash.«hash_uniq_seen».body c
      { st with env := ["h"].zip [Value.ref "Hash" a] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Array" (st.heap.length + 2), .ref "Array" st.heap.length] ∧
      arrGet S2.heap st.heap.length = some (es.map Prod.fst) ∧ PairsAt S2.heap ps es ∧
      arrGet S2.heap (st.heap.length + 2) = some (uniqKeysL (ps.map (.ref "Array")) (es.map Prod.snd)) := by
    rw [UniqRangeHash.Code.«hash_uniq_seen_eq»]
    simp -implicitDefEqProofs only [UniqRangeHash.Code.«hash_uniq_seen», RubyM.bind_run, var_run, bindO_ok, assign_run]
    simp [Env.lookup, Env.set, List.lookup, arrLit, allocO]
    have hfb : enumFallback "Hash" "uniq" true = true := by decide
    simp [sendBlock, blockDispatchO, pairBlockName_of_fallback hfb, hfb]
    simp -implicitDefEqProofs only [blockM]
    have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)).1
    let q := st.heap.length
    let E0 : Env := [("seen", .ref "Array" q), ("h", .ref "Hash" a)]
    let S0 : St := ⟨E0, st.out, st.heap ++ [.arr []], st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] (seenBody (table urhMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      arrGet s.heap q = some ((es.take i).map Prod.fst)
    let ks : List Value := es.map Prod.snd
    have hks : ks.map keyNorm = ks :=
      List.map_congr_left (fun v hv => by
        obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hv; exact keyNorm_of_ok (hkey kv hkv)) |>.trans (List.map_id _)
    have hset : ∀ (H : Heap) j o, j ≠ q → arrGet (H.set j o) q = arrGet H q := fun H j o hj => by
      simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_ne hj]
    obtain ⟨s', ps, hrun, -, hu, hps, hag, ho, hF, hq⟩ := hash_uniq_blk_inv (ms := urhMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun j => j = q) (J := J) (ks := ks) urhMs_huniq rfl
      (hashGet_append_left ha) hfuel (by simp [ks])
      (by intro v hv; obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hv; exact hashKeyLike_of_ok (hkey kv hkv))
      (by rw [List.countP_eq_zero.2 (by
            intro v hv; obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hv; simp [isNaNKey_of_ok (hkey kv hkv)])]; omega)
      (fun j hj => by subst hj; exact ⟨by simp -implicitDefEqProofs only [S0, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, by omega⟩) (fun _ _ _ h => h)
      (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, arrGet_append_left h3⟩)
      (fun _ _ j _ ⟨h1, h2, h3⟩ hj => ⟨h1, h2, by rw [hset _ _ _ (by simp [S0] at hj; omega)]; exact h3⟩)
      (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [hset _ _ _ (by omega)]; exact h3⟩)
      ⟨rfl, rfl, by simp [S0, q, arrGet]⟩ (by
        intro i hi s p ⟨ho, hF, hq⟩ _ hp
        have hs := seen_blk_step (table urhMs (k + 1)) c hF rfl rfl rfl hp hq
        have hql : q < s.heap.length := arrGet_lt hq
        refine ⟨{ s with heap := s.heap.set q (.arr ((es.take i).map Prod.fst ++ [es[i].1])) }, ?_, rfl, HeapUpd.set (W := fun j => j = q) rfl _,
          ho, hF, ?_⟩
        · have hk : ks[i]'(by simp [ks]; omega) = es[i].2 := List.getElem_map _
          rw [hk]; exact hs
        · show arrGet (s.heap.set q _) q = _
          simp -implicitDefEqProofs only [arrGet]; rw [List.getElem?_set_self hql, take_succ_snoc hi, List.map_append]; rfl)
    rw [hks] at hag
    have hcb := callBlockO_ok (st := S0) hrun hF
    erw [hcb]
    have hseen : List.lookup "seen" (List.filter (fun x => x.fst != "r") E0) = some (.ref "Array" q) := rfl
    simp [bindO, hseen]
    have hlt2 : st.heap.length + 2 < s'.heap.length := by have := arrGet_lt hag; simpa [S0] using this
    have hqs : q < s'.heap.length := by omega
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, by simp [arrGet, S0, q], ?_, ps, hps.mono (fun p ys h => arrGet_append_left h), ?_⟩
    · rw [arrGet_append_left hq]; simp
    · simpa [arrGet, S0, List.getElem?_append_left hlt2, ks] using hag
  obtain ⟨S2, p, ps, hb, ho, hp, hs, hps, hag⟩ := hb
  exact ⟨_, p, ps, table_call (m := UniqRangeHash.«hash_uniq_seen») rfl rfl hb, ho, hp, hs, hps, hag⟩

end SpinelSem.Specs.UniqRangeHash
