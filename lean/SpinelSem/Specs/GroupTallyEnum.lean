import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GroupTallyEnum
import SpinelSem.GroupTallyEnumLemmas
import SpinelSem.Specs.UniqRangeHash

/-!
# tests/programs/group_tally_enum.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GroupTallyEnum.Code.<メソッド名>`）と、
それが評価器と一致すること（`GroupTallyEnum.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GroupTallyEnum.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GroupTallyEnum

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/group_tally_enum.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GroupTallyEnum.program =
      { stdout := "{0 => [5, 6], 1 => [7, 8], 2 => [9]}\n{}\n{0 => [1], 1 => [1], 2 => [1]}\n[{1 => [1, 3, 5], 0 => [2, 4]}, [1, 2, 3, 4, 5]]\n[{}, []]\n{3 => 1, 4 => 1, 5 => 1, 6 => 1}\n{}\n[{0 => [4, 6, 8], 1 => [5, 7, 9]}, 6]\n[{}, 0]\n{\"a\" => [[1, \"a\"], [3, \"a\"]], \"b\" => [[2, \"b\"]]}\n{2 => 2, 1 => 1}\n{1.5 => 1, -0.0 => 2}\n[{1 => [3, 5], 0 => [4]}, 3]\n[{1 => [-1], 0 => [0, 2]}, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 状態を変えるブロックの `group_by` と、Range・`include Enumerable` の `tally`・`group_by`

`batch_groups(xs, k)` のブロック `{ |x| i += 1; (i - 1) / k }` は `batch_heads`（uniq_stateful.rb）と同じで、呼び出し元の変数 `i`
（`frames` の先頭）を書き換える。ブロックの1回は `UniqStateful.batch_blk_step` を使い、一般の仕様 `arr_group_by_blk_inv` に
不変条件「`i` 番目を渡す前は `frames` の先頭の `i` が `i`」を渡す。`range_group_count`・`trio_group_count` のブロック
`{ |x| calls += 1; x % 2 }` は `UniqRangeHash.cnt_blk_step` を使う。

`Trio#each` がブロックに状態を変えさせてよい形で3つの値を順に渡すこと（`each_yieldsW`）を示し、`enum_tally_call`・
`enum_group_by_blk_inv` に渡す。
-/

/-- group_tally_enum.rb のメソッド表（トップレベルのメソッドと `Trio`）。 -/
def gteMs : Methods := [GroupTallyEnum.«batch_groups», GroupTallyEnum.«group_logged», GroupTallyEnum.«range_tally»,
  GroupTallyEnum.«range_group_count», GroupTallyEnum.«hash_group_by_value», GroupTallyEnum.«trio_tally»,
  GroupTallyEnum.«trio_group_count»] ++ GroupTallyEnum.«Trio».methodsIn []

theorem gteMs_agroup : NoDef gteMs "Array#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem gteMs_rgroup : NoDef gteMs "Range#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem gteMs_rtally : NoDef gteMs "Range#tally" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- 呼んだ回数 `j` を `kk` で割ったキーの列。 -/
abbrev batchKeys (n kk : Nat) : List Value := (List.range n).map fun j => Value.int ((j / kk : Nat) : Int)

/-- **`batch_groups` の仕様**: 配列 `xs` と正の Integer `kk` について、`batch_groups(xs, kk)`
（`i = 0; xs.group_by { |x| i += 1; (i - 1) / kk }`）は新しい Hash（番地 `st.heap.length`）を返し、その組と値の配列は
`GroupAt`: `j` 番目の要素のキーは `j / kk` で、`kk` 個ずつの組に分かれる。出力は変えず、ヒープは末尾が伸びるだけ。前提は、
配列の長さが繰り返しの上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem batch_groups_call (k pa kk : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hkk : 0 < kk) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st' ps, table gteMs (k + 2) "batch_groups" [.ref "Array" pa, .int kk] c st =
      (.ok (.ref "Hash" st.heap.length), st') ∧ st'.out = st.out ∧ (∃ t, st'.heap = st.heap ++ t) ∧
      GroupAt st.heap.length ps xs (batchKeys xs.length kk) st'.heap := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hfb : enumFallback "Array" "group_by" true = true := by decide
  have hb : ∃ S2 ps, denote (table gteMs (k + 1)) GroupTallyEnum.«batch_groups».body c
      { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int kk] } =
        (.ok (.ref "Hash" st.heap.length), S2) ∧ S2.out = st.out ∧ (∃ t, S2.heap = st.heap ++ t) ∧
      GroupAt st.heap.length ps xs (batchKeys xs.length kk) S2.heap := by
    rw [GroupTallyEnum.Code.«batch_groups_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.«batch_groups», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, Env.set, List.lookup]
    simp -implicitDefEqProofs only [blockM]
    let E0 : Env := [("i", .int 0), ("xs", .ref "Array" pa), ("k", .int kk)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (UniqStateful.batchBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "i" E = some (.int i) ∧ List.lookup "k" E = some (.int kk) ∧ List.lookup "x" E = none
    obtain ⟨s', ps, hrun, -, hu, hG, ho, E, hF, -⟩ := arr_group_by_blk_inv (ms := gteMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J) (ks := batchKeys xs.length kk)
      gteMs_agroup rfl ha hfuel (by simp) (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; rfl)
      (by rw [List.countP_eq_zero.2 (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; simp [isNaNKey])]; omega)
      (fun _ h => h.elim) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl, rfl⟩ (by
        intro i hi s ⟨ho, E, hF, hiE, hk, hx⟩ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, hi', hk', hx'⟩ := UniqStateful.batch_blk_step c xs[i] hF hiE hk hx hkk hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hi', hk', hx'⟩
        simpa using hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hu
    refine ⟨{ s' with env := E, frames := st.frames }, ?_, ho, ⟨t, ht⟩, ps, hG⟩
    erw [hcb]
  obtain ⟨S2, ps, hb, ho, hh, hG⟩ := hb
  exact ⟨_, ps, table_call (m := GroupTallyEnum.«batch_groups») rfl rfl hb, ho, hh, hG⟩

/-- **`range_tally` の仕様**: Integer の `lo`・`hi` について、`range_tally(lo, hi)`（`(lo..hi).tally`）は、`lo` から `hi` までの
値をどれも数 1 にした組の新しい Hash をヒープの末尾に置いて返す。出力は変えない。前提は、範囲の長さが繰り返しの上限より小さいこと。 -/
theorem range_tally_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi false < c.fuel) :
    table gteMs (k + 2) "range_tally" [.int lo, .int hi] c st =
      (.ok (.ref "Hash" st.heap.length),
        { st with heap := st.heap ++ [.hash ((rangeVals lo hi false).map (fun v => (v, .int 1))) .nil 0] }) := by
  let S : St := { st with env := [("lo", .int lo), ("hi", .int hi)] }
  have hcall := SpinelSem.range_tally_call (ms := gteMs) (k := k) (c := c) (st := S) gteMs_rtally hfuel
  have hfb : enumFallback "Range" "tally" false = true := by decide
  have hb : denote (table gteMs (k + 1)) GroupTallyEnum.«range_tally».body c
      { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } =
      (.ok (.ref "Hash" st.heap.length),
        { S with heap := st.heap ++ [.hash ((rangeVals lo hi false).map (fun v => (v, .int 1))) .nil 0] }) := by
    rw [GroupTallyEnum.Code.«range_tally_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.«range_tally», RubyM.bind_run, var_run, bindO_ok]
    simp [rangeM_run, dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey]
    simpa [methodKey, S] using hcall
  rw [table_call (m := GroupTallyEnum.«range_tally») rfl rfl hb]

/-- `lo...hi` の値を 2 で割った余りの列（`range_group_count` のキー）。 -/
abbrev rangeParity (lo hi : Int) : List Value := (List.range (rangeLen lo hi true)).map fun (j : Nat) => Value.int ((lo + (j : Int)).fmod 2)

/-- **`range_group_count` の仕様**: Integer の `lo`・`hi` について、`range_group_count(lo, hi)`
（`calls = 0; g = (lo...hi).group_by { |x| calls += 1; x % 2 }; [g, calls]`）は `[g, n]`（`n` は範囲の長さ）の新しい配列を返す。
`g` は新しい Hash（番地 `st.heap.length`）で、その組と値の配列は `GroupAt`（キーは 2 で割った余り）。出力は変えない。前提は、
範囲の長さが繰り返しの上限より小さいこと（Spinel モードでは数が Integer に収まること）。 -/
theorem range_group_count_call (k : Nat) (lo hi : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo hi true < c.fuel)
    (hm : c.mode = .cruby ∨ rangeLen lo hi true < 9223372036854775807) :
    ∃ st' p ps, table gteMs (k + 2) "range_group_count" [.int lo, .int hi] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some [.ref "Hash" st.heap.length, .int (rangeLen lo hi true)] ∧
      GroupAt st.heap.length ps (rangeVals lo hi true) (rangeParity lo hi) st'.heap := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hfb : enumFallback "Range" "group_by" true = true := by decide
  have hb : ∃ S2 p ps, denote (table gteMs (k + 1)) GroupTallyEnum.«range_group_count».body c
      { st with env := ["lo", "hi"].zip [Value.int lo, .int hi] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Hash" st.heap.length, .int (rangeLen lo hi true)] ∧
      GroupAt st.heap.length ps (rangeVals lo hi true) (rangeParity lo hi) S2.heap := by
    rw [GroupTallyEnum.Code.«range_group_count_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.«range_group_count», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, Env.set, List.lookup, rangeM_run]
    simp -implicitDefEqProofs only [blockM]
    let E0 : Env := [("calls", .int 0), ("lo", .int lo), ("hi", .int hi)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (UniqRangeHash.cntBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "calls" E = some (.int i) ∧ List.lookup "x" E = none
    obtain ⟨s', ps, hrun, -, hu, hG, ho, E, hF, hcl, -⟩ := range_group_by_blk_inv (ms := gteMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J) (ks := rangeParity lo hi)
      gteMs_rgroup rfl rfl (by simpa using hfuel) (by simp) (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; rfl)
      (by rw [List.countP_eq_zero.2 (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; simp [isNaNKey])]; omega)
      (fun _ h => h.elim) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl⟩ (by
        intro i hix s ⟨ho, E, hF, hcl, hx⟩ _
        have hix' : i < rangeLen lo hi true := by simpa using hix
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, hcl', hx'⟩ := UniqRangeHash.cnt_blk_step c (lo + i) hF hcl hx hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hcl', hx'⟩
        simpa using hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    erw [hcb]
    have hcl3 : List.lookup "calls" (List.filter (fun x => x.fst != "g") E) = some (.int (rangeLen lo hi true)) := by
      rw [lookup_filter_ne _ (by decide)]; simpa using hcl
    simp [bindO, hcl3, arrLit, allocO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, by simp [arrGet, S0], ps, GroupAt.append hG _⟩
  obtain ⟨S2, p, ps, hb, ho, hp, hG⟩ := hb
  exact ⟨_, p, ps, table_call (m := GroupTallyEnum.«range_group_count») rfl rfl hb, ho, hp, hG⟩

/-- **`Trio#each` の仕様**（高階、ブロックが状態を変えてよい形）: 3つの値 `@a`・`@b`・`@c` を順に1回ずつブロックに渡す。 -/
theorem each_yieldsW (fs : List (String × Value)) (k : Nat) (c : Ctx) :
    EachYieldsW gteMs k "Trio" (.obj "Trio" fs) [Env.lookup fs "@a", Env.lookup fs "@b", Env.lookup fs "@c"] c := by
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
  have hb : denote (table gteMs k) GroupTallyEnum.Trio.«each».body { c with blk := some y } S0 =
      (.ok v3, s3) := by
    rw [GroupTallyEnum.Code.Trio.«each_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.Trio.«each», RubyM.bind_run, ivar_run_of (st := S0) "@a" (hcur S0 rfl), bindO_ok,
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

/-- 値が Integer `x`・`y`・`z` の `Trio`。 -/
abbrev trio (x y z : Int) : Value := .obj "Trio" [("@a", .int x), ("@b", .int y), ("@c", .int z)]

theorem trio_each_yieldsW (x y z : Int) (k : Nat) (c : Ctx) :
    EachYieldsW gteMs k "Trio" (trio x y z) [.int x, .int y, .int z] c :=
  each_yieldsW [("@a", .int x), ("@b", .int y), ("@c", .int z)] k c

/-- **`trio_tally` の仕様**: Integer `x`・`y`・`z` の `Trio` について、`trio_tally(t)`（`t.tally`）は、組 `tallyEql [x, y, z]`
（はじめて出た順の値と、その値の数）・既定値 nil の新しい Hash をヒープの末尾に置いて返す。出力は変えない。 -/
theorem trio_tally_call (k : Nat) (x y z : Int) (c : Ctx) (st : St) :
    table gteMs (k + 3) "trio_tally" [trio x y z] c st =
      (.ok (.ref "Hash" st.heap.length),
        { st with heap := st.heap ++ [.hash (tallyEql [.int x, .int y, .int z]) .nil 0] }) := by
  let S : St := { st with env := [("t", trio x y z)] }
  have hcall := enum_tally_call (ms := gteMs) (k := k) (C := "Trio") (c := c) (st := S) (by with_unfolding_all rfl)
    (trio_each_yieldsW x y z k c) (by simp [hashKeyLike, hashKeyOk]) (by simp [isNaNKey])
    (fun i hi => fits_of_or (.inr ⟨by omega, by simp at hi; omega⟩))
  have hb : denote (table gteMs (k + 2)) GroupTallyEnum.«trio_tally».body c
      { st with env := ["t"].zip [trio x y z] } =
      (.ok (.ref "Hash" st.heap.length), { S with heap := st.heap ++ [.hash (tallyEql [.int x, .int y, .int z]) .nil 0] }) := by
    rw [GroupTallyEnum.Code.«trio_tally_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.«trio_tally», RubyM.bind_run, var_run, bindO_ok]
    show dispatch _ (trio x y z) "tally" [] c _ = _
    rw [dispatch_obj (f := "tally") _ _ _ (by decide)]
    exact hcall
  rw [table_call (m := GroupTallyEnum.«trio_tally») rfl rfl hb]

/-- `[x, y, z]` を 2 で割った余りの列。 -/
abbrev trioParity (x y z : Int) : List Value := [.int (x.fmod 2), .int (y.fmod 2), .int (z.fmod 2)]

/-- **`trio_group_count` の仕様**: Integer `x`・`y`・`z` の `Trio` について、`trio_group_count(t)`
（`calls = 0; g = t.group_by { |x| calls += 1; x % 2 }; [g, calls]`）は `[g, 3]` の新しい配列を返す。`g` は新しい Hash
（番地 `st.heap.length`）で、その組と値の配列は `GroupAt`（キーは 2 で割った余り）。出力は変えない。 -/
theorem trio_group_count_call (k : Nat) (x y z : Int) (c : Ctx) (st : St) :
    ∃ st' p ps, table gteMs (k + 3) "trio_group_count" [trio x y z] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some [.ref "Hash" st.heap.length, .int 3] ∧
      GroupAt st.heap.length ps [.int x, .int y, .int z] (trioParity x y z) st'.heap := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hb : ∃ S2 p ps, denote (table gteMs (k + 2)) GroupTallyEnum.«trio_group_count».body c
      { st with env := ["t"].zip [trio x y z] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Hash" st.heap.length, .int 3] ∧
      GroupAt st.heap.length ps [.int x, .int y, .int z] (trioParity x y z) S2.heap := by
    rw [GroupTallyEnum.Code.«trio_group_count_eq»]
    simp -implicitDefEqProofs only [GroupTallyEnum.Code.«trio_group_count», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [Env.lookup, Env.set, List.lookup]
    rw [sendBlock_obj _ _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM]
    let E0 : Env := [("calls", .int 0), ("t", trio x y z)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (UniqRangeHash.cntBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "calls" E = some (.int i) ∧ List.lookup "x" E = none
    obtain ⟨s', ps, hrun, -, hu, hG, ho, E, hF, hcl, -⟩ := enum_group_by_blk_inv (ms := gteMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J) (ks := trioParity x y z)
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl (trio_each_yieldsW x y z k c')
      rfl (by simp [hashKeyLike, hashKeyOk]) (by simp [isNaNKey]) (fun _ h => h.elim) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl⟩ (by
        intro i hi s ⟨ho, E, hF, hcl, hx⟩ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (.inr ⟨by omega, by simp at hi; omega⟩)
        have hxi : ∃ n : Int, [Value.int x, .int y, .int z][i] = .int n ∧
            ((trioParity x y z)[i]'(by simp at hi ⊢; omega)) = .int (n.fmod 2) := by
          rcases i with _ | _ | _ | i
          · exact ⟨x, rfl, rfl⟩
          · exact ⟨y, rfl, rfl⟩
          · exact ⟨z, rfl, rfl⟩
          · simp at hi; omega
        obtain ⟨n, hn, hkn⟩ := hxi
        obtain ⟨E', hy, hcl', hx'⟩ := UniqRangeHash.cnt_blk_step c n hF hcl hx hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hcl', hx'⟩
        rw [hn, hkn]; exact hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    erw [hcb]
    have hcl3 : List.lookup "calls" (List.filter (fun x => x.fst != "g") E) = some (.int 3) := by
      rw [lookup_filter_ne _ (by decide)]; simpa using hcl
    simp [bindO, hcl3, arrLit, allocO]
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, by simp [arrGet, S0], ps, GroupAt.append hG _⟩
  obtain ⟨S2, p, ps, hb, ho, hp, hG⟩ := hb
  exact ⟨_, p, ps, table_call (m := GroupTallyEnum.«trio_group_count») rfl rfl hb, ho, hp, hG⟩

end SpinelSem.Specs.GroupTallyEnum
