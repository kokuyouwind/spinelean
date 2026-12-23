import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EwoUniqSelect
import SpinelSem.EwoPackStopsLemmas
import SpinelSem.EnumrTwoUniqLemmas
import SpinelSem.SelectExcLemmas
import SpinelSem.EnumrOnePredUniqLemmas
import SpinelSem.Specs.EwoTwoApply

/-!
# tests/programs/ewo_uniq_select.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EwoUniqSelect.Code.<メソッド名>`）と、
それが評価器と一致すること（`EwoUniqSelect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EwoUniqSelect.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EwoUniqSelect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ewo_uniq_select.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EwoUniqSelect.program =
      { stdout := "2\n1\n0\n2\n0\n[[5, 3], [4, 3]]\n[]\n[[4, 3], [5, 3], [6, 3]]\n[]\n2\n1\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EwoTwoApply (ewoR_get)

/-- ewo_uniq_select.rb のメソッド表。 -/
def eusMs : Methods := [EwoUniqSelect.«ewo_uniq_gt», EwoUniqSelect.«range_ewo_uniq», EwoUniqSelect.«ewo_select_gt»,
  EwoUniqSelect.«range_ewo_select», EwoUniqSelect.«range_each_uniq»]

theorem eusMs_free : EnumrFree eusMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eusMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#uniq&", "Enumerator#select&", "Array#each_with_object", "Range#each_with_object",
      "Enumerator#%each_pack&", "Range#each"]) :
    NoDef eusMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 残した組の数は、true・false のキーの列だけを見て数えたものと同じ。 -/
theorem uniq_bool_pairs_length {α : Type} (f : α → Bool) (Z : List (Value × Value)) (xs : List α)
    (hZ : Z.map Prod.snd = xs.map (fun x => Value.bool (f x))) :
    (uniqByL (keyNorm ∘ Prod.snd) Z).length = (uniqByL f xs).length := by
  have h1 := uniqByL_map keyNorm Prod.snd Z
  rw [hZ, uniqByL_map] at h1
  have h2 : (keyNorm ∘ fun x => Value.bool (f x)) = Value.bool ∘ f := by funext x; rfl
  rw [h2, uniqByL_comp_inj Value.bool (fun a b h => by cases h; rfl)] at h1
  have := congrArg List.length h1
  simpa using this.symm

/-- 整数の列 `xs` のうち `t` より大きい要素 `x` について、組 `(x, t)` を集めた列。 -/
def gtPairs (xs : List Int) (t : Int) : List (Value × Value) :=
  (xs.filter (fun x => decide (x > t))).map (fun x => (.int x, .int t))

theorem gtPairs_take_succ (xs : List Int) (t : Int) {i : Nat} (hi : i < xs.length) :
    gtPairs (xs.take (i + 1)) t = gtPairs (xs.take i) t ++ (if xs[i] > t then [(.int xs[i], .int t)] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp -implicitDefEqProofs only [gtPairs, Option.toList_some, List.filter_append, List.map_append]
  by_cases h : xs[i] > t <;> simp [h]

/-!
### `each_with_object(k)` の Enumerator の `uniq`

`ewo_uniq_gt(xs, k)` は `xs.each_with_object(k).uniq { |x, m| x > m }.size`。`%each_pack` は `i` 番目に組 `[xs[i], k]` を渡し
（`arr_ewo_pack_stopsE`）、`enumr_uniq_two` が組を分けてブロックに渡す。キーは true か false なので、残る組の数は
`uniqByL (· > k)` の長さ（0〜2）。
-/

/-- **`ewo_uniq_gt` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `t` について、`ewo_uniq_gt(xs, t)` は `t` より大きいかどうかで
分けた種類の数、つまり `uniqByL (· > t) xs` の長さを返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewo_uniq_gt_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table eusMs (k + 8) "ewo_uniq_gt" [.ref "Array" pa, .int t] c st =
      (.ok (.int (uniqByL (fun x : Int => decide (x > t)) xs).length), st') ∧ st'.out = st.out := by
  let T := table eusMs (k + 7)
  have hb : ∃ S2, denote T EwoUniqSelect.«ewo_uniq_gt».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int t] } =
        (.ok (.int (uniqByL (fun x : Int => decide (x > t)) xs).length), S2) ∧ S2.out = st.out := by
    rw [EwoUniqSelect.Code.«ewo_uniq_gt_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [EwoUniqSelect.Code.«ewo_uniq_gt», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp -implicitDefEqProofs only [show ([("xs", Value.ref "Array" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := eusMs) (k := k + 5) (b := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) eusMs_free (eusMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.bool (decide (x > t)))
    have hpack := arr_ewo_pack_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4)
      (lo := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (ys := xs.map Value.int) eusMs_free (by simp [H1]; omega) (by simp [H1]; have := arrGet_lt ha; omega)
      (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (eusMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp -implicitDefEqProofs only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_bool_pairs_length (fun x : Int => decide (x > t)) Z xs
        (by rw [hZ, List.take_of_length_le (by simp)])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwoUniqSelect.«ewo_uniq_gt») rfl rfl hb, ho⟩

/-- **`range_ewo_uniq` の仕様**: Range `lo..up` と整数 `t` について、`range_ewo_uniq(lo, up, t)` は `t` より大きいかどうかで
分けた種類の数（`uniqByL (· > t)` の長さ）を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewo_uniq_call (k : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table eusMs (k + 8) "range_ewo_uniq" [.int lo, .int up, .int t] c st =
      (.ok (.int (uniqByL (fun x : Int => decide (x > t)) (rangeInts lo up)).length), st') ∧ st'.out = st.out := by
  let xs := rangeInts lo up
  let T := table eusMs (k + 7)
  have hb : ∃ S2, denote T EwoUniqSelect.«range_ewo_uniq».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int t] } =
        (.ok (.int (uniqByL (fun x : Int => decide (x > t)) xs).length), S2) ∧ S2.out = st.out := by
    rw [EwoUniqSelect.Code.«range_ewo_uniq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)]
    simp -implicitDefEqProofs only [EwoUniqSelect.Code.«range_ewo_uniq», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hk : E0.lookup "k" = .int t := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)] : Env) = E0 from rfl, hlo, hup, hk,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := eusMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (g := .int t) (c := c) (st := { st with env := E0 }) eusMs_free (eusMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.bool (decide (x > t)))
    have hpack := range_ewo_pack_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4)
      (p := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []]) eusMs_free (by simp [H1]; omega)
      (hA.obj.append _) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (eusMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa [xs, rangeInts] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "m") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp [xs, rangeInts])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_bool_pairs_length (fun x : Int => decide (x > t)) Z xs
        (by rw [hZ, List.take_of_length_le (by simp [xs, rangeInts])])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwoUniqSelect.«range_ewo_uniq») rfl rfl hb, ho⟩

/-!
### `each_with_object(k)` の Enumerator の `select`

`ewo_select_gt(xs, k)` は `xs.each_with_object(k).select { |x, m| x > m }`。`select` の `%each_pack` は `i` 回目に新しい組の配列
`[xs[i], k]` を渡し（`arr_ewo_pack_stopsE`）、ブロックはそれを `x` と `m` に分けて受ける。ブロックの値が truthy なら `select` は
その組の配列の番地をそのまま集める（`enumr_select_stopsE`）。不変条件は「集めた値は番地の列 `ps` で、その中身は順に
`gtPairs (xs.take i) k`（`PairsAt`）、`ps` はどれも組を作り始めた番地より後ろ」。
-/

/-- **`ewo_select_gt` の仕様**: 番地 `pa` の整数の配列 `xs` と整数 `t` について、`ewo_select_gt(xs, t)` は新しい配列を返し、
その中身は組の配列の番地の列 `ps` で、`ps` の中身は順に、`t` より大きい要素と `t` の組 `gtPairs xs t`。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewo_select_gt_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ p ps st', table eusMs (k + 8) "ewo_select_gt" [.ref "Array" pa, .int t] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some (ps.map (.ref "Array")) ∧ PairsAt st'.heap ps (gtPairs xs t) := by
  let T := table eusMs (k + 7)
  have hb : ∃ p ps S2, denote T EwoUniqSelect.«ewo_select_gt».body c
        { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int t] } = (.ok (.ref "Array" p), S2) ∧
        S2.out = st.out ∧ arrGet S2.heap p = some (ps.map (.ref "Array")) ∧ PairsAt S2.heap ps (gtPairs xs t) := by
    rw [EwoUniqSelect.Code.«ewo_select_gt_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("k", Value.int t)]
    simp -implicitDefEqProofs only [EwoUniqSelect.Code.«ewo_select_gt», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp -implicitDefEqProofs only [show ([("xs", Value.ref "Array" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp -implicitDefEqProofs only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := eusMs) (k := k + 5) (b := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) eusMs_free (eusMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ ps : List Nat, vs = ps.map (.ref "Array") ∧ (∀ q ∈ ps, H1.length + 1 ≤ q) ∧
        PairsAt s.heap ps (gtPairs (xs.take i) t)
    have hpl := arrGet_lt ha
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := arr_ewo_pack_stopsE (W := fun j => False ∨ j = H1.length) (k := k + 4) (lo := H1.length + 1) (c := c)
      (h := H1 ++ [.arr []]) (ys := xs.map Value.int) eusMs_free (by rw [hH1]; simp -implicitDefEqProofs only [false_or, n0]; omega)
      (by rw [hH1]; simp -implicitDefEqProofs only [false_or]; omega) (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _)
      (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsE (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (f := "select") builtinEnumTarget_enumrSelect (eusMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i vs s e h => h)
      (fun i vs s u ⟨h1, h2, ps, h3, h4, h5⟩ => ⟨h1, h2, ps, h3, h4, h5.mono (fun _ _ hg => arrGet_append_list hg u)⟩)
      (fun i vs s o ⟨h1, h2, ps, h3, h4, h5⟩ => ⟨h1, h2, ps, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by rw [arrGet_set_ne (by have := h4 q hq; omega)]; exact hg) h5⟩)
      ⟨rfl, rfl, [], rfl, by simp, by simp [gtPairs, PairsAt]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, ps, hvs, hge0, hpa⟩ _ _ hR
        obtain ⟨p, rfl, hlo, hi, hp⟩ := hR
        have hi' : i < xs.length := by simpa using hil
        have hyi : (xs.map Value.int)[i] = .int xs[i] := by simp
        rw [hyi] at hp
        let Ex : Env := (E0.set "x" (.int xs[i])).set "m" (.int t)
        have hbind : bindParams E0 ["x", "m"] (yieldArgs ["x", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int xs[i] := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        have hres : restoreVars E0 ["x", "m"] Ex = E0 := by simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["x", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [gtPairs_take_succ xs t hi']
          by_cases hgt : xs[i] > t
          · refine ⟨ps ++ [p], ?_, ?_, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hge0 q hq
              · simp at hq; subst hq; exact hlo
            · simp -implicitDefEqProofs only [hgt, ↓reduceIte]
              exact hpa.snoc hp
          · refine ⟨ps, ?_, hge0, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · simp -implicitDefEqProofs only [hgt, ↓reduceIte, List.append_nil]
              exact hpa)
    rcases hcase with ⟨vs, rfl, -, -, hget, -, ho, hfr, ps, hvs, -, hpa⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, ps, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, by rw [← hvs]; exact hget, ?_⟩
      rw [List.length_map, List.take_of_length_le (by simp)] at hpa
      exact hpa
    · exact hF.elim
  obtain ⟨p, ps, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨p, ps, _, table_call (m := EwoUniqSelect.«ewo_select_gt») rfl rfl hb, ho, h1, h2⟩

/-- **`range_ewo_select` の仕様**: Range `lo..up` と整数 `t` について、`range_ewo_select(lo, up, t)` は新しい配列を返し、その中身は
組の配列の番地の列 `ps` で、`ps` の中身は順に、`t` より大きい要素と `t` の組 `gtPairs (rangeInts lo up) t`。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewo_select_call (k : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ p ps st', table eusMs (k + 8) "range_ewo_select" [.int lo, .int up, .int t] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some (ps.map (.ref "Array")) ∧
      PairsAt st'.heap ps (gtPairs (rangeInts lo up) t) := by
  let xs := rangeInts lo up
  have hxl : xs.length = rangeLen lo up false := by simp [xs, rangeInts]
  let T := table eusMs (k + 7)
  have hb : ∃ p ps S2, denote T EwoUniqSelect.«range_ewo_select».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int t] } = (.ok (.ref "Array" p), S2) ∧
        S2.out = st.out ∧ arrGet S2.heap p = some (ps.map (.ref "Array")) ∧ PairsAt S2.heap ps (gtPairs xs t) := by
    rw [EwoUniqSelect.Code.«range_ewo_select_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)]
    simp -implicitDefEqProofs only [EwoUniqSelect.Code.«range_ewo_select», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    have hk : E0.lookup "k" = .int t := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)] : Env) = E0 from rfl, hlo, hup, hk,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := eusMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (g := .int t) (c := c) (st := { st with env := E0 }) eusMs_free (eusMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ ps : List Nat, vs = ps.map (.ref "Array") ∧ (∀ q ∈ ps, H1.length + 1 ≤ q) ∧
        PairsAt s.heap ps (gtPairs (xs.take i) t)
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := range_ewo_pack_stopsE (W := fun j => False ∨ j = H1.length) (k := k + 4) (p := H1.length + 1) (c := c)
      (h := H1 ++ [.arr []]) eusMs_free (by rw [hH1]; simp -implicitDefEqProofs only [false_or, n0]; omega) (hA.obj.append _) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsE (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (f := "select") builtinEnumTarget_enumrSelect (eusMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i vs s e h => h)
      (fun i vs s u ⟨h1, h2, ps, h3, h4, h5⟩ => ⟨h1, h2, ps, h3, h4, h5.mono (fun _ _ hg => arrGet_append_list hg u)⟩)
      (fun i vs s o ⟨h1, h2, ps, h3, h4, h5⟩ => ⟨h1, h2, ps, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by rw [arrGet_set_ne (by have := h4 q hq; omega)]; exact hg) h5⟩)
      ⟨rfl, rfl, [], rfl, by simp, by simp [gtPairs, PairsAt]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, ps, hvs, hge0, hpa⟩ _ _ hR
        obtain ⟨p, rfl, hlo, hi, hp⟩ := hR
        rw [rangeVals_getElem] at hp
        have hi' : i < xs.length := by rw [hxl]; simpa using hil
        have hxi : xs[i] = lo + i := by simp [xs, rangeInts]
        rw [← hxi] at hp
        let Ex : Env := (E0.set "x" (.int xs[i])).set "m" (.int t)
        have hbind : bindParams E0 ["x", "m"] (yieldArgs ["x", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hlx : Ex.lookup "x" = .int xs[i] := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        have hres : restoreVars E0 ["x", "m"] Ex = E0 := by simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["x", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [gtPairs_take_succ xs t hi']
          by_cases hgt : xs[i] > t
          · refine ⟨ps ++ [p], ?_, ?_, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hge0 q hq
              · simp at hq; subst hq; exact hlo
            · simp -implicitDefEqProofs only [hgt, ↓reduceIte]
              exact hpa.snoc hp
          · refine ⟨ps, ?_, hge0, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · simp -implicitDefEqProofs only [hgt, ↓reduceIte, List.append_nil]
              exact hpa)
    rcases hcase with ⟨vs, rfl, -, -, hget, -, ho, hfr, ps, hvs, -, hpa⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, ps, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, by rw [← hvs]; exact hget, ?_⟩
      rw [List.take_of_length_le (by simp [xs, rangeInts])] at hpa
      exact hpa
    · exact hF.elim
  obtain ⟨p, ps, S2, hb, ho, h1, h2⟩ := hb
  exact ⟨p, ps, _, table_call (m := EwoUniqSelect.«range_ewo_select») rfl rfl hb, ho, h1, h2⟩

/-!
### 値を1つ渡す Enumerator の `uniq`

`range_each_uniq(lo, up, k)` は `(lo..up).each.uniq { |x| x > k }.size`。`each` の Enumerator は受けた値をそのまま渡すので
（`ValsOther`）、`%each_pack` が `i` 番目に `lo + i` を渡し（`range_enum_stopsE`）、`enumr_uniq_one` がそれをブロックに渡す。
-/

/-- **`range_each_uniq` の仕様**: Range `lo..up` と整数 `t` について、`range_each_uniq(lo, up, t)` は `t` より大きいかどうかで
分けた種類の数（`uniqByL (· > t)` の長さ）を返す。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_each_uniq_call (k : Nat) (lo up t : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table eusMs (k + 8) "range_each_uniq" [.int lo, .int up, .int t] c st =
      (.ok (.int (uniqByL (fun x : Int => decide (x > t)) (rangeInts lo up)).length), st') ∧ st'.out = st.out := by
  let xs := rangeInts lo up
  let T := table eusMs (k + 7)
  have hb : ∃ S2, denote T EwoUniqSelect.«range_each_uniq».body c
        { st with env := ["lo", "up", "k"].zip [Value.int lo, .int up, .int t] } =
        (.ok (.int (uniqByL (fun x : Int => decide (x > t)) xs).length), S2) ∧ S2.out = st.out := by
    rw [EwoUniqSelect.Code.«range_each_uniq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)]
    simp -implicitDefEqProofs only [EwoUniqSelect.Code.«range_each_uniq», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int t)] : Env) = E0 from rfl, hlo, hup,
      bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_enumr (ms := eusMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) eusMs_free (eusMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hR1 : EnumRecv H1 n0 (.range lo up false) := by
      obtain ⟨fs', hf, h1, h2, -⟩ := hA; exact ⟨fs', hf, h1, h2⟩
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.bool (decide (x > t)))
    have hpack := range_enum_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4) (a := n0)
      (lo := lo) (up := up) (x := false) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []]) (.inl rfl)
      (eusMs_nodef _ (by simp [blockName])) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_one (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (P := fun s => EnumRecv s.heap n0 (.range lo up false))
      (eusMs_nodef _ (by simp)) hR1.vals (fun _ h => h.elim)
      (fun s hs => by
        obtain ⟨fs', hf, h1, h2⟩ := hR1
        exact ⟨fs', by rw [hs]; exact fieldsGet_append_list hf _, h1, h2⟩) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s v ⟨ho, hfr, hZ⟩ _ hR
        obtain ⟨hi, rfl⟩ := hR
        rw [rangeVals_getElem]
        have hi' : i < xs.length := by simpa [xs, rangeInts] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs_one, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("k" == "x") = false by decide]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [show List.lookup "k" (List.filter (fun x => x.fst != "x") E0) = some (.int t) from rfl, evalBinOp_gt]
        simp -implicitDefEqProofs only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp [xs, rangeInts])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp -implicitDefEqProofs only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_bool_pairs_length (fun x : Int => decide (x > t)) Z xs
        (by rw [hZ, List.take_of_length_le (by simp [xs, rangeInts])])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EwoUniqSelect.«range_each_uniq») rfl rfl hb, ho⟩

end SpinelSem.Specs.EwoUniqSelect
