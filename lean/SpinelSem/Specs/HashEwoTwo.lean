import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoTwo
import SpinelSem.HashEwoLemmas
import SpinelSem.HashSliceConsContentsLemmas
import SpinelSem.Specs.EwoUniqSelect

/-!
# tests/programs/hash_ewo_two.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoTwo.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoTwo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoTwo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoTwo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_two.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoTwo.program =
      { stdout := "2\n0\n2\n1\n0\n[[[1, 5], 3], [[3, 7], 3]]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EwoUniqSelect (uniq_bool_pairs_length)

/-- hash_ewo_two.rb のメソッド表。 -/
def hetMs : Methods := [HashEwoTwo.«hash_ewo_count», HashEwoTwo.«hash_ewo_uniq», HashEwoTwo.«hash_ewo_select»]

theorem hetMs_free : EnumrFree hetMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hetMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#count&", "Enumerator#uniq&", "Enumerator#select&", "Hash#each_with_object",
      "Hash#each_with_object&", "Enumerator#%each_pack&"]) : NoDef hetMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 整数の組の列を Hash の組の列にしたもの。 -/
def intPairs (ps : List (Int × Int)) : List (Value × Value) := ps.map (fun p => (.int p.1, .int p.2))

/-- `hashEwoR` の値 `[組の配列, memo]` の中身: 1つ目は `i` 番目の組 `[k, v]` の配列、2つ目は memo。 -/
theorem hashEwoR_get {ps : List (Int × Int)} {g : Value} {L0 i : Nat} {H : Heap} {p : Nat} {x0 x1 : Value}
    (hR : hashEwoR (intPairs ps) g L0 i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ q, ∃ hi : i < ps.length, x0 = .ref "Array" q ∧ x1 = g ∧ arrGet H q = some [.int ps[i].1, .int ps[i].2] := by
  obtain ⟨p', q, kv, hkv, hv, -, -, hg, hq⟩ := hR
  cases hv
  rw [hp] at hg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hg
  have hi : i < ps.length := by
    have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
  refine ⟨q, hi, hg.1, hg.2, ?_⟩
  have : kv = (.int ps[i].1, .int ps[i].2) := by
    simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
  subst this
  exact hq

/-!
### Hash の `each_with_object(k)` の Enumerator の `count`

`hash_ewo_count(h, k)` は `h.each_with_object(k).count { |kv, m| kv[1] > m }`。`%each_pack` は `i` 回目に組 `[[k, v], memo]` を渡し
（`hash_ewo_pack_stopsET`。回しているあいだだけ Hash の番地を書き換える）、`enumr_count_twoT` が組を分けてブロックに渡す。
-/

/-- **`hash_ewo_count` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、`t` が整数のとき、`hash_ewo_count(h, t)` は値が `t` より
大きい組の数を返す。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと、数が整数のモードに収まること。 -/
theorem hash_ewo_count_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (m0 : Nat) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, m0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (j : Int)) :
    ∃ st', table hetMs (k + 8) "hash_ewo_count" [.ref "Hash" pa, .int t] c st =
      (.ok (.int (ps.countP (·.2 > t))), st') ∧ st'.out = st.out := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  let T := table hetMs (k + 7)
  have hb : ∃ S2, denote T HashEwoTwo.«hash_ewo_count».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (.int (ps.countP (·.2 > t))), S2) ∧ S2.out = st.out := by
    rw [HashEwoTwo.Code.«hash_ewo_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoTwo.Code.«hash_ewo_count», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hetMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hetMs_free (hetMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      m = (ps.take i).countP (·.2 > t)
    have hpack := hash_ewo_pack_stopsET (W := fun _ => False) (k := k + 2) (b := n0) (a := pa) (L0 := H1.length) (c := c)
      (h := H1) (hetMs_nodef _ (by simp)) (hetMs_nodef _ (by simp)) id id hA.obj (hashGet_append_left hh)
      (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoT (k := k + 2) (a := n0) (h := H1)
      (hetMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (by simpa [hel] using hfit)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h) (fun i m s H h _ => h) (fun _ _ _ h => h.elim) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hm⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [hm, List.take_add_one, List.getElem?_eq_getElem hi, List.countP_append]
          by_cases hx : ps[i].2 > t <;> simp [hx, Value.truthy])
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hm⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [hm, List.take_of_length_le (by simp [hel])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashEwoTwo.«hash_ewo_count») rfl rfl hb, ho⟩

/-!
### Hash の `each_with_object(k)` の Enumerator の `uniq`

`hash_ewo_uniq(h, k)` は `h.each_with_object(k).uniq { |kv, m| kv[0] > m }.size`。キーは true か false なので、残る組の数は
キーが `k` より大きいかどうかで分けた種類の数（`uniqByL` の長さ。0〜2）。
-/

/-- **`hash_ewo_uniq` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、`t` が整数のとき、`hash_ewo_uniq(h, t)` はキーが `t` より
大きいかどうかで分けた種類の数（`uniqByL (·.1 > t) ps` の長さ）を返す。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_uniq_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (m0 : Nat) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, m0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table hetMs (k + 8) "hash_ewo_uniq" [.ref "Hash" pa, .int t] c st =
      (.ok (.int (uniqByL (fun p : Int × Int => decide (p.1 > t)) ps).length), st') ∧ st'.out = st.out := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hetMs (k + 7)
  have hb : ∃ S2, denote T HashEwoTwo.«hash_ewo_uniq».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (.int (uniqByL (fun p : Int × Int => decide (p.1 > t)) ps).length), S2) ∧ S2.out = st.out := by
    rw [HashEwoTwo.Code.«hash_ewo_uniq_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoTwo.Code.«hash_ewo_uniq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hetMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hetMs_free (hetMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (ps.take i).map (fun p => Value.bool (decide (p.1 > t)))
    have hpack := hash_ewo_pack_stopsET (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 2) (b := n0)
      (a := pa) (L0 := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (hetMs_nodef _ (by simp)) (hetMs_nodef _ (by simp)) (by simp [H1]; omega) (by simp [H1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_twoT (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (hetMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim)
      (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s H h _ => h) (fun _ _ _ h => h.elim) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_zero]
        simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_bool_pairs_length (fun p : Int × Int => decide (p.1 > t)) Z ps
        (by rw [hZ, List.take_of_length_le (by simp [hel])])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashEwoTwo.«hash_ewo_uniq») rfl rfl hb, ho⟩

/-!
### Hash の `each_with_object(k)` の Enumerator の `select`

`hash_ewo_select(h, k)` は `h.each_with_object(k).select { |kv, m| kv[1] > m }`。ブロックの値が truthy なら、`select` はブロックに
渡った組の配列 `[[k, v], memo]` の番地をそのまま集める（`enumr_select_stopsET`）。不変条件は「集めた値は番地の列 `qs` で、その中身は
順に `[組の配列, memo]`、組の配列の番地の列 `rs` の中身は順に値が `k` より大きい組、`qs`・`rs` はどれも組を作り始めた番地より後ろ」。
-/

theorem filter_take_succ {α : Type} (f : α → Bool) (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).filter f = (xs.take i).filter f ++ (if f xs[i] then [xs[i]] else []) := by
  rw [List.take_add_one, List.filter_append, List.getElem?_eq_getElem hi]
  cases h : f xs[i] <;> simp [List.filter, h]

/-- **`hash_ewo_select` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、`t` が整数のとき、`hash_ewo_select(h, t)` は新しい配列を
返す。その中身は番地の列 `qs` で、`qs` の中身は順に `[組の配列, t]`、組の配列の番地の列 `rs` の中身は順に、値が `t` より大きい組 `[k, v]`。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_ewo_select_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (m0 : Nat) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, m0)) (hfuel : ps.length < c.fuel) :
    ∃ p qs rs st', table hetMs (k + 8) "hash_ewo_select" [.ref "Hash" pa, .int t] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some (qs.map (.ref "Array")) ∧
      PairsAt st'.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
      PairsAt st'.heap rs (intPairs (ps.filter (fun p => decide (p.2 > t)))) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpa : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  let T := table hetMs (k + 7)
  have hb : ∃ p qs rs S2, denote T HashEwoTwo.«hash_ewo_select».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (.ref "Array" p), S2) ∧
        S2.out = st.out ∧ arrGet S2.heap p = some (qs.map (.ref "Array")) ∧
        PairsAt S2.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
        PairsAt S2.heap rs (intPairs (ps.filter (fun p => decide (p.2 > t)))) := by
    rw [HashEwoTwo.Code.«hash_ewo_select_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [HashEwoTwo.Code.«hash_ewo_select», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hetMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) hetMs_free (hetMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "select") = "Enumerator#select" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let L0 := H1.length + 1
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ qs rs : List Nat, vs = qs.map (.ref "Array") ∧ (∀ x ∈ qs ++ rs, L0 ≤ x) ∧
        PairsAt s.heap qs (rs.map (fun r => (.ref "Array" r, .int t))) ∧
        PairsAt s.heap rs (intPairs ((ps.take i).filter (fun p => decide (p.2 > t))))
    have hH1 : H1.length = n0 + 1 := by simp [H1, n0]
    have hpack := hash_ewo_pack_stopsET (W := fun j => False ∨ j = H1.length) (k := k + 2) (b := n0)
      (a := pa) (L0 := L0) (c := c) (h := H1 ++ [.arr []])
      (hetMs_nodef _ (by simp)) (hetMs_nodef _ (by simp)) (by simp [hH1]) (by simp [hH1]; omega)
      (hA.obj.append _) (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_select_stopsET (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (T := (· = pa)) (f := "select") builtinEnumTarget_enumrSelect (hetMs_nodef _ (by simp [blockName])) (by decide)
      (fun _ h => h.elim) (fun j hj => by subst hj; simp [H1]; omega) (fun s hs => by rw [hs]; simp [L0]) hpack
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i vs s e h => h)
      (fun i vs s H ⟨h1, h2, qs, rs, h3, h4, h5, h6⟩ hu => ⟨h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_left _ hx); simp [L0, H1] at this; omega) hg) h5,
        PairsAt.mono_mem (fun x hx ys hg => hu.arrGet (fun h => by
          have := h4 x (List.mem_append_right _ hx); simp [L0, H1] at this; omega) hg) h6⟩)
      (fun _ _ _ h => h.elim)
      (fun i vs s o ⟨h1, h2, qs, rs, h3, h4, h5, h6⟩ => ⟨h1, h2, qs, rs, h3, h4,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_left _ hq); simp [L0] at this; omega)]; exact hg) h5,
        PairsAt.mono_mem (fun q hq ys hg => by
          rw [arrGet_set_ne (by have := h4 q (List.mem_append_right _ hq); simp [L0] at this; omega)]; exact hg) h6⟩)
      ⟨rfl, rfl, [], [], rfl, by simp, by simp [PairsAt], by simp [PairsAt, intPairs]⟩
      (by
        intro i hil vs s v ⟨ho, hfr, qs, rs, hvs, hge, hpa1, hpa2⟩ _ _ hR
        obtain ⟨p, q, kv, hkv, rfl, hpL, hqL, hp, hq⟩ := hR
        have hi : i < ps.length := by
          have := (List.getElem?_eq_some_iff.1 hkv).1; simpa [intPairs] using this
        have hkv' : kv = (.int ps[i].1, .int ps[i].2) := by
          simp [intPairs, List.getElem?_map, List.getElem?_eq_getElem hi] at hkv; exact hkv.symm
        subst hkv'
        let Ex : Env := (E0.set "kv" (.ref "Array" q)).set "m" (.int t)
        have hbind : bindParams E0 ["kv", "m"] (yieldArgs ["kv", "m"] [Value.ref "Array" p] s.heap) = Ex := by
          simp [yieldArgs, hp, bindParams, Ex]
        have hres : restoreVars E0 ["kv", "m"] Ex = E0 := by
          simp [restoreVars, Ex, E0, Env.set, List.filter, List.lookup]
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok]
        have hlkv : Ex.lookup "kv" = .ref "Array" q := by simp [Ex, E0, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int t := by simp [Ex, E0, Env.set, Env.lookup]
        simp only [hlkv, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨Ex, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
        · show restoreVars E0 ["kv", "m"] Ex :: st.frames = E0 :: st.frames
          rw [hres]
        · rw [filter_take_succ _ _ hi]
          by_cases hgt : ps[i].2 > t
          · refine ⟨qs ++ [p], rs ++ [q], ?_, ?_, ?_, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with (hx | rfl) | (hx | rfl)
              · exact hge x (List.mem_append_left _ hx)
              · exact hpL
              · exact hge x (List.mem_append_right _ hx)
              · exact hqL
            · simpa using hpa1.snoc (kv := (.ref "Array" q, .int t)) hp
            · simp only [hgt, decide_true, ↓reduceIte, intPairs, List.map_append] at hpa2 ⊢
              exact hpa2.snoc (kv := (.int ps[i].1, .int ps[i].2)) hq
          · refine ⟨qs, rs, ?_, hge, hpa1, ?_⟩
            · simp [Value.truthy, hgt, hvs]
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              exact hpa2)
    rcases hcase with ⟨vs, rfl, -, -, hget, -, ho, hfr, qs, rs, hvs, -, hpa1, hpa2⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨_, qs, rs, { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        by rw [← hvs]; exact hget, hpa1, ?_⟩
      rw [List.take_of_length_le (by simp [intPairs])] at hpa2
      exact hpa2
    · exact hF.elim
  obtain ⟨p, qs, rs, S2, hb, ho, h1, h2, h3⟩ := hb
  exact ⟨p, qs, rs, _, table_call (m := HashEwoTwo.«hash_ewo_select») rfl rfl hb, ho, h1, h2, h3⟩

end SpinelSem.Specs.HashEwoTwo
