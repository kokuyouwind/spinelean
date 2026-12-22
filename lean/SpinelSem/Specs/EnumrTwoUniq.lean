import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumrTwoUniq
import SpinelSem.EwiPackStopsLemmas
import SpinelSem.EnumrTwoUniqLemmas

/-!
# tests/programs/enumr_two_uniq.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumrTwoUniq.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumrTwoUniq.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumrTwoUniq.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumrTwoUniq

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumr_two_uniq.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumrTwoUniq.program =
      { stdout := "3\n0\n2\n[[5, 0], [7, 2]]\n[[5, 0], [6, 1]]\n3\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- enumr_two_uniq.rb のメソッド表。 -/
def etuMs : Methods := [EnumrTwoUniq.«ewi_uniq_mod», EnumrTwoUniq.«ewi_uniq_first», EnumrTwoUniq.«range_ewi_uniq»]

theorem etuMs_free : EnumrFree etuMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem etuMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#uniq&", "Array#each_with_index", "Range#each_with_index"]) : NoDef etuMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 残した組の数は、キーの列だけを見て数えたものと同じ（整数のキーは `keyNorm` で変わらない）。 -/
theorem uniq_pairs_length {α : Type} (f : α → Int) (Z : List (Value × Value)) (xs : List α)
    (hZ : Z.map Prod.snd = xs.map (fun x => Value.int (f x))) :
    (uniqByL (keyNorm ∘ Prod.snd) Z).length = (uniqByL f xs).length := by
  have h1 := uniqByL_map keyNorm Prod.snd Z
  rw [hZ, uniqByL_map] at h1
  have h2 : (keyNorm ∘ fun x => Value.int (f x)) = Value.int ∘ f := by funext x; rfl
  rw [h2, uniqByL_comp_inj Value.int (fun a b h => by cases h; rfl)] at h1
  have := congrArg List.length h1
  simpa using this.symm

theorem fits_fmod3 (m : IntMode) (x : Int) : Fits m (x.fmod 3) :=
  fits_of_or (.inr ⟨Int.fmod_nonneg_of_pos x (by decide), by have := Int.fmod_lt_of_pos x (b := 3) (by decide); omega⟩)

/-!
### 要素と添字を受けるブロックの `uniq`

`ewi_uniq_mod(xs)` は `xs.each_with_index.uniq { |x, i| x % 3 }.size`。each_with_index の Enumerator の `uniq` は、要素と添字の
2つの値を分けてブロックに渡し（`enumr_uniq_two`）、キーがはじめて出た位置の組 `[x, i]` を残す。残した組の数は、余りで見た
`uniqByL` の長さ。
-/

/-- **`ewi_uniq_mod` の仕様**: 番地 `pa` の整数の配列 `xs` について、`ewi_uniq_mod(xs)` は 3 で割った余り（Ruby の `%`。
`Int.fmod`）が違う要素の数、つまり余りがはじめて出た位置だけを残した列 `uniqByL (·.fmod 3) xs` の長さを返す。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_uniq_mod_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table etuMs (k + 8) "ewi_uniq_mod" [.ref "Array" pa] c st =
      (.ok (.int (uniqByL (fun x : Int => x.fmod 3) xs).length), st') ∧ st'.out = st.out := by
  let T := table etuMs (k + 7)
  have hb : ∃ S2, denote T EnumrTwoUniq.«ewi_uniq_mod».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.int (uniqByL (fun x : Int => x.fmod 3) xs).length), S2) ∧ S2.out = st.out := by
    rw [EnumrTwoUniq.Code.«ewi_uniq_mod_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EnumrTwoUniq.Code.«ewi_uniq_mod», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := etuMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) etuMs_free (etuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.int (x.fmod 3))
    have hpack := arr_ewi_pack_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4)
      (lo := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (ys := xs.map Value.int) etuMs_free (by simp [H1]; omega) (by simp [H1]; have := arrGet_lt ha; omega)
      (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (etuMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, lit_run (show Fits c.mode 3 from fits_of_or (.inr ⟨by decide, by decide⟩)), bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod (by decide) (fits_fmod3 _ _)]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_pairs_length (fun x : Int => x.fmod 3) Z xs
        (by rw [hZ, List.take_of_length_le (by simp)])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrTwoUniq.«ewi_uniq_mod») rfl rfl hb, ho⟩

/-- **`ewi_uniq_first` の仕様**: 番地 `pa` の整数の配列 `xs` について、`ewi_uniq_first(xs)` は違う要素の数（`uniqByL id xs` の長さ）を
返す。引数が1つのブロック `{ |x| x }` は、分けて渡された2つの値のうち要素だけを受ける。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと。 -/
theorem ewi_uniq_first_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table etuMs (k + 8) "ewi_uniq_first" [.ref "Array" pa] c st =
      (.ok (.int (uniqByL (fun x : Int => x) xs).length), st') ∧ st'.out = st.out := by
  let T := table etuMs (k + 7)
  have hb : ∃ S2, denote T EnumrTwoUniq.«ewi_uniq_first».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.int (uniqByL (fun x : Int => x) xs).length), S2) ∧ S2.out = st.out := by
    rw [EnumrTwoUniq.Code.«ewi_uniq_first_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EnumrTwoUniq.Code.«ewi_uniq_first», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hxs : E0.lookup "xs" = .ref "Array" pa := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, hxs, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := etuMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) etuMs_free (etuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.int x)
    have hpack := arr_ewi_pack_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4)
      (lo := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []])
      (ys := xs.map Value.int) etuMs_free (by simp [H1]; omega) (by simp [H1]; have := arrGet_lt ha; omega)
      (hA.obj.append _) (arrGet_append_list (arrGet_append_list ha _) _) (by simpa using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (etuMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [var_run, Env.lookup, List.lookup, beq_self_eq_true]
        simp only [retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_pairs_length (fun x : Int => x) Z xs
        (by rw [hZ, List.take_of_length_le (by simp)])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrTwoUniq.«ewi_uniq_first») rfl rfl hb, ho⟩

/-- **`range_ewi_uniq` の仕様**: Range `lo..up` について、`range_ewi_uniq(lo, up)` は 3 で割った余りが違う要素の数
（`uniqByL (·.fmod 3)` の長さ）を返す。Range を元にした each_with_index の Enumerator にも `enumr_uniq_two` がそのまま使える。
出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem range_ewi_uniq_call (k : Nat) (lo up : Int) (c : Ctx) (st : St) (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table etuMs (k + 8) "range_ewi_uniq" [.int lo, .int up] c st =
      (.ok (.int (uniqByL (fun x : Int => x.fmod 3) (rangeInts lo up)).length), st') ∧ st'.out = st.out := by
  let xs := rangeInts lo up
  let T := table etuMs (k + 7)
  have hb : ∃ S2, denote T EnumrTwoUniq.«range_ewi_uniq».body c
        { st with env := ["lo", "up"].zip [Value.int lo, .int up] } =
        (.ok (.int (uniqByL (fun x : Int => x.fmod 3) xs).length), S2) ∧ S2.out = st.out := by
    rw [EnumrTwoUniq.Code.«range_ewi_uniq_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up)]
    simp only [EnumrTwoUniq.Code.«range_ewi_uniq», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hup : E0.lookup "up" = .int up := by simp [E0, Env.lookup, List.lookup]
    simp only [show ([("lo", Value.int lo), ("up", Value.int up)] : Env) = E0 from rfl, hlo, hup, bindO_ok, rangeM_run]
    obtain ⟨fs1, heach, hA⟩ := range_each_with_index_enumr (ms := etuMs) (k := k + 5) (lo := lo) (up := up) (x := false)
      (c := c) (st := { st with env := E0 }) etuMs_free (etuMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "uniq") = "Enumerator#uniq" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → List (Value × Value) → St → Prop := fun i Z s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      Z.map Prod.snd = (xs.take i).map (fun x => Value.int (x.fmod 3))
    have hpack := range_ewi_pack_stopsE (W := fun j => False ∨ j = H1.length ∨ j = H1.length + 1) (k := k + 4)
      (p := H1.length + 2) (c := c) (h := H1 ++ [.hash [] .nil 0, .arr []]) etuMs_free (by simp [H1]; omega)
      (hA.obj.append _) hfuel
    obtain ⟨r, s', hrun, hcase⟩ := enumr_uniq_two (k := k + 2) (a := n0) (h := H1) (W0 := fun _ => False)
      (etuMs_nodef _ (by simp)) hA.obj.valsTwo (fun _ h => h.elim) (fun s hs => by rw [hs]; simp) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J (fun _ _ => False) rfl
      (fun i Z s e h => h) (fun i Z s t h => h) (fun i Z s j o h _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil Z s p x0 x1 ⟨ho, hfr, hZ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa [xs, rangeInts] using hil
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, lit_run (show Fits c.mode 3 from fits_of_or (.inr ⟨by decide, by decide⟩)), bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mod (by decide) (fits_fmod3 _ _)]
        simp only [liftE, retToO, handleO, excO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by simp [hashKeyLike, hashKeyOk], by simp [isNaNKey], ho, ?_, ?_⟩
        · simp [restoreVars, E0, List.lookup]
        · rw [List.map_append, hZ, List.take_add_one, List.getElem?_eq_getElem hi']
          simp [xs, rangeInts])
    rcases hcase with ⟨Z, rfl, -, hZl, hZa, -, ho, hfr, hZ⟩ | ⟨_, _, _, _, hF⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok]
      rw [dispatch_array, arr_size_run (st := { env := E0, out := s'.out, heap := s'.heap, frames := st.frames }) rfl hZa]
      refine ⟨{ env := E0, out := s'.out, heap := s'.heap, frames := st.frames }, ?_, ho⟩
      rw [List.length_map, uniq_pairs_length (fun x : Int => x.fmod 3) Z xs
        (by rw [hZ, List.take_of_length_le (by simp [xs, rangeInts])])]
    · exact hF.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrTwoUniq.«range_ewi_uniq») rfl rfl hb, ho⟩

end SpinelSem.Specs.EnumrTwoUniq
