import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ReverseEachSpec
import SpinelSem.ReverseEachLemmas

/-!
# tests/programs/reverse_each_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ReverseEachSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`ReverseEachSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ReverseEachSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ReverseEachSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/reverse_each_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ReverseEachSpec.program =
      { stdout := "[30, 20, 10]\n[]\n123\n13\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- reverse_each_spec.rb のメソッド表。 -/
def resMs : Methods := [ReverseEachSpec.«rev_scaled», ReverseEachSpec.«horner»]

theorem resMs_free : EnumrFree resMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem resMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Array#reverse_each&", "Array#reverse_each"]) :
    NoDef resMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### ブロックなしの `reverse_each` の Enumerator の `map`

`rev_scaled(xs, m)` は `e = xs.reverse_each` の `e.map { |x| x * m }`。Enumerator の `map` は `%each_pack` で値を受け取り
（`enumr_map_stopsE`）、`%each_pack` は配列の `reverse_each` に任せて要素を後ろから渡す（`rev_enum_chunkStopsE`）。
不変条件は「集めた値は、後ろから `i` 個の要素の `m` 倍」。
-/

/-- **`rev_scaled` の仕様**: 整数の配列 `xs`（番地 `pa`）と整数 `m` について、`rev_scaled(xs, m)` は `xs` を後ろから並べて
それぞれ `m` 倍した新しい配列を返す。出力は変えない。前提は、積が整数のモードに収まること、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは添字が Integer に収まること）。 -/
theorem rev_scaled_call (k pa : Nat) (xs : List Int) (m : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ x ∈ xs, Fits c.mode (x * m)) :
    ∃ st', table resMs (k + 6) "rev_scaled" [.ref "Array" pa, .int m] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (xs.reverse.map (fun x => .int (x * m))) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table resMs (k + 5)
  have hb : ∃ S2, denote T ReverseEachSpec.«rev_scaled».body c
        { st with env := ["xs", "m"].zip [Value.ref "Array" pa, .int m] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (xs.reverse.map (fun x => .int (x * m))) := by
    rw [ReverseEachSpec.Code.«rev_scaled_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("m", Value.int m)]
    obtain ⟨fs, hrev, hE⟩ := arr_reverse_each_enumr (ms := resMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) resMs_free (resMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [ReverseEachSpec.Code.«rev_scaled», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [hrev]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" st.heap.length)) =
        some (.ref "Enumerator" st.heap.length) := by
      simp [E0, Env.set]
    simp only [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" n0)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      vs = (xs.reverse.take i).map (fun x => .int (x * m))
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE (k := k) (a := n0) (h := H1) (W0 := fun _ => False)
      (n := ys.length) (R := seqR ys.reverse) (Q := fun _ _ => False)
      (P := fun s => RevEnumRecv s.heap n0 pa)
      (resMs_nodef _ (by simp)) (by obtain ⟨fs', hf, -, h2⟩ := hE; exact ValsOther.of_meth hf h2) (fun _ h => h.elim)
      (fun s hs => by
        obtain ⟨fs', hf, h1, h2⟩ := hE
        exact ⟨fs', by rw [hs]; exact fieldsGet_append_list hf _, h1, h2⟩)
      (by
        have := rev_enum_chunkStopsE (k := k) (a := n0) (W := fun j => False ∨ j = H1.length) (h := H1 ++ [.arr []])
          (c := c) (resMs_nodef _ (by simp)) (resMs_nodef _ (by simp)) (by simp; omega)
          (arrGet_append_list hH1a _) (by simpa [hyl] using hm) (by simpa [hyl] using hfuel)
        simpa using this)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t h => h)
      (fun i vs s o h => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hi vs s v ⟨ho, hfr, hvs⟩ _ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hxi : i < xs.reverse.length := by simpa [hyl] using hi
        have hyi : ys.reverse[i] = .int xs.reverse[i] := by simp [ys]
        have hfi : Fits c.mode (xs.reverse[i] * m) := hfit _ (List.mem_reverse.1 (List.getElem_mem hxi))
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs.reverse[i]] s.heap) = E1.set "x" (.int xs.reverse[i]) := by
          simp [yieldArgs_one, bindParams]
        have hlx : (E1.set "x" (.int xs.reverse[i])).lookup "x" = .int xs.reverse[i] := Env.lookup_set_self _ _ _
        have hlm : (E1.set "x" (.int xs.reverse[i])).lookup "m" = .int m := by
          simp [E1, E0, Env.set, Env.lookup, List.lookup]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfi]
        simp only [liftE, retToO, handleO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ?_⟩
        have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int xs.reverse[i])) = E1 := by
          simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
        refine ⟨ho, by simp only [hrv], ?_⟩
        rw [hvs, List.take_add_one, List.getElem?_eq_getElem hxi, List.map_append]
        rfl)
    rcases hcase with ⟨vs, rfl, he', hvl, hva, -, ho, hfr, hvs⟩ | ⟨_, _, _, _, hQ⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
      · simp [hH1l, n0]
      · have htk : xs.reverse.take xs.length = xs.reverse := List.take_of_length_le (by simp)
        rw [hvs, hyl, htk] at hva
        simpa [hH1l, n0] using hva
    · exact hQ.elim
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := ReverseEachSpec.«rev_scaled») rfl rfl hb, ho, ha'⟩

/-!
### ブロックつきの `Array#reverse_each`

`horner(ds, b)` は `n = 0` から `ds.reverse_each { |d| n = n * b + d }`。`reverse_each` は配列を書き換えないブロックに要素を後ろから
渡す（`arr_reverse_each_stopsE`）。`i` 回目のブロックは `ds` の後ろから `i + 1` 番目の数字を受け取り、`n` は後ろの `i` 個の数字を
上の桁から読んだ値から、後ろの `i + 1` 個を読んだ値に進む。
-/

/-- 下の桁から並べた数字 `ds` を `b` 進数として読んだ値（ホーナー法）。 -/
def hornerVal (b : Int) (ds : List Int) : Int := ds.foldr (fun d acc => d + acc * b) 0

theorem hornerVal_drop (b : Int) (ds : List Int) (j : Nat) (hj : j < ds.length) :
    hornerVal b (ds.drop j) = hornerVal b (ds.drop (j + 1)) * b + ds[j] := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [hornerVal, List.foldr_cons]
  exact Int.add_comm _ _

/-- **`horner` の仕様**: 整数の配列 `ds`（番地 `pa`）と整数 `b` について、`horner(ds, b)` は `hornerVal b ds` を返す。
出力とヒープは変えない（ヒープは末尾に足すだけ）。前提は、途中の値が整数のモードに収まること、要素の数が繰り返しの上限より
小さいこと（Spinel モードでは添字が Integer に収まること）。 -/
theorem horner_call (k pa : Nat) (ds : List Int) (b : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (ds.map .int))
    (hfuel : ds.length < c.fuel) (hm : c.mode = .cruby ∨ ds.length < 9223372036854775807)
    (hfit : ∀ j (hj : j < ds.length), Fits c.mode (hornerVal b (ds.drop (j + 1)) * b) ∧
      Fits c.mode (hornerVal b (ds.drop (j + 1)) * b + ds[j])) :
    ∃ st', table resMs (k + 6) "horner" [.ref "Array" pa, .int b] c st = (.ok (.int (hornerVal b ds)), st') ∧
      st'.out = st.out := by
  let ys : List Value := ds.map .int
  let L := ds.length
  have hyl : ys.length = L := by simp [ys, L]
  let T := table resMs (k + 5)
  have hb : ∃ S2, denote T ReverseEachSpec.«horner».body c
        { st with env := ["ds", "b"].zip [Value.ref "Array" pa, .int b] } =
        (.ok (.int (hornerVal b ds)), S2) ∧ S2.out = st.out := by
    rw [ReverseEachSpec.Code.«horner_eq»]
    let E0 : Env := [("ds", Value.ref "Array" pa), ("b", Value.int b)]
    let En : Int → Env := fun v => E0.set "n" (.int v)
    simp only [ReverseEachSpec.Code.«horner», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, assign_run, lit_run (fits_zero' c.mode), bindO_ok]
    have hds : (E0.set "n" (Value.int 0)).lookup "ds" = .ref "Array" pa := by
      simp [E0, Env.set, Env.lookup, List.lookup]
    simp only [show ([("ds", Value.ref "Array" pa), ("b", Value.int b)] : Env) = E0 from rfl, hds]
    rw [sendBlock_array_enum _ _ (by decide)]
    simp only [blockM]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧
      s.frames = En (hornerVal b (ds.drop (L - i))) :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := arr_reverse_each_stopsE (k := k + 2) (W := fun _ => False) (ms := resMs) (b := pa)
      (xs := ys) (c := { c with blk := some Y }) (h := st.heap)
      (resMs_nodef _ (by simp)) (by simp) ha (by simpa [hyl] using hm) (by simpa [hyl] using hfuel)
      Y { env := En 0, out := st.out, heap := st.heap, frames := En 0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => h)
      ⟨rfl, by simp [L, hornerVal]⟩
      (by
        intro i hi s v ⟨ho, hfr⟩ _ hR
        obtain ⟨hi', rfl⟩ := hR
        have hiL : i < L := by simpa [hyl] using hi
        have hj : L - 1 - i < ds.length := by omega
        have hyi : ys.reverse[i]'hi' = .int ds[L - 1 - i] := by
          simp [ys, List.getElem_reverse, L]
        obtain ⟨hf1, hf2⟩ := hfit (L - 1 - i) hj
        have hdrop : L - 1 - i + 1 = L - i := by omega
        rw [hdrop] at hf1 hf2
        have hval : hornerVal b (ds.drop (L - (i + 1))) = hornerVal b (ds.drop (L - i)) * b + ds[L - 1 - i] := by
          rw [show L - (i + 1) = L - 1 - i by omega, hornerVal_drop b ds _ hj, hdrop]
        simp only [J, hval]
        generalize hornerVal b (ds.drop (L - i)) = A at hfr hf1 hf2 ⊢
        left
        subst hY
        rw [hyi, yieldBlkO_cons hfr]
        have hbind : bindParams (En A) ["d"] (yieldArgs ["d"] [Value.int ds[L - 1 - i]] s.heap) =
            (En A).set "d" (.int ds[L - 1 - i]) := by
          simp [yieldArgs_one, bindParams]
        have hld : ((En A).set "d" (.int ds[L - 1 - i])).lookup "d" = .int ds[L - 1 - i] := Env.lookup_set_self _ _ _
        have hln : ((En A).set "d" (.int ds[L - 1 - i])).lookup "n" = .int A := by
          simp [En, E0, Env.set, Env.lookup, List.lookup]
        have hlb : ((En A).set "d" (.int ds[L - 1 - i])).lookup "b" = .int b := by
          simp [En, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hln, hlb]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hf1]
        simp only [liftE, bindO_ok, hld]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hf2]
        simp only [liftE, bindO_ok, assign_run, retToO, handleO]
        refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_⟩
        simp [restoreVars, En, E0, Env.set, List.filter, List.lookup])
    rcases hcase with ⟨v', rfl, -, -, ho, hfr⟩ | ⟨_, _, hQ⟩
    · have hcb := callBlockO_ok (st := ⟨En 0, st.out, st.heap, st.frames⟩)
        (inv := fun s => table resMs (k + 5) (blockName (methodKey "Array" "reverse_each")) [.ref "Array" pa]
          { c with blk := some Y } s) hrun hfr
      erw [hcb]
      simp only [bindO_ok]
      let S2 : St := { env := En (hornerVal b (List.drop (L - ys.length) ds)), out := s'.out, heap := s'.heap,
                       frames := st.frames }
      refine ⟨S2, ?_, ho⟩
      simp [S2, En, E0, Env.set, Env.lookup, hyl, L]
    · exact hQ.elim
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := ReverseEachSpec.«horner») rfl rfl hb, ho⟩

end SpinelSem.Specs.ReverseEachSpec
