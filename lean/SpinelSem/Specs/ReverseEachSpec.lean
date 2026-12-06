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
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem resMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#%each_pack&", "Array#reverse_each&", "Array#reverse_each"]) :
    NoDef resMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 段階115: ブロックなしの `reverse_each` の Enumerator の `map`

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
      (resMs_nodef _ (by simp)) (fun _ h => h.elim)
      (fun s hs => by
        obtain ⟨fs', hf, h1, h2⟩ := hE
        exact ⟨fs', by rw [hs]; exact fieldsGet_append_list hf _, h1, h2⟩)
      (by
        have := rev_enum_chunkStopsE (k := k) (a := n0) (W := fun j => False ∨ j = H1.length) (h := H1 ++ [.arr []])
          (c := c) (resMs_nodef _ (by simp)) (resMs_nodef _ (by simp [blockName])) (by simp; omega)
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

end SpinelSem.Specs.ReverseEachSpec
