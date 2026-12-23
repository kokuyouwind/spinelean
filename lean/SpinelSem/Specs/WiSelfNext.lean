import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WiSelfNext
import SpinelSem.WiSelfLemmas

/-!
# tests/programs/wi_self_next.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WiSelfNext.Code.<メソッド名>`）と、
それが評価器と一致すること（`WiSelfNext.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WiSelfNext.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WiSelfNext

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/wi_self_next.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WiSelfNext.program =
      { stdout := "[3, 8, 15]\n[20, 77]\n[]\n[[5, 1], [6, 2], [7, 3]]\n[3, 10, 21, 0]\n[0]\n[0]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- wi_self_next.rb のメソッド表。 -/
def wsnMs : Methods := [WiSelfNext.«scaled_next», WiSelfNext.«same_index», WiSelfNext.«next_gaps»]

theorem wsnMs_free : EnumrFree wsnMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem wsnMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#map&", "Enumerator#with_index&", "Enumerator#with_index"]) : NoDef wsnMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### `with_index` の Enumerator を、同じ Enumerator の `next` を呼ぶブロックで回す

`scaled_next(xs, o)` は `e = xs.each.with_index(o)` の `e.map { |x, i| x * e.next[1] }`。`map` は `e` の `%each_pack` から組
`[xs[i], o + i]` を受け取る（`arr_wi_chunkStopsE`。ブロックの中の `e.next` が `e` の位置を書き換えてよい）。`i` 回目のブロックでは
`e` の位置も `i` なので、`e.next` は `i` 番目の組（新しい配列）を返し（`wi_enum_src`・`enum_next_r`）、その `[1]` は `o + i`。
不変条件は「`e` の位置は `i`」。
-/

/-- `scaled_next` の `i` 番目の値: `xs[i] * (o + i)`。 -/
def scaledAt (xs : List Int) (o : Int) (i : Nat) : Value := .int (xs.getD i 0 * (o + i))

theorem arrGet_of_getElem? {H H' : Heap} {q : Nat} (h : H'[q]? = H[q]?) : arrGet H' q = arrGet H q := by
  simp only [arrGet, h]

theorem enumSt_set_ne {h : Heap} {a i q : Nat} {r m g : Value} (hE : EnumSt h a r m g i none) (hq : q ≠ a) (o : HeapObj) :
    EnumSt (h.set q o) a r m g i none := by
  obtain ⟨fs, hf, h1⟩ := hE
  refine ⟨fs, ?_, h1⟩
  simp only [fieldsGet, List.getElem?_set, hq, ite_false] at hf ⊢
  exact hf

/-- **`scaled_next` の仕様**: 整数の配列 `xs`（番地 `pa`）と整数 `o` について、`scaled_next(xs, o)` は `xs[i] * (o + i)` を並べた
新しい配列を返す（ブロックの中の `e.next[1]` が、`map` が渡すのと同じ添字 `o + i` を返す）。出力は変えない。前提は、要素の数が
繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）、添字と積が整数のモードに収まること。 -/
theorem scaled_next_call (k pa : Nat) (xs : List Int) (o : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (o + j))
    (hmul : ∀ j : Nat, j < xs.length → Fits c.mode (xs.getD j 0 * (o + j))) :
    ∃ st', table wsnMs (k + 6) "scaled_next" [.ref "Array" pa, .int o] c st =
      (.ok (.ref "Array" (st.heap.length + 2)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 2) = some ((List.range xs.length).map (scaledAt xs o)) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table wsnMs (k + 5)
  have hb : ∃ S2, denote T WiSelfNext.«scaled_next».body c
        { st with env := ["xs", "o"].zip [Value.ref "Array" pa, .int o] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 2) = some ((List.range xs.length).map (scaledAt xs o)) := by
    rw [WiSelfNext.Code.«scaled_next_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("o", Value.int o)]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := wsnMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) wsnMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := wsnMs) (k := k + 3) (b := n0) (off := o) (c := c)
      (st := { st with env := E0, heap := H1 }) wsnMs_free (wsnMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    have hwl : w = n0 + 1 := by simp [w, H1, n0]
    have hH2l : H2.length = n0 + 2 := by simp [H2, H1, n0]
    simp only [WiSelfNext.Code.«scaled_next», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
    simp only [bindO_ok]
    erw [hwi]
    simp only [bindO_ok, assign_run]
    have hEe : List.lookup "e" (E0.set "e" (Value.ref "Enumerator" H1.length)) = some (.ref "Enumerator" w) := by
      simp [E0, Env.set, w]
    rw [hEe]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let E1 : Env := E0.set "e" (Value.ref "Enumerator" w)
    let J : Nat → List Value → St → Prop := fun i vs s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      vs = (List.range i).map (scaledAt xs o) ∧ EnumSt s.heap w (.ref "Enumerator" n0) (.sym "with_index") (.int o) i none
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    obtain ⟨r, s', hrun, hcase⟩ := enumr_map_stopsE_two (k := k) (a := w) (h := H2) (W0 := fun j => j = w)
      (n := ys.length) (R := wiR (seqR ys) o (H2 ++ [HeapObj.arr []]).length) (Q := fun _ _ => False)
      (P := fun s => WiRecv s.heap w n0 o ∧ ArrEnumRecv s.heap n0 pa)
      (wsnMs_nodef _ (by simp)) hW0.obj.valsTwo (fun j hj => by rw [hj]; simp [w, H2])
      (fun s hs => by
        rw [hs]
        exact ⟨(hW0.append _).wiRecv, fsA, fieldsGet_append_list hfA2 _, hrA, hmA⟩)
      (arr_wi_chunkStopsE (k := k) (a := w) (b := n0) wsnMs_free (wsnMs_nodef _ (by simp))
        (by simp [H2, H1]; omega) (arrGet_append_list hH2a _) (by simpa [hyl] using hfuel)
        (fun j hj => hfit j (by simpa [hyl] using hj)))
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y (by subst hY; intro s p x0 x1 hp; exact yieldBlkO_split (by decide) hp) { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4.append t⟩)
      (fun i vs s q ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, enumSt_set_ne h4 (by simp [H2]; omega) q⟩)
      ⟨rfl, rfl, by simp, by simpa using hW0⟩
      (by
        intro i hi vs s v ⟨ho, hfr, hvs, hE⟩ hu _ hR
        obtain ⟨p, x, rfl, hpl, hpg, ⟨hi', rfl⟩⟩ := hR
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int (xs.getD i 0) := by simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi]
        have hsA : arrGet s.heap pa = some ys := hu.arrGet (by simp [H2, H1]; omega) hH2a
        have hsB : fieldsGet s.heap n0 = some fsA := hu.fieldsGet (by simp [H2, H1, n0]; omega) hfA2
        have hbase := arr_enum_srcR (c := c) wsnMs_free ⟨fsA, hsB, hrA, hmA, rfl⟩ hsA (by simpa [hyl] using hfuel)
        have hsrc := wi_enum_src wsnMs_free (wsnMs_nodef _ (by simp)) hE.obj hbase.1 hbase.2 (seqR_mono ys)
          (fun j hj => hfit j (by simpa [hyl] using hj))
        let S1 : St := { env := (E1.set "x" ys[i]).set "i" (.int (o + i)), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨v1, t, s1, hnext, hR1, he1, ho1, hf1, hE1, hlen1, hq1⟩ :=
          enum_next_r (k := k) (st := S1) wsnMs_free hE hsrc.1 hsrc.2 (by rw [hyl]; exact hxi) (by rw [hyl]; exact hm)
        obtain ⟨q, x1, rfl, hql, hqg, -⟩ := hR1
        have hqw : q ≠ w := by
          have hql' : s.heap.length ≤ q := hql
          have := fieldsGet_lt hE.choose_spec.1; omega
        have hqg1 : arrGet s1.heap q = some [x1, .int (o + i)] := by
          rw [arrGet_of_getElem? (hq1 q hqw), hqg]
        have hdn : dispatch T (.ref "Enumerator" w) "next" [] c S1 = (.ok (.ref "Array" q), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide) (ha := by simp [allocName])]
          simpa [methodKey] using hnext
        have hfi : Fits c.mode (xs.getD i 0 * (o + i)) := hmul i hxi
        have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        left
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E1 ["x", "i"] (yieldArgs ["x", "i"] [Value.ref "Array" p] s.heap) =
            (E1.set "x" ys[i]).set "i" (.int (o + i)) := by
          simp [yieldArgs, hpg, bindParams]
        have hlx : ((E1.set "x" ys[i]).set "i" (.int (o + i))).lookup "x" = ys[i] := by
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
        have hle : ((E1.set "x" ys[i]).set "i" (.int (o + i))).lookup "e" = .ref "Enumerator" w := by
          simp [E1, E0, Env.set, Env.lookup, List.lookup]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlx, hle]
        simp only [show ({ s with env := (E1.set "x" ys[i]).set "i" (.int (o + i)), frames := st.frames } : St) = S1 from rfl]
        rw [hdn]
        simp only [bindO_ok, lit_run h1]
        rw [dispatch_array, arr_index_run (st := s1) rfl hqg1]
        have hi1 : arrIndex [x1, Value.int (o + ↑i)] 1 = .int (o + i) := rfl
        simp only [hi1, bindO_ok, hyi]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul hfi]
        simp only [liftE, retToO, handleO]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · have hl1 : s1.heap.length = s.heap.length + t.length := by simpa [S1] using hlen1
          refine ⟨by show s.heap.length ≤ s1.heap.length; omega, fun j hj hjw => ?_⟩
          rw [hq1 j hjw]; simp [S1, List.getElem?_append_left hj]
        · have hrv : restoreVars E1 ["x", "i"] (((E1.set "x" ys[i]).set "i" (.int (o + i)))) = E1 := by
            simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1 he1; rw [he1, hrv, hf1], ?_, hE1⟩
          rw [hvs, List.range_succ, List.map_append]
          rfl)
    rcases hcase with ⟨vs, rfl, he', hvl, hva, -, ho, hfr, hvs, -⟩ | ⟨_, _, _, _, hQ⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
      · simp [hH2l, n0]
      · rw [hvs, hyl] at hva
        simpa [hH2l, n0] using hva
    · exact hQ.elim
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := WiSelfNext.«scaled_next») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.WiSelfNext
