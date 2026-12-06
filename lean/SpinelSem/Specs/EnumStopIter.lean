import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumStopIter
import SpinelSem.EnumStopIterLemmas
import SpinelSem.Specs.EnumSelfNext

/-!
# tests/programs/enum_stop_iter.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumStopIter.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumStopIter.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumStopIter.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumStopIter

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_stop_iter.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumStopIter.program =
      { stdout := "[3, 5, 7, 9]\n[]\n[]\n[2, 4, 6]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumSelfNext (dbl arrEnumAt_append arrEnumAt_set_ne)

/-- enum_stop_iter.rb のメソッド表。 -/
def esiMs : Methods := [EnumStopIter.«pair_diffs», EnumStopIter.«twice_map»]

theorem esiMs_free : EnumrFree esiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem esiMs_nodef (f : String) (hf : f ∈ ["Enumerator#map&", "Enumerator#each&"]) : NoDef esiMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 段階109: Enumerator 自身を書き換えるブロックを渡す `map`

`twice_map(xs)` は `e = xs.each` の `e.map { |x| x + e.next }`。ブロックの中の `e.next` は Enumerator `e` の位置を書き換えるが、
`map` は覚えた配列を最初に読むだけなので、配列の要素を順に渡し続ける（`enumr_arr_map_mut`。ブロックが書き換えてよい番地に
Enumerator の番地を入れられる）。`i` 回目のブロックでは `next` の位置も `i` なので、`e.next` は `xs[i]` を返す（`arr_enum_next`）。
不変条件は「Enumerator の位置は `i`、集めた値は前から `i` 個の 2 倍」。
-/

/-- **`twice_map` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`twice_map(xs)` は `xs` の各要素の 2 倍を並べた新しい配列を
返す（ブロックの中の `e.next` が、`map` が渡すのと同じ要素を返す）。出力は変えない。前提は、2 倍が整数のモードに収まること、
要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem twice_map_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ x ∈ xs, Fits c.mode (x + x)) :
    ∃ st', table esiMs (k + 6) "twice_map" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (xs.map dbl) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table esiMs (k + 5)
  have hb : ∃ S2, denote T EnumStopIter.«twice_map».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (xs.map dbl) := by
    rw [EnumStopIter.Code.«twice_map_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := esiMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) esiMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs]
    simp only [EnumStopIter.Code.«twice_map», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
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
      ArrEnumAt s.heap n0 pa i ∧ vs = (xs.take i).map dbl
    have hH1a : arrGet H1 pa = some ys := arrGet_append_list ha _
    obtain ⟨fs', hf, hrecv, hmeth, hpos⟩ := hE
    have hE1 : ArrEnumAt H1 n0 pa 0 := ⟨fs', hf, hrecv, hmeth, hpos⟩
    have hH1l : H1.length = n0 + 1 := by simp [H1, n0]
    obtain ⟨vs, s', hrun, -, hvl, hva, -, ho, hfr, -, hvs⟩ := enumr_arr_map_mut (k := k) (a := n0) (W0 := (· = n0))
      esiMs_free (esiMs_nodef _ (by simp)) (fun j hj => by omega) (by omega) hE1.recv hH1a (by simpa [hyl] using hfuel)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J rfl
      (fun i vs s e h => h)
      (fun i vs s t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_append h3 t, h4⟩)
      (fun i vs s o ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, arrEnumAt_set_ne h3 (by omega) o, h4⟩)
      ⟨rfl, rfl, hE1, by simp⟩
      (by
        intro i hi vs s ⟨ho, hfr, hE, hvs⟩ hu hl
        have hxi : i < xs.length := by simpa [hyl] using hi
        have hyi : ys[i] = .int xs[i] := by simp [ys]
        have hA : arrGet s.heap pa = some ys := hu.arrGet (by omega) hH1a
        let S1 : St := { env := E1.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1', hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) esiMs_free hE hA hi
          (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        rw [hyi] at hnext
        have hfi : Fits c.mode (xs[i] + xs[i]) := hfit _ (List.getElem_mem hxi)
        subst hY
        rw [yieldBlkO_cons hfr]
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i]), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        have hlx : (E1.set "x" (.int xs[i])).lookup "x" = .int xs[i] := Env.lookup_set_self _ _ _
        have hle : (E1.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [E1, E0, Env.set, Env.lookup]
        have hs1e : s1.env = E1.set "x" (.int xs[i]) := he1
        have hbind : bindParams E1 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E1.set "x" (.int xs[i]) := by
          simp [yieldArgs_one, bindParams]
        simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
        simp only [show ({ s with env := E1.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
        simp only [S1, hlx, hle, hdn, bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfi]
        simp only [liftE, hs1e, retToO, handleO]
        refine ⟨_, _, rfl, rfl, ?_, ?_⟩
        · exact ⟨Nat.le_of_eq hl1.symm, fun j _ hW => hq1 j hW⟩
        · have hrv : restoreVars E1 ["x"] (E1.set "x" (Value.int xs[i])) = E1 := by
            simp [restoreVars, E1, E0, Env.set, List.filter, List.lookup]
          refine ⟨by simp [S1] at ho1; rw [ho1, ho], by simp [S1] at hf1; rw [hrv, hf1], hE1', ?_⟩
          rw [hvs, List.take_add_one, List.getElem?_eq_getElem hxi, List.map_append]
          rfl)
    have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
    erw [hcb]
    refine ⟨{ s' with env := E1, frames := st.frames }, ?_, ho, ?_⟩
    · simp [hH1l, n0]
    · rw [hvs, hyl, List.take_length] at hva
      simpa [hH1l, n0] using hva
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumStopIter.«twice_map») rfl rfl hb, ho, ha'⟩

/-!
### 段階109: `each` の中の `next` が起こす StopIteration

`pair_diffs(xs)` は `e = xs.each` で先に1つ `next` してから、`e.each { |x| r << e.next - x }` を `rescue StopIteration` で囲む。
`i` 回目のブロックでは `next` の位置は `i + 1` なので、`e.next` は `xs[i + 1]` を返す（`arr_enum_next`）。最後の回（`i + 1` が長さ）
では `e.next` が StopIteration を起こし（`arr_enum_next_end`）、ブロックがその例外で抜けると `each` も同じ例外で終わる
（`arr_enum_chunkStopsE`）。`rescue` がそれを捕まえて `r` を返す。空の配列では最初の `next` が StopIteration を起こす。
-/

/-- 整数の列のとなりどうしの差 `xs[j + 1] - xs[j]`（`j < i`）。 -/
def diffsL (xs : List Int) (i : Nat) : List Value :=
  (List.range i).map (fun j => .int (xs.getD (j + 1) 0 - xs.getD j 0))

theorem diffsL_succ (xs : List Int) (i : Nat) (hi : i + 1 < xs.length) :
    diffsL xs (i + 1) = diffsL xs i ++ [.int (xs[i + 1] - xs[i])] := by
  simp [diffsL, List.range_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)]

/-- **`pair_diffs` の仕様**: 整数の配列 `xs`（番地 `pa`）について、`pair_diffs(xs)` はとなりどうしの差 `xs[j + 1] - xs[j]` を並べた
新しい配列を返す（ブロックの最後の回の `e.next` が StopIteration を起こし、`rescue` が捕まえる）。出力は変えない。前提は、差が
整数のモードに収まること、要素の数が繰り返しの上限より小さいこと（Spinel モードでは位置が Integer に収まること）。 -/
theorem pair_diffs_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap pa = some (xs.map .int))
    (hfuel : xs.length < c.fuel) (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ i (h : i + 1 < xs.length), Fits c.mode (xs[i + 1] - xs[i])) :
    ∃ st', table esiMs (k + 6) "pair_diffs" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (diffsL xs (xs.length - 1)) := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hpa : pa < st.heap.length := arrGet_lt ha
  let T := table esiMs (k + 5)
  have hb : ∃ S2, denote T EnumStopIter.«pair_diffs».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (diffsL xs (xs.length - 1)) := by
    rw [EnumStopIter.Code.«pair_diffs_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    obtain ⟨fs, heach, hE⟩ := arr_each_enumr (ms := esiMs) (k := k + 3) (b := pa) (c := c)
      (st := { st with env := E0 }) esiMs_free
    let n0 := st.heap.length
    let H2 : Heap := st.heap ++ [.fields fs, .arr []]
    simp only [EnumStopIter.Code.«pair_diffs», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    erw [heach]
    simp only [bindO_ok, assign_run, arrLit, allocO]
    let E2 : Env := (E0.set "e" (Value.ref "Enumerator" n0)).set "r" (Value.ref "Array" (n0 + 1))
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list ha _
    have hH2r : arrGet H2 (n0 + 1) = some [] := by simp [H2, arrGet, n0]
    have hE0 : ArrEnumAt H2 n0 pa 0 := by simpa [H2] using arrEnumAt_append hE [.arr []]
    have hle : E2.lookup "e" = .ref "Enumerator" n0 := by simp [E2, E0, Env.set, Env.lookup, List.lookup]
    have hlr : E2.lookup "r" = .ref "Array" (n0 + 1) := by simp [E2, E0, Env.set, Env.lookup]
    -- 本体（rescue の中）は StopIteration で止まり、そのとき r はとなりどうしの差の配列
    have hB : ∃ sE, (do
        let _ ← dispatch T (← var "e") "next" []
        sendBlock T (← var "e") "each" [] (blockM ["x"] ["x"] (do
          dispatch T (← var "r") "<<" [← binop .sub (← dispatch T (← var "e") "next" []) (← var "x")]
        )) : RubyM Value) c { env := E2, out := st.out, heap := H2, frames := st.frames } =
          (.error (.exc "StopIteration" "iteration reached an end" (.ref "Array" pa)), sE) ∧
        sE.env = E2 ∧ sE.out = st.out ∧ arrGet sE.heap (n0 + 1) = some (diffsL xs (xs.length - 1)) := by
      simp only [RubyM.bind_run, var_run, hle, bindO_ok]
      let S0 : St := { env := E2, out := st.out, heap := H2, frames := st.frames }
      rcases Nat.eq_zero_or_pos xs.length with hn | hn
      · -- 空の配列: 最初の next が StopIteration
        obtain ⟨s1, hnext, he1, ho1, -, -, hq1⟩ := arr_enum_next_end (k := k + 2) (c := c) (st := S0) esiMs_free hE0 hH2a
          (by omega) (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S0 =
            (.error (.exc "StopIteration" "iteration reached an end" (.ref "Array" pa)), s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        rw [hdn]
        refine ⟨s1, rfl, he1, ho1, ?_⟩
        simp only [arrGet, hq1 (n0 + 1) (by omega)]
        simp [hn, diffsL]; exact hH2r
      · -- 空でない配列: 最初の next は xs[0]、each の最後の回の next が StopIteration
        obtain ⟨s1, hnext, he1, ho1, hf1, hE1, hl1, hq1⟩ := arr_enum_next (k := k + 2) (c := c) (st := S0) esiMs_free hE0 hH2a
          (by simpa [hyl] using hn) (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
        have hdn : dispatch T (.ref "Enumerator" n0) "next" [] c S0 = (.ok ys[0], s1) := by
          rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext
        rw [hdn]
        obtain ⟨E1', o1, H1', F1⟩ := s1
        simp only at he1 ho1 hf1
        subst he1 ho1 hf1
        simp only [bindO_ok, S0, hle]
        rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
        simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "each") = "Enumerator#each" from rfl]
        generalize hY : yieldBlkO _ _ _ = Y
        have hA1 : arrGet H1' pa = some ys := by simp only [arrGet, hq1 pa (by omega)]; exact hH2a
        have hr1 : arrGet H1' (n0 + 1) = some [] := by simp only [arrGet, hq1 (n0 + 1) (by omega)]; exact hH2r
        let W : Nat → Prop := fun j => j = n0 ∨ j = n0 + 1
        let J : Nat → St → Prop := fun i s => i < xs.length ∧ s.out = st.out ∧ s.frames = E2 :: st.frames ∧
          ArrEnumAt s.heap n0 pa (i + 1) ∧ arrGet s.heap (n0 + 1) = some (diffsL xs i)
        let Q : Error → St → Prop := fun e s => e = .exc "StopIteration" "iteration reached an end" (.ref "Array" pa) ∧
          s.out = st.out ∧ s.frames = E2 :: st.frames ∧ arrGet s.heap (n0 + 1) = some (diffsL xs (xs.length - 1))
        obtain ⟨r, s', hrun, hcase⟩ := arr_enum_chunkStopsE (g := "Enumerator#each") (W := W) (ms := esiMs) (k := k + 3)
          (a := n0) (.inr rfl) (esiMs_nodef _ (by simp [blockName])) (by simp [W]; omega) hA1 (by simpa [hyl] using hfuel)
          Y { env := E2, out := st.out, heap := H1', frames := E2 :: st.frames } J Q hE1.recv (HeapUpd.refl _ _)
          (fun i s e h => h)
          ⟨hn, rfl, rfl, hE1, by simpa [diffsL] using hr1⟩
          (by
            intro i hi s v ⟨hin, ho, hfr, hE, hr⟩ hu hR
            obtain ⟨-, rfl⟩ := hR
            have hxi : i < xs.length := hin
            have hyi : ys[i] = .int xs[i] := by simp [ys]
            have hA : arrGet s.heap pa = some ys := hu.arrGet (by simp [W]; omega) hA1
            let S1 : St := { env := E2.set "x" (.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }
            have hlx : (E2.set "x" (.int xs[i])).lookup "x" = .int xs[i] := Env.lookup_set_self _ _ _
            have hlr' : (E2.set "x" (.int xs[i])).lookup "r" = .ref "Array" (n0 + 1) := by
              rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
            have hle' : (E2.set "x" (.int xs[i])).lookup "e" = .ref "Enumerator" n0 := by
              rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hle
            have hbind : bindParams E2 ["x"] (yieldArgs ["x"] [Value.int xs[i]] s.heap) = E2.set "x" (.int xs[i]) := by
              simp [yieldArgs_one, bindParams]
            have hrv : restoreVars E2 ["x"] (E2.set "x" (Value.int xs[i])) = E2 := by
              simp [restoreVars, E2, E0, Env.set, List.filter, List.lookup]
            subst hY
            rw [yieldBlkO_cons hfr]
            simp only [hyi, hbind, RubyM.bind_run, var_run, bindO_ok]
            simp only [show ({ s with env := E2.set "x" (.int xs[i]), frames := st.frames } : St) = S1 from rfl]
            rcases Nat.lt_or_ge (i + 1) xs.length with hi1 | hi1
            · -- まだ次がある: next は xs[i + 1]
              left
              obtain ⟨s2, hnext2, he2, ho2, hf2, hE2, hl2, hq2⟩ := arr_enum_next (k := k + 2) (c := c) (st := S1) esiMs_free hE hA
                (by simpa [hyl] using hi1) (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
              have hyi1 : ys[i + 1]'(by simpa [hyl] using hi1) = .int xs[i + 1] := by simp [ys]
              rw [hyi1] at hnext2
              have hdn2 : dispatch T (.ref "Enumerator" n0) "next" [] c S1 = (.ok (.int xs[i + 1]), s2) := by
                rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext2
              have hs2e : s2.env = E2.set "x" (.int xs[i]) := he2
              have hr2 : arrGet s2.heap (n0 + 1) = some (diffsL xs i) := by
                simp only [arrGet, hq2 (n0 + 1) (by omega)]; exact hr
              have hql : n0 + 1 < s2.heap.length := arrGet_lt hr2
              have hpush : dispatch T (.ref "Array" (n0 + 1)) "<<" [.int (xs[i + 1] - xs[i])] c s2 =
                  (.ok (.ref "Array" (n0 + 1)),
                    { s2 with heap := s2.heap.set (n0 + 1) (.arr (diffsL xs i ++ [.int (xs[i + 1] - xs[i])])) }) := by
                rw [dispatch_array]; simp [arraySendO, hr2, St.setHeap]
              simp only [S1, hlr', hle', hdn2, bindO_ok, hs2e, hlx]
              rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_sub (hfit i hi1)]
              simp only [liftE, bindO_ok, hpush, hs2e, retToO, handleO]
              refine ⟨_, _, rfl, rfl, ?_, ?_⟩
              · have hu2 : HeapUpd W s.heap s2.heap :=
                  ⟨Nat.le_of_eq hl2.symm, fun j _ hW => hq2 j (fun h => hW (.inl h))⟩
                exact hu2.trans (HeapUpd.set (.inr rfl) _)
              · refine ⟨hi1, by simp [S1] at ho2; rw [ho2, ho], by simp [S1] at hf2; rw [hrv, hf2],
                  arrEnumAt_set_ne hE2 (by omega) _, ?_⟩
                rw [arrGet_set_self hql, diffsL_succ xs i hi1]
            · -- 最後の回: next が StopIteration
              right; right
              have hlast : i + 1 = xs.length := by omega
              obtain ⟨s2, hnext2, he2, ho2, hf2, -, hq2⟩ := arr_enum_next_end (k := k + 2) (c := c) (st := S1) esiMs_free hE hA
                (by simpa [hyl] using hi1) (by simpa [hyl] using hfuel) (by simpa [hyl] using hm)
              have hdn2 : dispatch T (.ref "Enumerator" n0) "next" [] c S1 =
                  (.error (.exc "StopIteration" "iteration reached an end" (.ref "Array" pa)), s2) := by
                rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]; exact hnext2
              simp only [S1, hlr', hle', hdn2, bindO_error, excO_error, excFix_exc, retToO, handleO]
              refine ⟨_, _, _, _, rfl, fun E => ⟨rfl, ?_, ?_, ?_⟩⟩
              · simp [S1] at ho2; simp [ho2, ho]
              · simp [S1] at he2 hf2; simp [he2, hf2, hrv]
              · have : xs.length - 1 = i := by omega
                rw [this]
                simp only [arrGet, hq2 (n0 + 1) (by omega)]; exact hr)
        rcases hcase with ⟨v', rfl, -, -, hJn⟩ | ⟨e, rfl, rfl, ho, hfr, hr⟩
        · exact absurd hJn.1 (by simp [hyl])
        · have hcb := callBlockO_exc (st := ⟨E2, st.out, H1', st.frames⟩) hrun
          erw [hcb]
          refine ⟨_, rfl, ?_, ho, hr⟩
          simp [popFrameSt, hfr]
    obtain ⟨sE, hBody, heE, hoE, hrE⟩ := hB
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append]
    erw [rescueM_caught hBody (stopIter_catches _) (by simp)]
    simp only [pickM]
    refine ⟨sE, ?_, hoE, hrE⟩
    change bindO (Except.ok Value.nil, sE) _ = _
    simp only [bindO_ok, heE]
    simp [E2, E0, Env.set, n0]
  obtain ⟨S2, hb, ho, ha'⟩ := hb
  exact ⟨_, table_call (m := EnumStopIter.«pair_diffs») rfl rfl hb, ho, ha'⟩

end SpinelSem.Specs.EnumStopIter
