import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EachWithIndexEnum
import SpinelSem.EwiEnumLemmas
import SpinelSem.FindIndexValLemmas
import SpinelSem.Specs.EnumWithIndex

/-!
# tests/programs/each_with_index_enum.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EachWithIndexEnum.Code.<メソッド名>`）と、
それが評価器と一致すること（`EachWithIndexEnum.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EachWithIndexEnum.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EachWithIndexEnum

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/each_with_index_enum.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EachWithIndexEnum.program =
      { stdout := "9\n0\n12\n[5, 7, 9, 11]\n[]\n1\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階59: ブロックなしの `each_with_index` の Enumerator の `next`

`idx_sum` は `xs.each_with_index` の Enumerator を `next` で最後まで回し、組 `[x, i]` の積を足す。
ブロックなしの `each_with_index` が Enumerator を作ること（`arr_each_with_index_enumr`）、その Enumerator が `PackSeqR` を満たすこと
（`arr_ewi_enum_src`）、ヒープが伸びてよい形の `next` の一般の仕様（段階55 の `enum_next_r`・`enum_next_end_r`）と、段階52 の `loop_stops` を
組み合わせる。
-/

/-- each_with_index_enum.rb のメソッド表。 -/
def ewiMs : Methods := [EachWithIndexEnum.«idx_sum», EachWithIndexEnum.«range_pairs», EachWithIndexEnum.«position»]

theorem ewiMs_free : EnumrFree ewiMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ewiMs_loop : NoDef ewiMs "%loop&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem ewiMs_ewi : NoDef ewiMs "Array#each_with_index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem ewiMs_fi : NoDef ewiMs "Array#find_index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- 先頭の `n` 個の「要素 × 添字」の和。 -/
def ipart (xs : List Int) (n : Nat) : Int := ((List.range n).map (fun i : Nat => xs.getD i 0 * (i : Int))).sum

/-- 「要素 × 添字」の和。 -/
def isum (xs : List Int) : Int := ipart xs xs.length

theorem ipart_succ (xs : List Int) (n : Nat) : ipart xs (n + 1) = ipart xs n + xs.getD n 0 * (n : Int) := by
  simp [ipart, List.range_succ, List.sum_append]

/-- **`idx_sum` の仕様**: どんな Integer の配列 `xs` でも、`xs.each_with_index` の Enumerator を `next` で最後まで回して
`pair[0] * pair[1]` を足した結果は、`xs[0] * 0 + xs[1] * 1 + ...`（`isum xs`）。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは位置が Integer に収まること）と、途中の積と和が整数のモードに収まること。 -/
theorem idx_sum_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hfit : ∀ n, n < xs.length → Fits c.mode (xs.getD n 0 * (n : Int)) ∧ Fits c.mode (ipart xs (n + 1))) :
    ∃ st', table ewiMs (k + 6) "idx_sum" [.ref "Array" pa] c st = (.ok (.int (isum xs)), st') ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  let L := xs.length
  have hL : ys.length = L := by simp [ys, L]
  let T := table ewiMs (k + 5)
  let S0 : St := { st with env := [("xs", .ref "Array" pa)] }
  obtain ⟨fs1, hewi, hW0⟩ := arr_each_with_index_enumr (ms := ewiMs) (k := k + 3) (b := pa) (c := c) (st := S0)
    ewiMs_free ewiMs_ewi
  let w := st.heap.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" w) f [] c s =
      table ewiMs (k + 2 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" w] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  let BODY : RubyM Value := do
    let _ ← assign "pair" (← dispatch T (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch T (← var "pair") "[]" [← lit 0])
      (← dispatch T (← var "pair") "[]" [← lit 1])))
  let I : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" w ∧
    s.env.lookup "t" = .int (ipart xs n) ∧ EnumSt s.heap w (.ref "Array" pa) (.sym "each_with_index") .nil n none ∧
    arrGet s.heap pa = some ys
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int (isum xs)
  have hstep : ∀ n s, I n s → s.frames = S0.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = S0.frames ∧ I (n + 1) { s' with env := restoreVars s.env ["pair"] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧
        Q { s' with env := restoreVars s.env ["pair"] s'.env, frames := S0.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE, hpa⟩ hsf
    have hsrc := arr_ewi_enum_src (c := c) ewiMs_free hE.obj hpa (by simpa [hL] using hfuel)
    have hwl : w < s.heap.length := fieldsGet_lt hE.choose_spec.1
    by_cases hlt : n < L
    · left
      obtain ⟨v, t, s1, hnext, hR, he1, ho1, hf1, hE1, hlen1, hq1⟩ :=
        enum_next_r (k := k + 2) ewiMs_free hE hsrc.1 hsrc.2 (by rw [hL]; exact hlt) (by rw [hL]; exact hm)
      obtain ⟨p, rfl, hpl, hi, hpg⟩ := hR
      have hpw : p ≠ w := by omega
      have hpg1 : arrGet s1.heap p = some [ys[n], .int n] := by
        rw [Specs.EnumWithIndex.arrGet_of_getElem? (hq1 p hpw), hpg]
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s = (.ok (.ref "Array" p), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      have hyn : ys[n] = .int (xs.getD n 0) := by
        have hn' : n < xs.length := hlt
        simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn']
      have hmul := (hfit n hlt).1
      have hadd : Fits c.mode (ipart xs n + xs.getD n 0 * (n : Int)) := by rw [← ipart_succ]; exact (hfit n hlt).2
      have h0 : Fits c.mode 0 := fits_zero' _
      have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
      refine ⟨.int (ipart xs n + xs.getD n 0 * (n : Int)),
        { s1 with env := (s1.env.set "pair" (.ref "Array" p)).set "t" (.int (ipart xs n + xs.getD n 0 * (n : Int))) },
        ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext', assign_run]
        have hpr : (s1.env.set "pair" (Value.ref "Array" p)).lookup "pair" = .ref "Array" p := Env.lookup_set_self _ _ _
        have htt : (s1.env.set "pair" (Value.ref "Array" p)).lookup "t" = .int (ipart xs n) := by
          rw [Env.lookup_set_of_ne _ _ (by decide), he1, hst]
        simp only [lit_run h0, lit_run h1, bindO_ok, hpr, htt, var_run]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        simp only [bindO_ok, hpr]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        have hi0 : arrIndex [ys[n], Value.int (n : Int)] 0 = .int (xs.getD n 0) := by rw [← hyn]; rfl
        have hi1 : arrIndex [ys[n], Value.int (n : Int)] 1 = .int n := rfl
        simp only [hi0, hi1, binop, binopO, evalBinOp_mul hmul, liftE, bindO_ok, evalBinOp_add hadd]
      · simp [hf1, hsf]
      · have hpaw : pa ≠ w := by have := arrGet_lt ha; simp [w]; omega
        refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ?_⟩
        · simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "e" ≠ "pair" by decide)]
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), he1, hse]
        · simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), Env.lookup_set_self, ipart_succ]
        · show arrGet s1.heap pa = some ys
          rw [Specs.EnumWithIndex.arrGet_of_getElem? (hq1 pa hpaw)]; exact arrGet_append_list hpa t
    · right
      have hnl : n = L := by omega
      subst hnl
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ :=
        enum_next_end_r (k := k + 2) ewiMs_free hE hsrc.1 hsrc.2 (by rw [hL]; exact Nat.le_refl _) (by rw [hL]; exact hm)
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      refine ⟨"iteration reached an end", res, s1, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · refine ⟨by simp [ho1, hso], ?_⟩
        simp only [Specs.EnumWithIndex.restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), he1, hst]
        rfl
  have hz0 : Fits c.mode 0 := fits_zero' _
  let H1 : Heap := st.heap ++ [.fields fs1]
  let E1 : Env := [("xs", Value.ref "Array" pa)]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" w)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H1, frames := st.frames }
  have hI0 : I 0 S2 := by
    refine ⟨Nat.zero_le _, rfl, ?_, ?_, hW0, ?_⟩
    · simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), Env.lookup_set_self]
    · simp [S2, E2, Env.lookup_set_self, ipart]
    · exact arrGet_append_list ha _
  obtain ⟨sF, hloop, hQo, hQt⟩ := loop_stops (ms := ewiMs) (k := k + 4) (ls := ["pair"]) (body := BODY) (c := c)
    (st := S2) ewiMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EachWithIndexEnum.«idx_sum».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.int (isum xs)), sF) := by
    rw [EachWithIndexEnum.Code.«idx_sum_eq»]
    have hewi' : dispatch T (Value.ref "Array" pa) "each_with_index" [] c
        { env := E1, out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" w), { env := E1, out := st.out, heap := H1, frames := st.frames }) := hewi
    have hz : (["xs"].zip [Value.ref "Array" pa]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [EachWithIndexEnum.Code.«idx_sum», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hx1, hewi']
    simp only [bindO_ok, lit_run hz0, assign_run]
    have hloop' : callBlockM T "%loop" [] (blockM [] ["pair"] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQt]
  exact ⟨_, table_call (m := EachWithIndexEnum.«idx_sum») rfl rfl hb, by simp [hQo]⟩


/-!
### 段階59: 値を渡す `find_index(obj)`

`position(xs, n)` は `xs.find_index(n)`。組み込みの Array の `find_index(obj)` の一般の仕様（`arr_find_index_int_call`）から、
どんな Integer の配列でも、`n` と等しい最初の要素の添字（なければ nil）を返し、状態を変えないことが出る。
-/

/-- **`position` の仕様**: Integer の配列 `xs` と Integer `n` について、`position(xs, n)` は `n` と等しい最初の要素の添字（なければ nil）を
返す。出力とヒープは変えない。 -/
theorem position_call (k pa : Nat) (xs : List Int) (n : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table ewiMs (k + 4) "position" [.ref "Array" pa, .int n] c st =
      (.ok (idxVal (xs.findIdx? (fun x => decide (x = n)))), st') ∧ st'.out = st.out ∧ st'.heap = st.heap := by
  have hfi := arr_find_index_int_call (ms := ewiMs) (k := k + 1) (n := n) (c := c)
    (st := { st with env := [("xs", .ref "Array" pa), ("n", .int n)] }) ewiMs_fi ha hfuel hm
  have hfb : enumFallback "Array" "find_index" false = true := by decide
  have hb : denote (table ewiMs (k + 3)) EachWithIndexEnum.«position».body c
      { st with env := ["xs", "n"].zip [Value.ref "Array" pa, .int n] } =
      (.ok (idxVal (xs.findIdx? (fun x => decide (x = n)))), { st with env := [("xs", .ref "Array" pa), ("n", .int n)] }) := by
    rw [EachWithIndexEnum.Code.«position_eq»]
    simp only [EachWithIndexEnum.Code.«position», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, List.lookup, methodKey]
    simpa [methodKey] using hfi
  exact ⟨_, table_call (m := EachWithIndexEnum.«position») rfl rfl hb, rfl, rfl⟩

end SpinelSem.Specs.EachWithIndexEnum
