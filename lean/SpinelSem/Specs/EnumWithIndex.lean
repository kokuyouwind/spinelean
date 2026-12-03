import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumWithIndex
import SpinelSem.WithIndexLemmas

/-!
# tests/programs/enum_with_index.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumWithIndex.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumWithIndex.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumWithIndex.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumWithIndex

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enum_with_index.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumWithIndex.program =
      { stdout := "17\n0\n1\n[0, 1, 2]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階55: `with_index` で重ねた Enumerator の `next`

`weighted_sum` は `xs.each.with_index(1)` の Enumerator を `next` で最後まで回し、組 `[x, i]` の積を足す。
配列の `each` の Enumerator が `PackSeqR` を満たすこと（`arr_enum_srcR`）、`with_index` で重ねた Enumerator も満たすこと
（`wi_enum_src`）、ヒープが伸びてよい形の `next` の一般の仕様（`enum_next_r`・`enum_next_end_r`）と、段階52 の `loop_stops` を組み合わせる。
-/

/-- enum_with_index.rb のメソッド表。 -/
def ewMs : Methods := [EnumWithIndex.«weighted_sum», EnumWithIndex.«char_positions»]

theorem ewMs_free : EnumrFree ewMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem ewMs_loop : NoDef ewMs "%loop&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem ewMs_wi : NoDef ewMs "Enumerator#with_index&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem ewMs_wi2 : NoDef ewMs "Enumerator#with_index" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- 先頭の `n` 個の「要素 × (添字 + 1)」の和。 -/
def wpart (xs : List Int) (n : Nat) : Int := ((List.range n).map (fun i : Nat => xs.getD i 0 * (1 + (i : Int)))).sum

/-- 「要素 × (添字 + 1)」の和。 -/
def wsum (xs : List Int) : Int := wpart xs xs.length

theorem wpart_succ (xs : List Int) (n : Nat) : wpart xs (n + 1) = wpart xs n + xs.getD n 0 * (1 + (n : Int)) := by
  simp [wpart, List.range_succ, List.sum_append]

theorem fieldsGet_of_getElem? {H H' : Heap} {q : Nat} (h : H'[q]? = H[q]?) : fieldsGet H' q = fieldsGet H q := by
  simp only [fieldsGet, h]

theorem arrGet_of_getElem? {H H' : Heap} {q : Nat} (h : H'[q]? = H[q]?) : arrGet H' q = arrGet H q := by
  simp only [arrGet, h]

theorem restoreVars_one_lookup (saved env : Env) {l x : String} (h : x ≠ l) :
    (restoreVars saved [l] env).lookup x = env.lookup x := by
  cases hl : List.lookup l saved <;> simp [restoreVars, hl, env_lookup_eq, lookup_filter_ite, lookup_set_ite, h]

/-- **`weighted_sum` の仕様**: どんな Integer の配列 `xs` でも、`xs.each.with_index(1)` の Enumerator を `next` で最後まで回して
`pair[0] * pair[1]` を足した結果は、`xs[0] * 1 + xs[1] * 2 + ...`（`wsum xs`）。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと（Spinel モードでは添字が Integer に収まること）と、途中の積と和が整数のモードに収まること。 -/
theorem weighted_sum_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775806)
    (hfit : ∀ n, n < xs.length → Fits c.mode (xs.getD n 0 * (1 + (n : Int))) ∧ Fits c.mode (wpart xs (n + 1))) :
    ∃ st', table ewMs (k + 6) "weighted_sum" [.ref "Array" pa] c st = (.ok (.int (wsum xs)), st') ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  let L := xs.length
  have hL : ys.length = L := by simp [ys, L]
  have hm' : c.mode = .cruby ∨ L < 9223372036854775807 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hfit1 : ∀ j : Nat, j ≤ L → Fits c.mode (1 + (j : Int)) := fun j hj =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  let T := table ewMs (k + 5)
  let S0 : St := { st with env := [("xs", .ref "Array" pa)] }
  obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := ewMs) (k := k + 3) (b := pa) (c := c) (st := S0) ewMs_free
  let n0 := st.heap.length
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := ewMs) (k := k + 3) (b := n0) (off := 1) (c := c)
    (st := { S0 with heap := H1 }) ewMs_free ewMs_wi2
  let w := H1.length
  have hdispE : ∀ f s, (f = "initialize") = False → (f = allocName) = False → dispatch T (.ref "Enumerator" w) f [] c s =
      table ewMs (k + 2 + 3) (methodKey "Enumerator" f) [.ref "Enumerator" w] c s := by
    intro f s hf ha; rw [dispatch_ref _ _ (by decide) (by decide) hf (ha := ha)]
  let BODY : RubyM Value := do
    let _ ← assign "pair" (← dispatch T (← var "e") "next" [])
    assign "t" (← binop .add (← var "t") (← binop .mul (← dispatch T (← var "pair") "[]" [← lit 0])
      (← dispatch T (← var "pair") "[]" [← lit 1])))
  let I : Nat → St → Prop := fun n s => n ≤ L ∧ s.out = st.out ∧ s.env.lookup "e" = .ref "Enumerator" w ∧
    s.env.lookup "t" = .int (wpart xs n) ∧ EnumSt s.heap w (.ref "Enumerator" n0) (.sym "with_index") (.int 1) n none ∧
    (∃ g, EnumObj s.heap n0 (.ref "Array" pa) (.sym "each") g) ∧ arrGet s.heap pa = some ys
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "t" = .int (wsum xs)
  have hstep : ∀ n s, I n s → s.frames = S0.frames →
      (∃ v s', BODY c s = (.ok v, s') ∧ s'.frames = S0.frames ∧ I (n + 1) { s' with env := restoreVars s.env ["pair"] s'.env }) ∨
      (∃ m r s', BODY c s = (.error (.exc "StopIteration" m r), s') ∧
        Q { s' with env := restoreVars s.env ["pair"] s'.env, frames := S0.frames }) := by
    intro n s ⟨hn, hso, hse, hst, hE, ⟨g, hO⟩, hpa⟩ hsf
    have hbase := arr_enum_srcR (c := c) ewMs_free hO hpa (by simpa [hL] using hfuel)
    have hsrc := wi_enum_src ewMs_free ewMs_wi hE.obj hbase.1 hbase.2 (seqR_mono ys) (fun j hj => by simpa using hfit1 j (by omega))
    have hwl : w < s.heap.length := fieldsGet_lt hE.choose_spec.1
    by_cases hlt : n < L
    · left
      obtain ⟨v, t, s1, hnext, hR, he1, ho1, hf1, hE1, hlen1, hq1⟩ :=
        enum_next_r (k := k) ewMs_free hE hsrc.1 hsrc.2 (by rw [hL]; exact hlt) (by rw [hL]; exact hm')
      obtain ⟨p, x, rfl, hpl, hpg, hi, rfl⟩ := hR
      have hpw : p ≠ w := by omega
      have hpg1 : arrGet s1.heap p = some [ys[n], .int (1 + n)] := by
        rw [arrGet_of_getElem? (hq1 p hpw), hpg]
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s = (.ok (.ref "Array" p), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; simpa [methodKey] using hnext
      have hyn : ys[n] = .int (xs.getD n 0) := by
        have hn' : n < xs.length := hlt
        simp [ys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn']
      have hmul := (hfit n hlt).1
      have hadd : Fits c.mode (wpart xs n + xs.getD n 0 * (1 + (n : Int))) := by rw [← wpart_succ]; exact (hfit n hlt).2
      have h0 : Fits c.mode 0 := fits_zero' _
      have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
      refine ⟨.int (wpart xs n + xs.getD n 0 * (1 + (n : Int))),
        { s1 with env := (s1.env.set "pair" (.ref "Array" p)).set "t" (.int (wpart xs n + xs.getD n 0 * (1 + (n : Int)))) },
        ?_, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext', assign_run]
        have hpr : (s1.env.set "pair" (Value.ref "Array" p)).lookup "pair" = .ref "Array" p := Env.lookup_set_self _ _ _
        have htt : (s1.env.set "pair" (Value.ref "Array" p)).lookup "t" = .int (wpart xs n) := by
          rw [Env.lookup_set_of_ne _ _ (by decide), he1, hst]
        simp only [lit_run h0, lit_run h1, bindO_ok, hpr, htt, var_run]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        simp only [bindO_ok, hpr]
        rw [dispatch_array, arr_index_run (st := { s1 with env := s1.env.set "pair" (.ref "Array" p) }) rfl hpg1]
        have hi0 : arrIndex [ys[n], Value.int (1 + ↑n)] 0 = .int (xs.getD n 0) := by rw [← hyn]; rfl
        have hi1 : arrIndex [ys[n], Value.int (1 + ↑n)] 1 = .int (1 + n) := rfl
        simp only [hi0, hi1, binop, binopO, evalBinOp_mul hmul, liftE, bindO_ok, evalBinOp_add hadd]
      · simp [hf1, hsf]
      · have hn0w : n0 ≠ w := by simp [w, H1, n0]
        have hpaw : pa ≠ w := by have := arrGet_lt ha; simp [w, H1, n0]; omega
        refine ⟨by omega, by simp [ho1, hso], ?_, ?_, by simpa using hE1, ⟨g, ?_⟩, ?_⟩
        · simp only [restoreVars_one_lookup _ _ (show "e" ≠ "pair" by decide)]
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), he1, hse]
        · simp only [restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), Env.lookup_set_self, wpart_succ]
        · obtain ⟨fs, hf, r1, r2, r3⟩ := hO.append t
          exact ⟨fs, by rw [fieldsGet_of_getElem? (hq1 n0 hn0w)]; exact hf, r1, r2, r3⟩
        · show arrGet s1.heap pa = some ys
          rw [arrGet_of_getElem? (hq1 pa hpaw)]; exact arrGet_append_list hpa t
    · right
      have hnl : n = L := by omega
      subst hnl
      obtain ⟨t, res, s1, hnext, he1, ho1, hf1, -, -, -, -⟩ :=
        enum_next_end_r (k := k) ewMs_free hE hsrc.1 hsrc.2 (by rw [hL]; exact Nat.le_refl _) (by rw [hL]; exact hm')
      have hnext' : dispatch T (.ref "Enumerator" w) "next" [] c s =
          (.error (.exc "StopIteration" "iteration reached an end" res), s1) := by
        rw [hdispE _ _ (by decide) (by simp [allocName])]; exact hnext
      refine ⟨"iteration reached an end", res, s1, ?_, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hse, hnext']
        rfl
      · refine ⟨by simp [ho1, hso], ?_⟩
        simp only [restoreVars_one_lookup _ _ (show "t" ≠ "pair" by decide), he1, hst]
        rfl
  have hz0 : Fits c.mode 0 := fits_zero' _
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  let H2 : Heap := H1 ++ [.fields fs2]
  let E1 : Env := [("xs", Value.ref "Array" pa)]
  let E2 : Env := Env.set (Env.set E1 "e" (Value.ref "Enumerator" w)) "t" (Value.int 0)
  let S2 : St := { env := E2, out := st.out, heap := H2, frames := st.frames }
  have hI0 : I 0 S2 := by
    obtain ⟨fs, hf, hr, hme, -⟩ := hA
    refine ⟨Nat.zero_le _, rfl, ?_, ?_, hW0, ⟨_, ⟨fs, fieldsGet_append_list hf _, hr, hme, rfl⟩⟩, ?_⟩
    · simp [S2, E2, Env.lookup_set_of_ne _ _ (show "e" ≠ "t" by decide), Env.lookup_set_self]
    · simp [S2, E2, Env.lookup_set_self, wpart]
    · exact arrGet_append_list (arrGet_append_list ha _) _
  obtain ⟨sF, hloop, hQo, hQt⟩ := loop_stops (ms := ewMs) (k := k + 4) (ls := ["pair"]) (body := BODY) (c := c)
    (st := S2) ewMs_loop I Q (fun n s hI => by have := hI.1; omega) hI0 hstep
  have hb : denote T EnumWithIndex.«weighted_sum».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.int (wsum xs)), sF) := by
    rw [EnumWithIndex.Code.«weighted_sum_eq»]
    have heach' : dispatch T (Value.ref "Array" pa) "each" [] c
        { env := E1, out := st.out, heap := st.heap, frames := st.frames } =
        (.ok (.ref "Enumerator" n0), { env := E1, out := st.out, heap := H1, frames := st.frames }) := heach
    have hwi' : dispatch T (Value.ref "Enumerator" n0) "with_index" [.int 1] c
        { env := E1, out := st.out, heap := H1, frames := st.frames } =
        (.ok (.ref "Enumerator" w), { env := E1, out := st.out, heap := H2, frames := st.frames }) := hwi
    have hz : (["xs"].zip [Value.ref "Array" pa]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [EnumWithIndex.Code.«weighted_sum», RubyM.bind_run, var_run, bindO_ok, assign_run]
    rw [hz, hx1, heach']
    simp only [bindO_ok, lit_run h1]
    rw [hwi']
    simp only [bindO_ok, lit_run hz0, assign_run]
    have hloop' : callBlockM T "%loop" [] (blockM [] ["pair"] BODY) c S2 = (.ok .nil, sF) := hloop
    rw [hloop']
    simp [hQt]
  exact ⟨_, table_call (m := EnumWithIndex.«weighted_sum») rfl rfl hb, by simp [hQo]⟩

end SpinelSem.Specs.EnumWithIndex
