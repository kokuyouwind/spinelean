import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumrAllNoneBreak
import SpinelSem.Specs.EnumrTwoApply
import SpinelSem.Specs.HashEwoAnyBreak

/-!
# tests/programs/enumr_all_none_break.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumrAllNoneBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumrAllNoneBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumrAllNoneBreak.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumrAllNoneBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumr_all_none_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumrAllNoneBreak.program =
      { stdout := "true\nfalse\n1\ntrue\ntrue\nfalse\nnil\ntrue\nfalse\n4\nnil\ntrue\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrTwoApply (wiR_seq_get)
open SpinelSem.Specs.HashEwoTwo (intPairs hashEwoR_get)
open SpinelSem.Specs.HashEwoPredRaise (stopQ find?_of_take)

/-- enumr_all_none_break.rb のメソッド表。 -/
def eanMs : Methods := [EnumrAllNoneBreak.«ewi_all_below», EnumrAllNoneBreak.«wi_none_fixed»,
  EnumrAllNoneBreak.«ewo_none_break_add»]

theorem eanMs_free : EnumrFree eanMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem eanMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Array#each_with_index", "Enumerator#with_index",
      "Enumerator#with_index&", "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef eanMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 位置 `0, 1, …, S - 1` を順に見て、最初に `p` が真になる位置 `j` があれば `vs j`、なければ `vn`。
`all?`・`none?` を利用者の `break` で抜ける仕様の値を書くのに使う。 -/
def firstStopVal (S : Nat) (p : Nat → Bool) (vn : Value) (vs : Nat → Value) : Value :=
  match (List.range S).find? p with
  | none => vn
  | some j => vs j

theorem firstStopVal_of_none {S : Nat} {p : Nat → Bool} {vn : Value} {vs : Nat → Value} (h : ∀ j < S, p j = false) :
    firstStopVal S p vn vs = vn := by
  have : (List.range S).find? p = none := List.find?_range_eq_none.2 (fun j hj => by simp [h j hj])
  simp [firstStopVal, this]

theorem firstStopVal_of_some {S : Nat} {p : Nat → Bool} {vn : Value} {vs : Nat → Value} {i : Nat} (hi : i < S)
    (hpre : ∀ j < i, p j = false) (hs : p i = true) : firstStopVal S p vn vs = vs i := by
  have : (List.range S).find? p = some i :=
    List.find?_range_eq_some.2 ⟨hs, List.mem_range.2 hi, fun j hj => by simp [hpre j hj]⟩
  simp [firstStopVal, this]

/-- ブロックが `break v if brk; hit` の形の `find_index` の値: 先頭から見て `brk` か `hit` が真になる最初の位置 `j` がなければ nil、
`brk j` が真なら `bv j`（`break` に渡した値。既定は `break nil` の nil）、そうでなければ位置 `j`（`find_index` は番号ではなく
0 から数えた位置を返す）。 -/
def breakIdxVal (S : Nat) (brk hit : Nat → Bool) (bv : Nat → Value := fun _ => .nil) : Value :=
  firstStopVal S (fun j => brk j || hit j) .nil (fun j => if brk j then bv j else .int j)

theorem breakIdxVal_none {S : Nat} {brk hit : Nat → Bool} {bv : Nat → Value} (h : ∀ j < S, (brk j || hit j) = false) :
    breakIdxVal S brk hit bv = .nil :=
  firstStopVal_of_none h

theorem breakIdxVal_hit {S i : Nat} {brk hit : Nat → Bool} {bv : Nat → Value} (hi : i < S)
    (hpre : ∀ j < i, (brk j || hit j) = false) (hb : brk i = false) (hh : hit i = true) :
    breakIdxVal S brk hit bv = .int i := by
  rw [breakIdxVal, firstStopVal_of_some hi hpre (by simp [hh])]
  simp [hb]

theorem breakIdxVal_brk {S i : Nat} {brk hit : Nat → Bool} {bv : Nat → Value} (hi : i < S)
    (hpre : ∀ j < i, (brk j || hit j) = false) (hb : brk i = true) : breakIdxVal S brk hit bv = bv i := by
  rw [breakIdxVal, firstStopVal_of_some hi hpre (by simp [hb])]
  simp [hb]

/-- ブロックが `break v if brk; …` の形の `all?`・`any?`・`none?` の値: 先頭から見て `brk` か `hit`（`all?` ならブロックが偽になる、
`any?`・`none?` なら真になる位置）が真になる最初の位置 `j` がなければ `dflt`（`all?`・`none?` は true、`any?` は false）、`brk j` が
真なら `bv j`（`break` に渡した値）、そうでなければ `!dflt`。 -/
def breakPredVal (S : Nat) (brk hit : Nat → Bool) (dflt : Bool) (bv : Nat → Value) : Value :=
  firstStopVal S (fun j => brk j || hit j) (.bool dflt) (fun j => if brk j then bv j else .bool !dflt)

theorem breakPredVal_none {S : Nat} {brk hit : Nat → Bool} {dflt : Bool} {bv : Nat → Value}
    (h : ∀ j < S, (brk j || hit j) = false) : breakPredVal S brk hit dflt bv = .bool dflt :=
  firstStopVal_of_none h

theorem breakPredVal_hit {S i : Nat} {brk hit : Nat → Bool} {dflt : Bool} {bv : Nat → Value} (hi : i < S)
    (hpre : ∀ j < i, (brk j || hit j) = false) (hb : brk i = false) (hh : hit i = true) :
    breakPredVal S brk hit dflt bv = .bool !dflt := by
  rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [hh])]
  simp [hb]

theorem breakPredVal_brk {S i : Nat} {brk hit : Nat → Bool} {dflt : Bool} {bv : Nat → Value} (hi : i < S)
    (hpre : ∀ j < i, (brk j || hit j) = false) (hb : brk i = true) : breakPredVal S brk hit dflt bv = bv i := by
  rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [hb])]
  simp [hb]

/-!
### `each_with_index` の Enumerator の `all?` を利用者の `break` で抜ける

`ewi_all_below(xs, t)` は `xs.each_with_index.all? { |x, i| break i if x < 0; x < t }`。配列の `each_with_index` の Enumerator の
`%each_pack`（`arr_ewi_pack_stopsE`）を、利用者のブロックの `break` を通す `enumr_pred_twoTXB` に重ねる（配列はヒープを戻す
必要がないので `B`・`X` は偽）。`all?` の本体が止まるときの内側の `break` と、利用者の `break i` は深さで分かれ、利用者の `break` は
`all?` をそのまま抜けて、メソッドの中の `callBlockO_brkOut` が `i` にする。
-/

/-- `ewi_all_below` で止まる位置: 要素が負か、`t` 未満でない。 -/
def allBelowStop (xs : List Int) (t : Int) (j : Nat) : Bool := decide (xs.getD j 0 < 0) || !decide (xs.getD j 0 < t)

/-- **`ewi_all_below` の仕様**: 番地 `pa` の整数の配列 `xs` について、`ewi_all_below(xs, t)` は、要素を先頭から見て、負の要素にも
`t` 以上の要素にも出会わなければ true を、先に負の要素に出会えばその添字を（`break i`）、先に `t` 以上の要素に出会えば false を返す
（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem ewi_all_below_call (k pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ st', table eanMs (k + 8) "ewi_all_below" [.ref "Array" pa, .int t] c st = (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => !decide (xs.getD j 0 < t)) true (fun j => .int j)), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table eanMs (k + 7)) EnumrAllNoneBreak.«ewi_all_below».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } = (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => !decide (xs.getD j 0 < t)) true (fun j => .int j)), S2) ∧
        S2.out = st.out := by
    rw [EnumrAllNoneBreak.Code.«ewi_all_below_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp only [EnumrAllNoneBreak.Code.«ewi_all_below», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_with_index_enumr (ms := eanMs) (k := k + 5) (b := pa)
      (c := c) (st := { st with env := E0 }) eanMs_free (eanMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, allBelowStop xs t j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, allBelowStop xs t j = false) ∧ ¬ xs.getD i 0 < 0 ∧ ¬ xs.getD i 0 < t
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int i) ∧ (∀ j < i, allBelowStop xs t j = false) ∧ xs.getD i 0 < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewi_pack_stopsE (W := fun _ => False) (k := k + 4) (lo := H1.length) (c := c) (h := H1)
        (ys := xs.map Value.int) eanMs_free id id hA.obj (arrGet_append_list ha _) (by simpa using hfuel))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (eanMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewiR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hgd : xs.getD i 0 = xs[i] := by simp [hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, breakM_run, retToO,
            handleO, excO, excFix, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi', rfl, hJ,
            by rw [hgd]; exact hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide,
            show ("t" == "i") = false by decide, show ("t" == "x") = false by decide, E0, List.filter,
            show ("xs" != "i" && "xs" != "x") = true by decide, show ("t" != "i" && "t" != "x") = true by decide,
            show ("t" == "xs") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_lt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', hJ, by rw [hgd]; exact hneg, ?_⟩
            rw [hgd]; intro hlt; simp [hlt] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hlt : xs[j] < t := Decidable.byContradiction fun hc => by simp [hc] at ht
              simp [allBelowStop]
              simp only [List.getElem?_eq_getElem hi', Option.getD_some]
              exact ⟨by omega, hlt⟩)
    have hS : (xs.map Value.int).length = xs.length := by simp
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hneg, hge⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hneg⟩, -⟩
    · have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => !decide (xs.getD j 0 < t)) true (fun j => .int j) = .bool true := firstStopVal_of_none (fun j hj => hJn j (by rw [hS]; exact hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · simp only [List.getD_eq_getElem?_getD] at hneg hge
      have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => !decide (xs.getD j 0 < t)) true (fun j => .int j) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [allBelowStop]; omega)]
        simp [hneg]
      erw [callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      simp only [List.getD_eq_getElem?_getD] at hneg
      have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => !decide (xs.getD j 0 < t)) true (fun j => .int j) = .int i := by
        rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [allBelowStop]; omega)]
        simp [hneg]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrAllNoneBreak.«ewi_all_below») rfl rfl hb, ho⟩

/-!
### `with_index(1)` の Enumerator の `none?` を利用者の `break` で抜ける

`wi_none_fixed(xs)` は `xs.each.with_index(1).none? { |x, i| break nil if x < 0; x == i }`。配列の `each` の Enumerator の
`with_index(1)` の Enumerator の `%each_pack`（`arr_wi_chunkStopsE`）を `enumr_pred_twoTXB` に重ねる。
-/

/-- `wi_none_fixed` で止まる位置: 要素が負か、1 から数えた番号と等しい。 -/
def wiNoneStop (xs : List Int) (j : Nat) : Bool := decide (xs.getD j 0 < 0) || decide (xs.getD j 0 = 1 + j)

/-- **`wi_none_fixed` の仕様**: 番地 `pa` の整数の配列 `xs` について、`wi_none_fixed(xs)` は、要素を先頭から見て、負の要素にも
1 から数えた番号と等しい要素にも出会わなければ true を、先に負の要素に出会えば nil を（`break nil`）、先に番号と等しい要素に
出会えば false を返す（`breakPredVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、番号が整数のモードに収まること。 -/
theorem wi_none_fixed_call (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hoff : ∀ j : Nat, j ≤ xs.length → Fits c.mode (1 + j)) :
    ∃ st', table eanMs (k + 8) "wi_none_fixed" [.ref "Array" pa] c st = (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 = 1 + j)) true (fun _ => .nil)), st') ∧ st'.out = st.out := by
  let ys : List Value := xs.map .int
  have hyl : ys.length = xs.length := by simp [ys]
  have hb : ∃ S2, denote (table eanMs (k + 7)) EnumrAllNoneBreak.«wi_none_fixed».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.ok (breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 = 1 + j)) true (fun _ => .nil)), S2) ∧ S2.out = st.out := by
    rw [EnumrAllNoneBreak.Code.«wi_none_fixed_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp only [EnumrAllNoneBreak.Code.«wi_none_fixed», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    simp only [show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl, bindO_ok]
    obtain ⟨fs1, heach, hA⟩ := arr_each_enumr (ms := eanMs) (k := k + 5) (b := pa) (c := c)
      (st := { st with env := E0 }) eanMs_free
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := eanMs) (k := k + 5) (b := n0) (off := 1) (c := c)
      (st := { st with env := E0, heap := H1 }) eanMs_free (eanMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [heach]
    simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
    erw [hwi]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ j < i, wiNoneStop xs j = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, wiNoneStop xs j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 = 1 + i
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, wiNoneStop xs j = false) ∧ xs.getD i 0 < 0
    have hH2a : arrGet H2 pa = some ys := arrGet_append_list (arrGet_append_list ha _) _
    obtain ⟨fsA, hfA, hrA, hmA, -⟩ := hA
    have hfA2 : fieldsGet H2 n0 = some fsA := fieldsGet_append_list hfA _
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_wi_chunkStopsE (W := fun _ => False) (k := k + 2) (a := w) (b := n0) (off := 1) (c := c) (h := H2)
        eanMs_free (eanMs_nodef _ (by simp)) id hH2a (by simpa [hyl] using hfuel)
        (fun j hj => hoff j (by simpa [hyl] using hj)))))
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := k + 2) (a := w) (h := H2) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (eanMs_nodef _ (by simp [blockName])) hW0.obj.valsTwo
      (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, fsA, hfA2, hrA, hmA⟩) hpack
      (fun _ _ _ ⟨p, x, hv, _, hg, _⟩ => ⟨p, x, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H2, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := wiR_seq_get hR hp
        have hi' : i < xs.length := by simpa [hyl] using hi
        have hgd : xs.getD i 0 = xs[i] := by simp [hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, ys]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true]
        simp only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [show ("x" == "i") = false by decide, evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : xs[i] < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi', rfl, hJ,
            by rw [hgd]; exact hneg⟩⟩
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "i") = false by decide]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], i, hi', hJ, by rw [hgd]; exact hneg, ?_⟩
            rw [hgd]
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, List.lookup, E0], ?_⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hne : ¬ xs[j] = 1 + j := fun hc => by simp [hc] at ht
              simp [wiNoneStop]
              simp only [List.getElem?_eq_getElem hi', Option.getD_some]
              exact ⟨by omega, hne⟩)
    have hS : ys.length = xs.length := hyl
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hneg, heq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hi, he, hpre, hneg⟩, -⟩
    · have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 = 1 + j)) true (fun _ => .nil) = .bool true := firstStopVal_of_none (fun j hj => hJn j (by rw [hS]; exact hj))
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · simp only [List.getD_eq_getElem?_getD] at hneg heq
      have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 = 1 + j)) true (fun _ => .nil) = .bool false := by
        rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [wiNoneStop]; omega)]
        simp [hneg]
      erw [callBlockO_ok (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      simp only [List.getD_eq_getElem?_getD] at hneg
      have hval : breakPredVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => decide (xs.getD j 0 = 1 + j)) true (fun _ => .nil) = .nil := by
        rw [breakPredVal]; erw [firstStopVal_of_some hi hpre (by simp [wiNoneStop]; omega)]
        simp [hneg]
      erw [callBlockO_brkOut (st := ⟨E0, st.out, H2, st.frames⟩) hrun hfr]
      rw [hval]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := EnumrAllNoneBreak.«wi_none_fixed») rfl rfl hb, ho⟩

/-!
### Hash の `each_with_object` の Enumerator の `none?` を利用者の `break` で抜けたあとに新しいキーを足す

`ewo_none_break_add(h, k)` は `r = h.each_with_object(k).none? { |kv, m| break nil if kv[1] < 0; kv[1] > m }` のあと `h[k] = 0` を
実行して `r` を返す。`any_break_add`（Specs/HashEwoAnyBreak）の `any?` を `none?` にした形で、`enumr_pred_twoTXB` に
`hash_ewo_pack_stopsETX` を重ねる（`B` と `X` を真にする）。`break` のあとも Hash の「動いている `each` の数」が戻るので、
新しいキーの追加は RuntimeError にならない。
-/

/-- `ewo_none_break_add` の値: 止まる組（`stopQ`: 値が負か `t` より大きい）がなければ true、最初に止まる組が負なら nil、
そうでなければ false。 -/
def noneBreakVal (ps : List (Int × Int)) (t : Int) : Value :=
  match ps.find? (stopQ t) with
  | none => .bool true
  | some q => if q.2 < 0 then .nil else .bool false

/-- **`ewo_none_break_add` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、
`ewo_none_break_add(h, t)` は、組を順に見て、負か `t` より大きい組がなければ true を、最初のそのような組が負なら（`break nil` で）
nil を、`t` より大きければ false を返し（`noneBreakVal`）、Hash は `t` に 0 を足したもの（`hashInsert`）になる。`break` で抜けても
RuntimeError にならない。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem ewo_none_break_add_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ st', table eanMs (k + 8) "ewo_none_break_add" [.ref "Hash" pa, .int t] c st = (.ok (noneBreakVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hb : ∃ S2, denote (table eanMs (k + 7)) EnumrAllNoneBreak.«ewo_none_break_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (noneBreakVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (hashInsert (intPairs ps) (.int t) (.int 0), d, 0) := by
    rw [EnumrAllNoneBreak.Code.«ewo_none_break_add_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    simp only [EnumrAllNoneBreak.Code.«ewo_none_break_add», RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("h" == "h") = true from rfl]
    simp only [show ([("h", Value.ref "Hash" pa), ("k", Value.int t)] : Env) = E0 from rfl, bindO_ok]
    have hlk : List.lookup "k" E0 = some (.int t) := rfl
    simp only [hlk]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := eanMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E0 }) eanMs_free (eanMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∀ q ∈ ps.take i, stopQ t q = false
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ¬ ps[i].2 < 0 ∧ ps[i].2 > t
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ s.out = st.out ∧
      s.frames = E0 :: st.frames ∧ ∃ i, ∃ hi : i < ps.length, (∀ q ∈ ps.take i, stopQ t q = false) ∧ ps[i].2 < 0
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := True) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (eanMs_nodef _ (by simp)) (eanMs_nodef _ (by simp)) id id hA.obj
      (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (eanMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E0, out := st.out, heap := H1, frames := E0 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun s e h => h) (fun s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ⟩ _ hR hp
        obtain ⟨q, hi, rfl, rfl, hq⟩ := hashEwoR_get hR hp
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        by_cases hneg : ps[i].2 < 0
        · right; left
          simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            handleO, excO, excFix]
          refine ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hi, hJ, hneg⟩⟩
          simp [restoreVars, E0, List.lookup]
        · left
          simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E0, List.lookup], i, hi, hJ, hneg, ?_⟩
            by_cases hg : ps[i].2 > t
            · exact hg
            · simp [show ¬ (t < ps[i].2) from hg] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E0, List.lookup], ?_⟩
            intro q' hq'
            rw [List.take_add_one, List.getElem?_eq_getElem hi] at hq'
            simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq'
            rcases hq' with hq' | rfl
            · exact hJ q' hq'
            · by_cases hg : ps[i].2 > t
              · simp [show t < ps[i].2 from hg] at ht
              · simp [stopQ, hneg, hg])
    have hg0 : ∀ H, HeapUpd (fun _ => False) H1 H → hashGet H pa = some (intPairs ps, d, 0) :=
      fun H hu => hashGet_upd hu id (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hneg, hgt⟩ |
      ⟨_, _, _, _, ⟨he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨he, ho, hfr, i, hi, hpre, hneg⟩, hB⟩
    · have hval : noneBreakVal ps t = .bool true := by
        have : ps.find? (stopQ t) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simpa using hJn q (by rw [List.take_of_length_le (by simp [hel])]; exact hq)
        simp [noneBreakVal, this]
      have hg1 := hg0 _ hu
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" (.bool true)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool true)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.bool true), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · have hval : noneBreakVal ps t = .bool false := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hgt])
        simp [noneBreakVal, this, hneg]
      have hg1 := hg0 _ (hu trivial)
      have hcb := callBlockO_ok (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run, Bool.not_true]
      have l1 : List.lookup "h" (E0.set "r" (.bool false)) = some (.ref "Hash" pa) := by
        simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" (.bool false)) = some (.int t) := by
        simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := ⟨E0.set "r" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
    · cases he
    · cases he
      have hval : noneBreakVal ps t = .nil := by
        have : ps.find? (stopQ t) = some ps[i] := find?_of_take hi hpre (by simp [stopQ, hneg])
        simp [noneBreakVal, this, hneg]
      have hg1 := hg0 _ (hB trivial)
      have hcb := callBlockO_brkOut (st := ⟨E0, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      simp only [bindO_ok, assign_run]
      have l1 : List.lookup "h" (E0.set "r" .nil) = some (.ref "Hash" pa) := by simp [E0, Env.set, List.lookup, List.filter]
      have l2 : List.lookup "k" (E0.set "r" .nil) = some (.int t) := by simp [E0, Env.set, List.lookup, List.filter]
      simp only [lit_run (fits_zero' c.mode), bindO_ok, l1, l2, dispatch_hash]
      rw [hash_set (st := { env := E0.set "r" .nil, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Env.set, List.lookup, hval]
      refine ⟨_, rfl, ho, ?_⟩
      exact hashGet_of_eq (by
        have hlt : pa < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt])
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := EnumrAllNoneBreak.«ewo_none_break_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.EnumrAllNoneBreak
