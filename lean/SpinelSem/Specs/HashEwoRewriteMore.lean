import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoRewriteMore
import SpinelSem.Specs.HashEwoPredRewrite
import SpinelSem.EnumrTwoFindIndexBreakLemmas

/-!
# tests/programs/hash_ewo_rewrite_more.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoRewriteMore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoRewriteMore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoRewriteMore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoRewriteMore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_rewrite_more.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoRewriteMore.program =
      { stdout := "false\n{1 => -1, 2 => 0}\ntrue\n{2 => 9, 1 => -1}\nfalse\nnil\n{1 => -1, 3 => 1, 2 => 0}\n1\n{3 => 1, 2 => 9, 1 => -1}\nnil\n1\n{1 => -1, 2 => 0, 3 => 5, 4 => 1}\n2\n{2 => 0, 3 => 5, 1 => -1}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs)
open SpinelSem.Specs.HashConsRewrite (hash_set_existing)
open SpinelSem.Specs.HashEwoPredRewrite (rwPairs curPs rwFlag rdV rwFirst rwEnd curPs_length rwFlag_succ curPs_getElem?
  hashInsert_rw hashLookup_rw_isSome hashEwoRM_get)

/-- hash_ewo_rewrite_more.rb のメソッド表。 -/
def rmMs : Methods :=
  [HashEwoRewriteMore.«any_rewrite», HashEwoRewriteMore.«find_index_rewrite», HashEwoRewriteMore.«count_rewrite»]

theorem rmMs_free : EnumrFree rmMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem rmMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#any?&", "Enumerator#find_index&", "Enumerator#count&", "Hash#each_with_object",
      "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef rmMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 回している最中に、まだ読んでいない組の値を書き換える（`any?`・`find_index`・`count`）

3つのメソッドのブロックはどれも `h[m] = 0 if kv[1] < 0; kv[1] > m`。`t` は Hash の既にあるキーで、負の値の組に出会うとキー `t` の
値を 0 に書き換える。`i` 番目に読む値 `rdV ps t i` と、読む値が `t` より大きい最初の組の位置 `rwFirst ps t` は
`Specs.HashEwoPredRewrite` と同じ。`%each_pack` は `hash_ewo_pack_stopsETXS`、`any?` は `enumr_pred_twoTXBS`、`find_index` は
`enumr_find_index_twoTXBS`、`count` は `enumr_count_twoTXS`。
-/

/-- `any_rewrite` の値: 読む値が `t` より大きい組があれば true。 -/
def rwAnyVal (ps : List (Int × Int)) (t : Int) : Value := .bool (rwFirst ps t).isSome

/-- `find_index_rewrite` の値: 読む値が `t` より大きい最初の組の位置、なければ nil。 -/
def rwFiVal (ps : List (Int × Int)) (t : Int) : Value :=
  match rwFirst ps t with
  | none => .nil
  | some i => .int i

/-- 初めの `i` 個の組のうち、読む値が `t` より大きい組の数（`count_rewrite` の値は `rwCnt ps t ps.length`）。 -/
def rwCnt (ps : List (Int × Int)) (t : Int) : Nat → Nat
  | 0 => 0
  | i + 1 => rwCnt ps t i + if t < rdV ps t i then 1 else 0

theorem rwCnt_succ (ps : List (Int × Int)) (t : Int) (i : Nat) :
    rwCnt ps t (i + 1) = rwCnt ps t i + if t < rdV ps t i then 1 else 0 := rfl

theorem rwFirst_of_none {ps : List (Int × Int)} {t : Int} (h : ∀ j < ps.length, ¬ t < rdV ps t j) :
    rwFirst ps t = none ∧ rwEnd ps t = ps.length := by
  have : rwFirst ps t = none := List.find?_range_eq_none.2 (fun j hj => by simp [h j hj])
  simp [rwEnd, this]

theorem rwFirst_of_some {ps : List (Int × Int)} {t : Int} {i : Nat} (hi : i < ps.length) (hpre : ∀ j < i, ¬ t < rdV ps t j)
    (hs : t < rdV ps t i) : rwFirst ps t = some i ∧ rwEnd ps t = i + 1 := by
  have : rwFirst ps t = some i :=
    List.find?_range_eq_some.2 ⟨by simp [hs], List.mem_range.2 hi, fun j hj => by simp [hpre j hj]⟩
  simp [rwEnd, this]

theorem rwAnyVal_of_none {ps : List (Int × Int)} {t : Int} (h : ∀ j < ps.length, ¬ t < rdV ps t j) :
    rwAnyVal ps t = .bool false ∧ rwEnd ps t = ps.length := by
  obtain ⟨h1, h2⟩ := rwFirst_of_none h; simp [rwAnyVal, h1, h2]

theorem rwAnyVal_of_some {ps : List (Int × Int)} {t : Int} {i : Nat} (hi : i < ps.length) (hpre : ∀ j < i, ¬ t < rdV ps t j)
    (hs : t < rdV ps t i) : rwAnyVal ps t = .bool true ∧ rwEnd ps t = i + 1 := by
  obtain ⟨h1, h2⟩ := rwFirst_of_some hi hpre hs; simp [rwAnyVal, h1, h2]

theorem rwFiVal_of_none {ps : List (Int × Int)} {t : Int} (h : ∀ j < ps.length, ¬ t < rdV ps t j) :
    rwFiVal ps t = .nil ∧ rwEnd ps t = ps.length := by
  obtain ⟨h1, h2⟩ := rwFirst_of_none h; simp [rwFiVal, h1, h2]

theorem rwFiVal_of_some {ps : List (Int × Int)} {t : Int} {i : Nat} (hi : i < ps.length) (hpre : ∀ j < i, ¬ t < rdV ps t j)
    (hs : t < rdV ps t i) : rwFiVal ps t = .int i ∧ rwEnd ps t = i + 1 := by
  obtain ⟨h1, h2⟩ := rwFirst_of_some hi hpre hs; simp [rwFiVal, h1, h2]

/-- **`any_rewrite` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、キー `t` があり、動いている `each` がない（数が 0）とき、
`any_rewrite(h, t)` は、組を順に読み、読む値が `t` より大きい組があれば true を、なければ false を返す（`rwAnyVal`）。負の値を読んだら
キー `t` の値を 0 に書き換えるので、`i` 番目に読む値は `rdV ps t i`。Hash は読み終えたところまでに負の値を読んでいれば `rwPairs ps t`、
いなければ `ps` で、動いている `each` の数は 0 に戻る。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem any_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel) :
    ∃ st', table rmMs (k + 8) "any_rewrite" [.ref "Hash" pa, .int t] c st = (.ok (rwAnyVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table rmMs (k + 7)) HashEwoRewriteMore.«any_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (rwAnyVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
    rw [HashEwoRewriteMore.Code.«any_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwoRewriteMore.Code.«any_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := rmMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) rmMs_free (rmMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ ∀ j < i, ¬ t < rdV ps t j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, i < ps.length ∧ (∀ j < i, ¬ t < rdV ps t j) ∧ t < rdV ps t i ∧
        ∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc)
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (rmMs_nodef _ (by simp)) (rmMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBS (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (rmMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _)
      (HashShape.refl _ _) hpack
      (fun _ _ _ ⟨p, _, _, _, _, _, _, hv, _, _, hg, _, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hpre⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hpre⟩)
      (fun s e h => h)
      (fun s H ⟨ho, hfr, i, hi, hpre, hgt, cc, hg⟩ _ htr _ => ⟨ho, hfr, i, hi, hpre, hgt, htr _ _ _ hg⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      ⟨rfl, rfl, ⟨0, by simpa [rwFlag, curPs] using hashGet_append_left (ys := [.fields fs1]) hh⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hpre⟩ _ hR hp
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨q, kv, hkv, rfl, rfl, hq⟩ := hashEwoRM_get hR hp hgs
        rw [curPs_getElem? hi] at hkv
        cases hkv
        have hsl : pa < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hpq : pa ≠ q := by
          rintro rfl
          simp [arrGet, heap_of_hashGet hgs] at hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        try left
        by_cases hneg : rdV ps t i < 0
        · simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp -implicitDefEqProofs only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_existing (st := ⟨_, s.out, s.heap, st.frames⟩) hgs (hashKeyIn_of_ok _ rfl)
            (hashLookup_rw_isSome _ hkey) (Value.int 0)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hashInsert_rw _ hkey]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap.set pa _, st.frames⟩) rfl (by rw [arrGet_set_ne hpq]; exact hq),
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = true := by rw [rwFlag_succ]; simp [hneg]
          have hgn : hashGet (s.heap.set pa (.hash (intPairs (rwPairs ps t)) d cc)) pa =
              some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc) := by
            rw [hflag]; simp [hashGet, hsl, curPs]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = pa)) rfl _, ?_, ?_, ?_⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨intPairs (rwPairs ps t), by simp [hashGet, hsl], by simp [intPairs, rwPairs, curPs_length]⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hpre, ?_, cc, hgn⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [hg, Value.truthy] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, hgn⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [hg] at ht
        · simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = rwFlag ps t i := by rw [rwFlag_succ]; simp [hneg]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hpre, ?_, cc, by rw [hflag]; exact hgs⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [hg, Value.truthy] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, by rw [hflag]; exact hgs⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [hg] at ht)
    have hfin : ∀ H, HashShape pa H1 H → ∀ cc X, hashGet H pa = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ (hashGet_append_left (ys := [.fields fs1]) hh)
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hpre⟩ | ⟨rfl, -, -, hB, ho, hfr, i, hi, hpre, hgt, cc, hg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · obtain ⟨hval, hend⟩ := rwAnyVal_of_none (ps := ps) (t := t) (fun j hj => hpre j (by simpa [hel] using hj))
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval], ho, by rw [hend]; exact hg⟩
    · obtain ⟨hval, hend⟩ := rwAnyVal_of_some hi hpre hgt
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval]; rfl, ho, by rw [hend]; exact hg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoRewriteMore.«any_rewrite») rfl rfl hb, ho, hg⟩

/-- **`find_index_rewrite` の仕様**: `any_rewrite` と同じ前提で、`find_index_rewrite(h, t)` は読む値が `t` より大きい最初の組の位置を、
なければ nil を返す（`rwFiVal`）。Hash は `any_rewrite` と同じ。前提に、位置が整数のモードに収まることを足す。 -/
theorem find_index_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (j : Int)) :
    ∃ st', table rmMs (k + 8) "find_index_rewrite" [.ref "Hash" pa, .int t] c st = (.ok (rwFiVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table rmMs (k + 7)) HashEwoRewriteMore.«find_index_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (rwFiVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
    rw [HashEwoRewriteMore.Code.«find_index_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwoRewriteMore.Code.«find_index_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := rmMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) rmMs_free (rmMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ ∀ j < i, ¬ t < rdV ps t j
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < ps.length ∧ (∀ j < i, ¬ t < rdV ps t j) ∧ t < rdV ps t i ∧
        ∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc)
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (rmMs_nodef _ (by simp)) (rmMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXBS (k := k + 2) (a := n0) (h := H1)
      (rmMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _)
      (HashShape.refl _ _) hpack
      (fun _ _ _ ⟨p, _, _, _, _, _, _, hv, _, _, hg, _, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa [hel] using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hpre⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hpre⟩)
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, hi, hpre, hgt, cc, hg⟩ _ htr _ => ⟨ho, hfr, hi, hpre, hgt, htr _ _ _ hg⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      ⟨rfl, rfl, ⟨0, by simpa [rwFlag, curPs] using hashGet_append_left (ys := [.fields fs1]) hh⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hpre⟩ _ hR hp
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨q, kv, hkv, rfl, rfl, hq⟩ := hashEwoRM_get hR hp hgs
        rw [curPs_getElem? hi] at hkv
        cases hkv
        have hsl : pa < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hpq : pa ≠ q := by
          rintro rfl
          simp [arrGet, heap_of_hashGet hgs] at hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        try left
        by_cases hneg : rdV ps t i < 0
        · simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp -implicitDefEqProofs only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_existing (st := ⟨_, s.out, s.heap, st.frames⟩) hgs (hashKeyIn_of_ok _ rfl)
            (hashLookup_rw_isSome _ hkey) (Value.int 0)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hashInsert_rw _ hkey]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap.set pa _, st.frames⟩) rfl (by rw [arrGet_set_ne hpq]; exact hq),
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = true := by rw [rwFlag_succ]; simp [hneg]
          have hgn : hashGet (s.heap.set pa (.hash (intPairs (rwPairs ps t)) d cc)) pa =
              some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc) := by
            rw [hflag]; simp [hashGet, hsl, curPs]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = pa)) rfl _, ?_, ?_, ?_⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨intPairs (rwPairs ps t), by simp [hashGet, hsl], by simp [intPairs, rwPairs, curPs_length]⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], hi, hpre, ?_, cc, hgn⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [hg, Value.truthy] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, hgn⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [hg] at ht
        · simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = rwFlag ps t i := by rw [rwFlag_succ]; simp [hneg]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], hi, hpre, ?_, cc, by rw [hflag]; exact hgs⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [hg, Value.truthy] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, by rw [hflag]; exact hgs⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [hg] at ht)
    have hfin : ∀ H, HashShape pa H1 H → ∀ cc X, hashGet H pa = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ (hashGet_append_left (ys := [.fields fs1]) hh)
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hpre⟩ | ⟨i, rfl, -, -, hB, ho, hfr, hi, hpre, hgt, cc, hg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · obtain ⟨hval, hend⟩ := rwFiVal_of_none (ps := ps) (t := t) (fun j hj => hpre j (by simpa [hel] using hj))
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval], ho, by rw [hend]; exact hg⟩
    · obtain ⟨hval, hend⟩ := rwFiVal_of_some hi hpre hgt
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval], ho, by rw [hend]; exact hg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoRewriteMore.«find_index_rewrite») rfl rfl hb, ho, hg⟩

/-- **`count_rewrite` の仕様**: `any_rewrite` と同じ前提で、`count_rewrite(h, t)` は全部の組を読み、読む値が `t` より大きい組の数を返す
（`rwCnt ps t ps.length`）。Hash は、どこかで負の値を読んでいれば `rwPairs ps t`、いなければ `ps` で、動いている `each` の数は 0 に戻る。
前提に、数が整数のモードに収まることを足す。 -/
theorem count_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (j : Int)) :
    ∃ st', table rmMs (k + 8) "count_rewrite" [.ref "Hash" pa, .int t] c st = (.ok (.int (rwCnt ps t ps.length)), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t ps.length)), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table rmMs (k + 7)) HashEwoRewriteMore.«count_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (.int (rwCnt ps t ps.length)), S2) ∧
        S2.out = st.out ∧ hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t ps.length)), d, 0) := by
    rw [HashEwoRewriteMore.Code.«count_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwoRewriteMore.Code.«count_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := rmMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) rmMs_free (rmMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ m = rwCnt ps t i
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (rmMs_nodef _ (by simp)) (rmMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTXS (k := k + 2) (a := n0) (h := H1)
      (rmMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _)
      (HashShape.refl _ _) hpack
      (fun _ _ _ ⟨p, _, _, _, _, _, _, hv, _, _, hg, _, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa [hel] using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J (fun _ _ => False) rfl
      (fun i m s e h => h)
      (fun i m s H ⟨ho, hfr, ⟨cc, hg⟩, hm⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hm⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      ⟨rfl, rfl, ⟨0, by simpa [rwFlag, curPs] using hashGet_append_left (ys := [.fields fs1]) hh⟩, rfl⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, ⟨cc, hgs⟩, hm⟩ _ hR hp
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨q, kv, hkv, rfl, rfl, hq⟩ := hashEwoRM_get hR hp hgs
        rw [curPs_getElem? hi] at hkv
        cases hkv
        have hsl : pa < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hpq : pa ≠ q := by
          rintro rfl
          simp [arrGet, heap_of_hashGet hgs] at hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        try left
        by_cases hneg : rdV ps t i < 0
        · simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp -implicitDefEqProofs only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_existing (st := ⟨_, s.out, s.heap, st.frames⟩) hgs (hashKeyIn_of_ok _ rfl)
            (hashLookup_rw_isSome _ hkey) (Value.int 0)]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hashInsert_rw _ hkey]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap.set pa _, st.frames⟩) rfl (by rw [arrGet_set_ne hpq]; exact hq),
            arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = true := by rw [rwFlag_succ]; simp [hneg]
          have hgn : hashGet (s.heap.set pa (.hash (intPairs (rwPairs ps t)) d cc)) pa =
              some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc) := by
            rw [hflag]; simp [hashGet, hsl, curPs]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = pa)) rfl _, ?_, ?_⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨intPairs (rwPairs ps t), by simp [hashGet, hsl], by simp [intPairs, rwPairs, curPs_length]⟩
          · refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, hgn⟩, ?_⟩
            rw [hm, rwCnt_succ]
            by_cases hg : t < rdV ps t i <;> simp [hg, Value.truthy]
        · simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = rwFlag ps t i := by rw [rwFlag_succ]; simp [hneg]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, HashShape.refl _ _, ?_⟩
          refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, by rw [hflag]; exact hgs⟩, ?_⟩
          rw [hm, rwCnt_succ]
          by_cases hg : t < rdV ps t i <;> simp [hg, Value.truthy])
    have hfin : ∀ H, HashShape pa H1 H → ∀ cc X, hashGet H pa = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ (hashGet_append_left (ys := [.fields fs1]) hh)
      rw [hg] at hg'
      simp -implicitDefEqProofs only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    rcases hcase with ⟨m, rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hm⟩ | ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg hm
      have h0 := hfin _ hsr _ _ hg
      subst h0 hm
      exact ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho, hg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoRewriteMore.«count_rewrite») rfl rfl hb, ho, hg⟩


end SpinelSem.Specs.HashEwoRewriteMore
