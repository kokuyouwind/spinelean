import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoPredRewrite
import SpinelSem.HashEwoMutLemmas
import SpinelSem.EnumrTwoPredLemmas
import SpinelSem.Specs.HashEwoPredInnerAdd
import SpinelSem.Specs.HashConsRewrite

/-!
# tests/programs/hash_ewo_pred_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoPredRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoPredRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoPredRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoPredRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_pred_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoPredRewrite.program =
      { stdout := "true\n{1 => -1, 2 => 0}\nfalse\n{2 => 9, 1 => -1}\nfalse\n{1 => -1, 2 => 0, 3 => 5}\nfalse\ntrue\n{1 => -1, 2 => 0}\nfalse\n{3 => -4, 1 => 7, 2 => 0}\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs)
open SpinelSem.Specs.HashEwoPredInnerAdd (piaMs_free)
open SpinelSem.Specs.HashConsRewrite (hash_set_existing)

/-- hash_ewo_pred_rewrite.rb のメソッド表。 -/
def prwMs : Methods := [HashEwoPredRewrite.«all_rewrite», HashEwoPredRewrite.«none_rewrite»]

theorem prwMs_free : EnumrFree prwMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem prwMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#all?&", "Enumerator#none?&", "Hash#each_with_object", "Hash#each_with_object&",
      "Enumerator#%each_pack&"]) :
    NoDef prwMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 回している最中に、まだ読んでいない組の値を書き換える

`all_rewrite(h, t)` は `h.each_with_object(t).all? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] <= m }`。`t` は Hash の既にあるキーで、
負の値の組に出会うとキー `t` の値を 0 に書き換える。既にあるキーへの代入は回している最中でもよく（`hash_set_existing`）、
`%each_assoc` は組をその都度読むので、キー `t` の組をまだ読んでいなければ、後で 0 として読む。

`i` 番目の組を読むときの Hash は、それより前に負の値を読んだか（`rwFlag ps t i`）で決まる: 読んでいれば `rwPairs ps t`
（キー `t` の値を 0 にしたもの）、いなければ `ps`（`curPs`）。`i` 番目に読む値は `rdV ps t i`。`all?` は `rdV` が `t` より大きい最初の
組で止まる（`rwFirst`）。`%each_pack` は `hash_ewo_pack_stopsETXS`（ブロックが Hash の番地を書き換えてよく、Hash の形を保つ）、
`all?`・`none?` は `enumr_pred_twoTXBS`。`none_rewrite` は `all?` を `none?` に、`kv[1] <= m` を `kv[1] > m` にした形で、値は同じ。
-/

/-- キー `t` の組の値を 0 にした組の列。 -/
def rwPairs (ps : List (Int × Int)) (t : Int) : List (Int × Int) := ps.map (fun q => (q.1, if q.1 = t then 0 else q.2))

/-- 負の値を読んだあと（`f`）なら `rwPairs ps t`、読む前なら `ps`。 -/
def curPs (ps : List (Int × Int)) (t : Int) (f : Bool) : List (Int × Int) := if f then rwPairs ps t else ps

/-- `i` 番目の組を読む前に、負の値を読んだか。 -/
def rwFlag (ps : List (Int × Int)) (t : Int) : Nat → Bool
  | 0 => false
  | i + 1 => rwFlag ps t i || decide (((curPs ps t (rwFlag ps t i)).getD i (0, 0)).2 < 0)

/-- `i` 番目に読む組の値。 -/
def rdV (ps : List (Int × Int)) (t : Int) (i : Nat) : Int := ((curPs ps t (rwFlag ps t i)).getD i (0, 0)).2

/-- 読む値が `t` より大きい最初の組の位置（`all?` が止まる位置）。 -/
def rwFirst (ps : List (Int × Int)) (t : Int) : Option Nat := (List.range ps.length).find? (fun i => decide (t < rdV ps t i))

/-- `all_rewrite`・`none_rewrite` の値: 読む値が `t` より大きい組がなければ true。 -/
def rwVal (ps : List (Int × Int)) (t : Int) : Value := .bool (rwFirst ps t).isNone

/-- 読み終えた組の数: 止まった組までか、全部。 -/
def rwEnd (ps : List (Int × Int)) (t : Int) : Nat :=
  match rwFirst ps t with
  | none => ps.length
  | some j => j + 1

theorem curPs_length (ps : List (Int × Int)) (t : Int) (f : Bool) : (curPs ps t f).length = ps.length := by
  cases f <;> simp [curPs, rwPairs]

theorem rwFlag_succ (ps : List (Int × Int)) (t : Int) (i : Nat) :
    rwFlag ps t (i + 1) = (rwFlag ps t i || decide (rdV ps t i < 0)) := rfl

/-- `i` 番目に読む組は、キーが `ps` の `i` 番目のキーで、値が `rdV ps t i`。 -/
theorem curPs_getElem? {ps : List (Int × Int)} {t : Int} {i : Nat} (hi : i < ps.length) :
    (intPairs (curPs ps t (rwFlag ps t i)))[i]? = some (.int ps[i].1, .int (rdV ps t i)) := by
  unfold rdV
  cases rwFlag ps t i <;> simp [curPs, rwPairs, intPairs, hi]

theorem intPairs_lookup_isSome {X : List (Int × Int)} {t : Int} (h : ∃ q ∈ X, q.1 = t) :
    ((intPairs X).lookup (.int t)).isSome = true := by
  induction X with
  | nil => simp at h
  | cons q X ih =>
    by_cases hq : q.1 = t
    · simp [intPairs, List.lookup, hq]
    · have h' : ∃ r ∈ X, r.1 = t := by
        obtain ⟨r, hr, he⟩ := h
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact absurd he hq
        · exact ⟨r, hr, he⟩
      have := ih h'
      simp only [intPairs, List.map_cons, List.lookup] at this ⊢
      have hne : (Value.int t == Value.int q.1) = false := by simp; omega
      simpa [hne] using this

theorem curPs_key {ps : List (Int × Int)} {t : Int} (f : Bool) (h : ∃ q ∈ ps, q.1 = t) : ∃ q ∈ curPs ps t f, q.1 = t := by
  obtain ⟨q, hq, he⟩ := h
  cases f
  · exact ⟨q, hq, he⟩
  · exact ⟨(q.1, if q.1 = t then 0 else q.2), by simp only [curPs, rwPairs]; exact List.mem_map_of_mem hq, he⟩

/-- キー `t` があれば、`h[t] = 0` のあとの組は `rwPairs ps t`。 -/
theorem hashInsert_rw {ps : List (Int × Int)} {t : Int} (f : Bool) (h : ∃ q ∈ ps, q.1 = t) :
    hashInsert (intPairs (curPs ps t f)) (.int t) (.int 0) = intPairs (rwPairs ps t) := by
  rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), if_pos (intPairs_lookup_isSome (curPs_key f h))]
  cases f <;> simp only [curPs, rwPairs, intPairs, List.map_map, Bool.false_eq_true, ↓reduceIte] <;>
    apply List.map_congr_left <;> intro q _ <;> by_cases hq : q.1 = t <;> simp [hq]

theorem hashLookup_rw_isSome {ps : List (Int × Int)} {t : Int} (f : Bool) (h : ∃ q ∈ ps, q.1 = t) :
    (hashLookup (intPairs (curPs ps t f)) (.int t)).isSome = true := by
  rw [hashLookup_int]; exact intPairs_lookup_isSome (curPs_key f h)

/-- `hashEwoRM` の値 `[組の配列, memo]` の中身: 1つ目はそのときの Hash の `i` 番目の組 `[k, v]` の配列、2つ目は memo。 -/
theorem hashEwoRM_get {pa L0 i : Nat} {t : Int} {H : Heap} {p : Nat} {x0 x1 : Value} {X : List (Int × Int)} {d : Value} {c : Nat}
    (hR : hashEwoRM pa (.int t) L0 i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1])
    (hg : hashGet H pa = some (intPairs X, d, c)) :
    ∃ q kv, (intPairs X)[i]? = some kv ∧ x0 = .ref "Array" q ∧ x1 = .int t ∧ arrGet H q = some [kv.1, kv.2] := by
  obtain ⟨p', q, kv, es, d', c', hkv, hv, -, -, hpg, hqg, hg'⟩ := hR
  cases hv
  rw [hp] at hpg
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hpg
  rw [hg] at hg'
  simp only [Option.some.injEq, Prod.mk.injEq] at hg'
  obtain ⟨rfl, -, -⟩ := hg'
  exact ⟨q, kv, hkv, hpg.1, hpg.2, hqg⟩

theorem rwVal_of_none {ps : List (Int × Int)} {t : Int} (h : ∀ j < ps.length, ¬ t < rdV ps t j) :
    rwVal ps t = .bool true ∧ rwEnd ps t = ps.length := by
  have : rwFirst ps t = none := List.find?_range_eq_none.2 (fun j hj => by simp [h j hj])
  simp [rwVal, rwEnd, this]

theorem rwVal_of_some {ps : List (Int × Int)} {t : Int} {i : Nat} (hi : i < ps.length) (hpre : ∀ j < i, ¬ t < rdV ps t j)
    (hs : t < rdV ps t i) : rwVal ps t = .bool false ∧ rwEnd ps t = i + 1 := by
  have : rwFirst ps t = some i :=
    List.find?_range_eq_some.2 ⟨by simp [hs], List.mem_range.2 hi, fun j hj => by simp [hpre j hj]⟩
  simp [rwVal, rwEnd, this]

/-- **`all_rewrite` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、キー `t` があり、動いている `each` がない（数が 0）とき、
`all_rewrite(h, t)` は、組を順に読み、読む値が `t` より大きい組がなければ true を、あれば false を返す（`rwVal`）。負の値を読んだら
キー `t` の値を 0 に書き換えるので、`i` 番目に読む値は `rdV ps t i`。Hash は読み終えたところまでに負の値を読んでいれば `rwPairs ps t`、
いなければ `ps` で、動いている `each` の数は 0 に戻る。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem all_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel) :
    ∃ st', table prwMs (k + 8) "all_rewrite" [.ref "Hash" pa, .int t] c st = (.ok (rwVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table prwMs (k + 7)) HashEwoPredRewrite.«all_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (rwVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
    rw [HashEwoPredRewrite.Code.«all_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp only [HashEwoPredRewrite.Code.«all_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := prwMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) prwMs_free (prwMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "all?") = "Enumerator#all?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ ∀ j < i, ¬ t < rdV ps t j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, i < ps.length ∧ (∀ j < i, ¬ t < rdV ps t j) ∧ t < rdV ps t i ∧
        ∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc)
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (prwMs_nodef _ (by simp)) (prwMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBS (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#all?")
      (f := "all?") (b0 := true) (stopT := false) builtinEnumTarget_enumrAll (by decide)
      (prwMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _)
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
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        try left
        by_cases hneg : rdV ps t i < 0
        · simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_existing (st := ⟨_, s.out, s.heap, st.frames⟩) hgs (hashKeyIn_of_ok _ rfl)
            (hashLookup_rw_isSome _ hkey) (Value.int 0)]
          simp only [bindO_ok, St.setHeap, hashInsert_rw _ hkey]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap.set pa _, st.frames⟩) rfl (by rw [arrGet_set_ne hpq]; exact hq),
            arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_le, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = true := by rw [rwFlag_succ]; simp [hneg]
          have hgn : hashGet (s.heap.set pa (.hash (intPairs (rwPairs ps t)) d cc)) pa =
              some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc) := by
            rw [hflag]; simp [hashGet, hsl, curPs]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = pa)) rfl _, ?_, ?_, ?_⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp only [Option.some.injEq, Prod.mk.injEq] at hg'
            obtain ⟨rfl, rfl, rfl⟩ := hg'
            exact ⟨intPairs (rwPairs ps t), by simp [hashGet, hsl], by simp [intPairs, rwPairs, curPs_length]⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hpre, ?_, cc, hgn⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [show rdV ps t i ≤ t by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, hgn⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [show ¬ rdV ps t j ≤ t by omega] at ht
        · simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_le, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = rwFlag ps t i := by rw [rwFlag_succ]; simp [hneg]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, HashShape.refl _ _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], i, hi, hpre, ?_, cc, by rw [hflag]; exact hgs⟩
            by_cases hg : t < rdV ps t i
            · exact hg
            · simp [show rdV ps t i ≤ t by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, List.lookup], ⟨cc, by rw [hflag]; exact hgs⟩, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hpre j hj
            · intro hg
              simp [show ¬ rdV ps t j ≤ t by omega] at ht)
    have hfin : ∀ H, HashShape pa H1 H → ∀ cc X, hashGet H pa = some (X, d, cc) → cc = 0 := by
      intro H hs cc X hg
      obtain ⟨es', hg', -⟩ := hs _ _ _ (hashGet_append_left (ys := [.fields fs1]) hh)
      rw [hg] at hg'
      simp only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hpre⟩ | ⟨rfl, -, -, hB, ho, hfr, i, hi, hpre, hgt, cc, hg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · obtain ⟨hval, hend⟩ := rwVal_of_none (ps := ps) (t := t) (fun j hj => hpre j (by simpa [hel] using hj))
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval], ho, by rw [hend]; exact hg⟩
    · obtain ⟨hval, hend⟩ := rwVal_of_some hi hpre hgt
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval]; rfl, ho, by rw [hend]; exact hg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoPredRewrite.«all_rewrite») rfl rfl hb, ho, hg⟩

/-- **`none_rewrite` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、キー `t` があり、動いている `each` がない（数が 0）とき、
`none_rewrite(h, t)` は、`none_rewrite` と同じく組を順に読み、読む値が `t` より大きい組がなければ true を、あれば false を返す（`rwVal`）。負の値を読んだら
キー `t` の値を 0 に書き換えるので、`i` 番目に読む値は `rdV ps t i`。Hash は読み終えたところまでに負の値を読んでいれば `rwPairs ps t`、
いなければ `ps` で、動いている `each` の数は 0 に戻る。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem none_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel) :
    ∃ st', table prwMs (k + 8) "none_rewrite" [.ref "Hash" pa, .int t] c st = (.ok (rwVal ps t), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ S2, denote (table prwMs (k + 7)) HashEwoPredRewrite.«none_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok (rwVal ps t), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
    rw [HashEwoPredRewrite.Code.«none_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp only [HashEwoPredRewrite.Code.«none_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := prwMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) prwMs_free (prwMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "none?") = "Enumerator#none?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ ∀ j < i, ¬ t < rdV ps t j
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i, i < ps.length ∧ (∀ j < i, ¬ t < rdV ps t j) ∧ t < rdV ps t i ∧
        ∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc)
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (prwMs_nodef _ (by simp)) (prwMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXBS (k := k + 2) (a := n0) (h := H1) (g := blockName "Enumerator#none?")
      (f := "none?") (b0 := true) (stopT := true) builtinEnumTarget_enumrNone (by decide)
      (prwMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _)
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
        simp only [RubyM.bind_run, var_run, bindO_ok]
        simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [evalBinOp_lt, liftE, bindO_ok]
        try left
        by_cases hneg : rdV ps t i < 0
        · simp only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, bindO_ok, var_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("m" == "kv") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 0), bindO_ok, dispatch_hash]
          have hlf : List.lookup "h" (List.filter (fun a => a.fst != "m" && a.fst != "kv") E1) = some (.ref "Hash" pa) := rfl
          simp only [show ("h" == "m") = false by decide, show ("h" == "kv") = false by decide, hlf, dispatch_hash]
          rw [hash_set_existing (st := ⟨_, s.out, s.heap, st.frames⟩) hgs (hashKeyIn_of_ok _ rfl)
            (hashLookup_rw_isSome _ hkey) (Value.int 0)]
          simp only [bindO_ok, St.setHeap, hashInsert_rw _ hkey]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap.set pa _, st.frames⟩) rfl (by rw [arrGet_set_ne hpq]; exact hq),
            arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hflag : rwFlag ps t (i + 1) = true := by rw [rwFlag_succ]; simp [hneg]
          have hgn : hashGet (s.heap.set pa (.hash (intPairs (rwPairs ps t)) d cc)) pa =
              some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc) := by
            rw [hflag]; simp [hashGet, hsl, curPs]
          refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.set (W := (· = pa)) rfl _, ?_, ?_, ?_⟩
          · intro es' d' c' hg'
            rw [hgs] at hg'
            simp only [Option.some.injEq, Prod.mk.injEq] at hg'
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
        · simp only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, RubyM.pure_run]
          simp only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
          simp only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
          simp only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp only [evalBinOp_gt, liftE, retToO, handleO, excO]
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
      simp only [Option.some.injEq, Prod.mk.injEq] at hg'
      exact hg'.2.2
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hpre⟩ | ⟨rfl, -, -, hB, ho, hfr, i, hi, hpre, hgt, cc, hg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · obtain ⟨hval, hend⟩ := rwVal_of_none (ps := ps) (t := t) (fun j hj => hpre j (by simpa [hel] using hj))
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval], ho, by rw [hend]; exact hg⟩
    · obtain ⟨hval, hend⟩ := rwVal_of_some hi hpre hgt
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨{ env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, by rw [hval]; rfl, ho, by rw [hend]; exact hg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoPredRewrite.«none_rewrite») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashEwoPredRewrite
