import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwiEwoFindPairs
import SpinelSem.HashEwiPackLemmas
import SpinelSem.EnumrFindBreakLemmas
import SpinelSem.PairReadLemmas
import SpinelSem.HashSliceConsContentsLemmas

/-!
# tests/programs/hash_ewi_ewo_find_pairs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwiEwoFindPairs.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwiEwoFindPairs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwiEwoFindPairs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwiEwoFindPairs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewi_ewo_find_pairs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwiEwoFindPairs.program =
      { stdout := "[[2, 9], 2]\nnil\nnil\n[[2, 9], 2]\nnil\nnil\n[[4, 3], 3]\n[[1, -1], -1]\n{1 => -1, 3 => 1, 2 => 9}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_ewi_ewo_find_pairs.rb のメソッド表。 -/
def fpMs : Methods := [HashEwiEwoFindPairs.«ewo_find», HashEwiEwoFindPairs.«ewi_find», HashEwiEwoFindPairs.«wi_find»]

theorem fpMs_free : EnumrFree fpMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem fpMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#find&", "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&",
      "Hash#each_with_index", "Hash#each_with_index&", "Hash#each", "Enumerator#with_index", "Enumerator#with_index&"]) :
    NoDef fpMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 見つけた組と memo・番号を読み戻す

`find` は組を分けずに `[組の配列, memo]`（`each_with_object`）・`[組の配列, 番号]`（`each_with_index`・`with_index(o)`）を
1つの値として返す。`readFound` はそれを `((キー, 値), memo か番号)` に読み戻す（`readPair` を2段）。ブロックは Hash を書き換えないので、
読み戻した組は呼び出しの前の Hash の組そのもの。
-/

/-- **`find` が返す `[[k, v], x]` を読み戻す**: 値が組の配列 `[kv, x]` で、`kv` も組の配列 `[k, v]` なら `((k, v), x)`。
ほかは `none`。 -/
def readFound (H : Heap) (v : Value) : Option ((Value × Value) × Value) :=
  (readPair H v).bind fun (kv, x) => (readPair H kv).map fun p => (p, x)

/-- `find` の戻り値の言い方: 見つからなければ nil、見つけたら `readFound` で読み戻すとその組。 -/
def FoundAs (H : Heap) (r : Value) : Option ((Value × Value) × Value) → Prop
  | none => r = .nil
  | some x => readFound H r = some x

/-- 前から順に調べて、`i` 番目で初めて `p` が真なら、`find?` はその要素。 -/
theorem find?_first {α : Type} {xs : List α} {p : α → Bool} {i : Nat} (hi : i < xs.length) (hp : p xs[i] = true)
    (hpre : ∀ j (hj : j < xs.length), j < i → p xs[j] = false) : xs.find? p = some xs[i] :=
  List.find?_eq_some_iff_getElem.2 ⟨hp, i, hi, rfl, fun j hj => by simp [hpre j (by omega) hj]⟩

/-- どの位置でも `p` が偽なら、`find?` は `none`。 -/
theorem find?_none_of {α : Type} {xs : List α} {p : α → Bool} (h : ∀ j (hj : j < xs.length), p xs[j] = false) :
    xs.find? p = none :=
  List.find?_eq_none.2 fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp [h j hj]

/-- **`ewo_find` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`ewo_find(h, t)` は、
値が `t` より大きい最初の組 `(k, v)` があれば、`[[k, v], t]` を返し（`readFound` で読み戻すと `((k, v), t)`）、なければ nil を返す
（`FoundAs`。組は `ps.find?` で決まる）。出力と Hash は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem ewo_find_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel) :
    ∃ r st', table fpMs (k + 8) "ewo_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) ∧
      FoundAs st'.heap r ((ps.find? (fun p => decide (p.2 > t))).map fun p => ((.int p.1, .int p.2), .int t)) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ r S2, denote (table fpMs (k + 7)) HashEwiEwoFindPairs.«ewo_find».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok r, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intEntries ps, d, 0) ∧
        FoundAs S2.heap r ((ps.find? (fun p => decide (p.2 > t))).map fun p => ((.int p.1, .int p.2), .int t)) := by
    rw [HashEwiEwoFindPairs.Code.«ewo_find_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwiEwoFindPairs.Code.«ewo_find», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := fpMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) fpMs_free (fpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ t < ps[j].2
    let TT : Value → St → Prop := fun v s => ∃ i, ∃ hi : i < ps.length, s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j (hj : j < ps.length), j < i → ¬ t < ps[j].2) ∧ t < ps[i].2 ∧
        ∃ p q, v = .ref "Array" p ∧ H1.length ≤ p ∧ H1.length ≤ q ∧
          arrGet s.heap p = some [.ref "Array" q, .int t] ∧ arrGet s.heap q = some [.int ps[i].1, .int ps[i].2]
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (fpMs_nodef _ (by simp)) (fpMs_nodef _ (by simp))
      id id hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    have hpaL : pa < H1.length := by simp [H1]; omega
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := k + 2) (a := n0) (h := H1)
      (fpMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h)
      (fun v s H ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hpg, hqg⟩ hu _ =>
        ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hu.arrGet (show ¬ p = pa by omega) hpg,
          hu.arrGet (show ¬ q = pa by omega) hqg⟩)
      (fun _ _ _ h _ _ => h.elim)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, hpre⟩ _ hR
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨p, q, kv, hkv, rfl, hLp, hLq, hpg, hq⟩ := hR
        simp -implicitDefEqProofs only [intEntries, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hkv
        subst hkv
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "m") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("m" == "m") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        try left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨i, hi, ho, by simp [restoreVars, E1, List.lookup], hpre, ?_, p, q, rfl, hLp, hLq, hpg, hq⟩
          by_cases hg : t < ps[i].2
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E1, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg] at ht)
    have hgH1 : hashGet H1 pa = some (intEntries ps, d, 0) := hashGet_append_left hh
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ |
      ⟨v, rfl, -, -, hB, i, hi, ho, hfr, hpre, hgt, p, q, rfl, -, -, hpg, hqg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hnone : ps.find? (fun p => decide (p.2 > t)) = none :=
        find?_none_of fun j hj => by simpa using hpre j hj (by simpa [hel] using hj)
      refine ⟨.nil, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd hu id hgH1, by simp [hnone, FoundAs]⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.find? (fun p => decide (p.2 > t)) = some ps[i] :=
        find?_first hi (by simpa using hgt) fun j hj hji => by simpa using hpre j hj hji
      refine ⟨_, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd (hB trivial) id hgH1, ?_⟩
      simp [hfind, FoundAs, readFound, readPair, hpg, hqg]
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hg, hres⟩ := hb
  exact ⟨r, _, table_call (m := HashEwiEwoFindPairs.«ewo_find») rfl rfl hb, ho, hg, hres⟩

/-- **`ewi_find` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`ewi_find(h)` は、
値が番号 `i`（0 から数える）より大きい最初の組 `(k, v)` があれば、`[[k, v], i]` を返し（`readFound` で読み戻すと `((k, v), i)`）、
なければ nil を返す（`FoundAs`。組と番号は `ps.zipIdx.find?` で決まる）。出力と Hash は変えない。前提は、組の数が繰り返しの上限より
小さく、番号が整数のモードに収まること。 -/
theorem ewi_find_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode j) :
    ∃ r st', table fpMs (k + 8) "ewi_find" [.ref "Hash" pa] c st = (.ok r, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) ∧
      FoundAs st'.heap r ((ps.zipIdx.find? (fun x => decide (x.1.2 > x.2))).map fun x => ((.int x.1.1, .int x.1.2), .int x.2)) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ r S2, denote (table fpMs (k + 7)) HashEwiEwoFindPairs.«ewi_find».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } = (.ok r, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intEntries ps, d, 0) ∧
        FoundAs S2.heap r ((ps.zipIdx.find? (fun x => decide (x.1.2 > x.2))).map fun x => ((.int x.1.1, .int x.1.2), .int x.2)) := by
    rw [HashEwiEwoFindPairs.Code.«ewi_find_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa)]
    have hE1 : ["h"].zip [Value.ref "Hash" pa] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwiEwoFindPairs.Code.«ewi_find», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_index_enumr (ms := fpMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) fpMs_free (fpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ (j : Int) < ps[j].2
    let TT : Value → St → Prop := fun v s => ∃ i, ∃ hi : i < ps.length, s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j (hj : j < ps.length), j < i → ¬ (j : Int) < ps[j].2) ∧ (i : Int) < ps[i].2 ∧
        ∃ p q, v = .ref "Array" p ∧ H1.length ≤ p ∧ H1.length ≤ q ∧
          arrGet s.heap p = some [.ref "Array" q, .int i] ∧ arrGet s.heap q = some [.int ps[i].1, .int ps[i].2]
    have hpack := hash_ewi_pack_stopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (fpMs_nodef _ (by simp)) (fpMs_nodef _ (by simp))
      id id hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel) (by simpa [hel] using hfit)
    have hpaL : pa < H1.length := by simp [H1]; omega
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := k + 2) (a := n0) (h := H1)
      (fpMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h)
      (fun v s H ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hpg, hqg⟩ hu _ =>
        ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hu.arrGet (show ¬ p = pa by omega) hpg,
          hu.arrGet (show ¬ q = pa by omega) hqg⟩)
      (fun _ _ _ h _ _ => h.elim)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, hpre⟩ _ hR
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨p, q, kv, hkv, rfl, hLp, hLq, hpg, hq⟩ := hR
        simp -implicitDefEqProofs only [intEntries, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hkv
        subst hkv
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
        try left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨i, hi, ho, by simp [restoreVars, E1, List.lookup], hpre, ?_, p, q, rfl, hLp, hLq, hpg, hq⟩
          by_cases hg : (i : Int) < ps[i].2
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E1, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg] at ht)
    have hgH1 : hashGet H1 pa = some (intEntries ps, d, 0) := hashGet_append_left hh
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ |
      ⟨v, rfl, -, -, hB, i, hi, ho, hfr, hpre, hgt, p, q, rfl, -, -, hpg, hqg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hnone : ps.zipIdx.find? (fun x => decide (x.1.2 > x.2)) = none :=
        find?_none_of fun j hj => by
          have hj' : j < ps.length := by simpa using hj
          simpa [List.getElem_zipIdx] using hpre j hj' (by simpa [hel] using hj')
      refine ⟨.nil, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd hu id hgH1, by simp [hnone, FoundAs]⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.zipIdx.find? (fun x => decide (x.1.2 > x.2)) = some (ps[i], i) := by
        have := find?_first (xs := ps.zipIdx) (p := fun x => decide (x.1.2 > x.2)) (i := i) (by simpa using hi)
          (by simpa [List.getElem_zipIdx] using hgt)
          (fun j hj hji => by simpa [List.getElem_zipIdx] using hpre j (by simpa using hj) hji)
        simpa [List.getElem_zipIdx] using this
      refine ⟨_, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd (hB trivial) id hgH1, ?_⟩
      simp [hfind, FoundAs, readFound, readPair, hpg, hqg]
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hg, hres⟩ := hb
  exact ⟨r, _, table_call (m := HashEwiEwoFindPairs.«ewi_find») rfl rfl hb, ho, hg, hres⟩

/-- **`wi_find` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、動いている `each` がない（数が 0）とき、`wi_find(h, o)` は、
値が番号 `o + i`（`o` から数える）と等しい最初の組 `(k, v)` があれば、`[[k, v], o + i]` を返し（`readFound` で読み戻すと
`((k, v), o + i)`）、なければ nil を返す（`FoundAs`。組と番号は `ps.zipIdx.find?` で決まる）。出力と Hash は変えない。前提は、組の数が
繰り返しの上限より小さく、番号が整数のモードに収まること。 -/
theorem wi_find_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (o : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intEntries ps, d, 0)) (hfuel : ps.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ ps.length → Fits c.mode (o + j)) :
    ∃ r st', table fpMs (k + 8) "wi_find" [.ref "Hash" pa, .int o] c st = (.ok r, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (intEntries ps, d, 0) ∧
      FoundAs st'.heap r ((ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2))).map fun x => ((.int x.1.1, .int x.1.2), .int (o + x.2))) := by
  have hel : (intEntries ps).length = ps.length := by simp [intEntries]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ r S2, denote (table fpMs (k + 7)) HashEwiEwoFindPairs.«wi_find».body c
        { st with env := ["h", "o"].zip [Value.ref "Hash" pa, .int o] } = (.ok r, S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intEntries ps, d, 0) ∧
        FoundAs S2.heap r ((ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2))).map fun x => ((.int x.1.1, .int x.1.2), .int (o + x.2))) := by
    rw [HashEwiEwoFindPairs.Code.«wi_find_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("o", Value.int o)]
    have hE1 : ["h", "o"].zip [Value.ref "Hash" pa, .int o] = E1 := rfl
    simp -implicitDefEqProofs only [HashEwiEwoFindPairs.Code.«wi_find», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlo : List.lookup "o" E1 = some (.int o) := rfl
    simp -implicitDefEqProofs only [Env.lookup, hlh, bindO_ok]
    obtain ⟨fs1, heach, hf1, hr1, hm1⟩ := hash_each_enumr (ms := fpMs) (k := k + 5) (a := pa) (c := c)
      (st := { st with env := E1 }) fpMs_free (fpMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp -implicitDefEqProofs only [bindO_ok, hlo]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := fpMs) (k := k + 5) (b := n0) (off := o) (c := c)
      (st := { st with env := E1, heap := H1 }) fpMs_free (fpMs_nodef _ (by simp))
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    erw [hwi]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 = o + j
    let TT : Value → St → Prop := fun v s => ∃ i, ∃ hi : i < ps.length, s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j (hj : j < ps.length), j < i → ¬ ps[j].2 = o + j) ∧ ps[i].2 = o + i ∧
        ∃ p q, v = .ref "Array" p ∧ H2.length ≤ p ∧ H2.length ≤ q ∧
          arrGet s.heap p = some [.ref "Array" q, .int (o + i)] ∧ arrGet s.heap q = some [.int ps[i].1, .int ps[i].2]
    have hpack := hash_wi_chunkStopsETX (B := True) (X := False) (W := fun _ => False) (k := k + 2) (a := w) (b := n0)
      (ha := pa) (L0 := H2.length) (off := o) (c := c) (h := H2) fpMs_free (fpMs_nodef _ (by simp)) id id
      (fieldsGet_append_list hf1 _) hr1 hm1 (hashGet_append_left (hashGet_append_left hh)) (by simpa [hel] using hfuel)
      (by simpa [hel] using hfit)
    have hpaL : pa < H2.length := by simp [H2, H1]; omega
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := k + 2) (a := w) (h := H2)
      (fpMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact ⟨hW0.wiRecv, Nat.le_refl _⟩) hpack
      Y { env := E1, out := st.out, heap := H2, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h) (fun i s H h _ => h) (fun i s e h => h)
      (fun v s H ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hpg, hqg⟩ hu _ =>
        ⟨i, hi, ho, hfr, hpre, hgt, p, q, hv, hLp, hLq, hu.arrGet (show ¬ p = pa by omega) hpg,
          hu.arrGet (show ¬ q = pa by omega) hqg⟩)
      (fun _ _ _ h _ _ => h.elim)
      ⟨rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, hpre⟩ _ hR
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨p, _, rfl, hLp, hpg, q, kv, hkv, rfl, hLq, hq⟩ := hR
        simp -implicitDefEqProofs only [intEntries, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hkv
        subst hkv
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "i") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, List.lookup, show ("i" == "i") = true from rfl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
        try left
        refine ⟨_, _, rfl, rfl, by simp [hfr], HeapUpd.refl _ _, ?_, ?_⟩
        · intro ht
          refine ⟨i, hi, ho, by simp [restoreVars, E1, List.lookup], hpre, ?_, p, q, rfl, hLp, hLq, hpg, hq⟩
          by_cases hg : ps[i].2 = o + i
          · exact hg
          · simp [hg, Value.truthy] at ht
        · intro ht
          refine ⟨ho, by simp [restoreVars, E1, List.lookup], fun j hj hji => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
          · exact hpre j hj hji
          · intro hg
            simp [hg] at ht)
    have hgH1 : hashGet H2 pa = some (intEntries ps, d, 0) := hashGet_append_left (hashGet_append_left hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hpre⟩ |
      ⟨v, rfl, -, -, hB, i, hi, ho, hfr, hpre, hgt, p, q, rfl, -, -, hpg, hqg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hnone : ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2)) = none :=
        find?_none_of fun j hj => by
          have hj' : j < ps.length := by simpa using hj
          simpa [List.getElem_zipIdx] using hpre j hj' (by simpa [hel] using hj')
      refine ⟨.nil, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd hu id hgH1, by simp [hnone, FoundAs]⟩
    · have hcb := callBlockO_ok (st := ⟨E1, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      have hfind : ps.zipIdx.find? (fun x => decide (x.1.2 = o + x.2)) = some (ps[i], i) := by
        have := find?_first (xs := ps.zipIdx) (p := fun x => decide (x.1.2 = o + x.2)) (i := i) (by simpa using hi)
          (by simpa [List.getElem_zipIdx] using hgt)
          (fun j hj hji => by simpa [List.getElem_zipIdx] using hpre j (by simpa using hj) hji)
        simpa [List.getElem_zipIdx] using this
      refine ⟨_, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ho,
        hashGet_upd (hB trivial) id hgH1, ?_⟩
      simp [hfind, FoundAs, readFound, readPair, hpg, hqg]
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, ho, hg, hres⟩ := hb
  exact ⟨r, _, table_call (m := HashEwiEwoFindPairs.«wi_find») rfl rfl hb, ho, hg, hres⟩

end SpinelSem.Specs.HashEwiEwoFindPairs
