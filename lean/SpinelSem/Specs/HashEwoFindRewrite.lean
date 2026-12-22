import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoFindRewrite
import SpinelSem.Specs.HashEwoRewriteMore
import SpinelSem.EnumrFindBreakLemmas

/-!
# tests/programs/hash_ewo_find_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoFindRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoFindRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoFindRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoFindRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_find_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoFindRewrite.program =
      { stdout := "nil\n{1 => -1, 3 => 1, 2 => 0}\n[[2, 9], 2]\n{3 => 1, 2 => 9, 1 => -1}\n[[3, 5], 2]\n{1 => -1, 2 => 0, 3 => 5}\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.HashEwoTwo (intPairs)
open SpinelSem.Specs.HashConsRewrite (hash_set_existing)
open SpinelSem.Specs.HashEwoPredRewrite (rwPairs curPs rwFlag rdV rwFirst rwEnd curPs_length rwFlag_succ curPs_getElem?
  hashInsert_rw hashLookup_rw_isSome)
open SpinelSem.Specs.HashEwoRewriteMore (rwFirst_of_none rwFirst_of_some)

/-- hash_ewo_find_rewrite.rb のメソッド表。 -/
def frMs : Methods := [HashEwoFindRewrite.«find_rewrite»]

theorem frMs_free : EnumrFree frMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem frMs_nodef (f : String)
    (hf : f ∈ ["Enumerator#find&", "Hash#each_with_object", "Hash#each_with_object&", "Enumerator#%each_pack&"]) :
    NoDef frMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 回している最中に、まだ読んでいない組の値を書き換える `find`

ブロックは `Specs.HashEwoRewriteMore` と同じ `h[m] = 0 if kv[1] < 0; kv[1] > m`。`t` は Hash の既にあるキーで、負の値の組に出会うと
キー `t` の値を 0 に書き換える。`i` 番目に読む値 `rdV ps t i` と、読む値が `t` より大きい最初の組の位置 `rwFirst ps t` は
`Specs.HashEwoPredRewrite` と同じ。`%each_pack` は `hash_ewo_pack_stopsETXS`、`find` は `enumr_find_TXBS`。`find` は組を分けずに
`[組の配列, memo]` を1つの値としてブロックに渡し、見つけたらその値を返す。
-/

/-- `find_rewrite` の値（ヒープ `H` の上で）: 読む値が `t` より大きい最初の組 `i` があれば、`[[キー, 読んだ値], t]` の配列
（`i` 番目の組のキーと `rdV ps t i`）、なければ nil。 -/
def RwFindRes (ps : List (Int × Int)) (t : Int) (H : Heap) (v : Value) : Prop :=
  match rwFirst ps t with
  | none => v = .nil
  | some i => ∃ p q kv, ps[i]? = some kv ∧ v = .ref "Array" p ∧ arrGet H p = some [.ref "Array" q, .int t] ∧
      arrGet H q = some [.int kv.1, .int (rdV ps t i)]

/-- **`find_rewrite` の仕様**: 番地 `pa` の Hash の組が整数の組の列 `ps` で、キー `t` があり、動いている `each` がない（数が 0）とき、
`find_rewrite(h, t)` は、組を順に読み、読む値が `t` より大きい最初の組があれば、その組のキーと読んだ値の配列と memo `t` の配列
`[[キー, 値], t]` を、なければ nil を返す（`RwFindRes`）。負の値を読んだらキー `t` の値を 0 に書き換えるので、`i` 番目に読む値は
`rdV ps t i`。Hash は読み終えたところまでに負の値を読んでいれば `rwPairs ps t`、いなければ `ps` で、動いている `each` の数は 0 に戻る。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem find_rewrite_call (k pa : Nat) (ps : List (Int × Int)) (d : Value) (t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap pa = some (intPairs ps, d, 0)) (hkey : ∃ q ∈ ps, q.1 = t) (hfuel : ps.length < c.fuel) :
    ∃ r st', table frMs (k + 8) "find_rewrite" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧ RwFindRes ps t st'.heap r ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
  have hel : (intPairs ps).length = ps.length := by simp [intPairs]
  have hpl : pa < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hb : ∃ r S2, denote (table frMs (k + 7)) HashEwoFindRewrite.«find_rewrite».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" pa, .int t] } = (.ok r, S2) ∧ RwFindRes ps t S2.heap r ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (intPairs (curPs ps t (rwFlag ps t (rwEnd ps t))), d, 0) := by
    rw [HashEwoFindRewrite.Code.«find_rewrite_eq»]
    let E1 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int t)]
    have hE1 : ["h", "k"].zip [Value.ref "Hash" pa, .int t] = E1 := rfl
    simp only [HashEwoFindRewrite.Code.«find_rewrite», RubyM.bind_run, var_run, hE1]
    have hlh : List.lookup "h" E1 = some (.ref "Hash" pa) := rfl
    have hlk : List.lookup "k" E1 = some (.int t) := rfl
    simp only [Env.lookup, hlh, hlk, bindO_ok]
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := frMs) (k := k + 5) (a := pa) (g := .int t) (c := c)
      (st := { st with env := E1 }) frMs_free (frMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [hewo]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t i)), d, cc)) ∧ ∀ j < i, ¬ t < rdV ps t j
    let TT : Value → St → Prop := fun v s => ∃ i, s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < ps.length ∧ (∀ j < i, ¬ t < rdV ps t j) ∧ t < rdV ps t i ∧
        (∃ cc, hashGet s.heap pa = some (intPairs (curPs ps t (rwFlag ps t (i + 1))), d, cc)) ∧
        ∃ p q kv, ps[i]? = some kv ∧ v = .ref "Array" p ∧ H1.length ≤ p ∧ H1.length ≤ q ∧
          arrGet s.heap p = some [.ref "Array" q, .int t] ∧ arrGet s.heap q = some [.int kv.1, .int (rdV ps t i)]
    have hpack := hash_ewo_pack_stopsETXS (B := True) (X := False) (W := (· = pa)) (k := k + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (frMs_nodef _ (by simp)) (frMs_nodef _ (by simp))
      (show ¬ n0 = pa by omega) rfl hA.obj (hashGet_append_left hh) (by simpa [hel] using hfuel)
    have hpaL : pa < H1.length := by simp [H1]; omega
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXBS (k := k + 2) (a := n0) (h := H1)
      (frMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _)
      (HashShape.refl _ _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT (fun _ _ => False) rfl
      (fun i s e h => h)
      (fun i s H ⟨ho, hfr, ⟨cc, hg⟩, hpre⟩ _ htr => ⟨ho, hfr, htr _ _ _ hg, hpre⟩)
      (fun i s e h => h)
      (fun v s H ⟨i, ho, hfr, hi, hpre, hgt, ⟨cc, hg⟩, p, q, kv, hkv, hv, hLp, hLq, hpg, hqg⟩ hu htr _ =>
        ⟨i, ho, hfr, hi, hpre, hgt, htr _ _ _ hg, p, q, kv, hkv, hv, hLp, hLq, hu.arrGet (show ¬ p = pa by omega) hpg,
          hu.arrGet (show ¬ q = pa by omega) hqg⟩)
      (fun _ _ _ h _ _ _ => h.elim)
      ⟨rfl, rfl, ⟨0, by simpa [rwFlag, curPs] using hashGet_append_left (ys := [.fields fs1]) hh⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i hil s v ⟨ho, hfr, ⟨cc, hgs⟩, hpre⟩ _ hR
        have hi : i < ps.length := by simpa [hel] using hil
        obtain ⟨p, q, kv, es, d', c', hkv, rfl, hLp, hLq, hpg, hq, hg'⟩ := hR
        rw [hgs] at hg'
        simp only [Option.some.injEq, Prod.mk.injEq] at hg'
        obtain ⟨rfl, -, -⟩ := hg'
        rw [curPs_getElem? hi] at hkv
        cases hkv
        have hsl : pa < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        have hpq : pa ≠ q := by omega
        have hpp : pa ≠ p := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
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
            refine ⟨i, ho, by simp [restoreVars, E1, List.lookup], hi, hpre, ?_, ⟨cc, hgn⟩, p, q, ps[i], List.getElem?_eq_getElem hi, rfl, hLp, hLq,
              by rw [arrGet_set_ne hpp]; exact hpg, by rw [arrGet_set_ne hpq]; exact hq⟩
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
            refine ⟨i, ho, by simp [restoreVars, E1, List.lookup], hi, hpre, ?_, ⟨cc, by rw [hflag]; exact hgs⟩, p, q, ps[i], List.getElem?_eq_getElem hi, rfl,
              hLp, hLq, hpg, hq⟩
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
    rcases hcase with ⟨rfl, -, -, hsr, ho, hfr, ⟨cc, hg⟩, hpre⟩ |
      ⟨v, rfl, -, -, hB, i, ho, hfr, hi, hpre, hgt, ⟨cc, hg⟩, p, q, kv, hkv, rfl, -, -, hpg, hqg⟩ |
      ⟨_, _, _, -, hq, -⟩ | ⟨_, _, -, -, hq, -⟩
    · obtain ⟨hval, hend⟩ := rwFirst_of_none (ps := ps) (t := t) (fun j hj => hpre j (by simpa [hel] using hj))
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      rw [hel] at hg
      have h0 := hfin _ hsr _ _ hg
      subst h0
      refine ⟨.nil, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, by simp [RwFindRes, hval], ho,
        by rw [hend]; exact hg⟩
    · obtain ⟨hval, hend⟩ := rwFirst_of_some hi hpre hgt
      have hcb := callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      have h0 := hfin _ (hB trivial).2 _ _ hg
      subst h0
      refine ⟨_, { env := E1, out := s'.out, heap := s'.heap, frames := st.frames }, rfl, ?_, ho, by rw [hend]; exact hg⟩
      simp only [RwFindRes, hval]
      exact ⟨p, q, kv, hkv, rfl, hpg, hqg⟩
    · exact hq.elim
    · exact hq.elim
  obtain ⟨r, S2, hb, hres, ho, hg⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoFindRewrite.«find_rewrite») rfl rfl hb, hres, ho, hg⟩


end SpinelSem.Specs.HashEwoFindRewrite
