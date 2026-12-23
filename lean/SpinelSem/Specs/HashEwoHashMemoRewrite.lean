import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoHashMemoRewrite
import SpinelSem.Specs.HashEwoHashMemo
import SpinelSem.Specs.RangeArrEwoHashMemoRewrite

/-!
# tests/programs/hash_ewo_hash_memo_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoHashMemoRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoHashMemoRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoHashMemoRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoHashMemoRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_hash_memo_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoHashMemoRewrite.program =
      { stdout := "2\n3\n2\n0\n3\n-1\n0\n2\n4\nnil\n[[3, 4], {1 => 2, 0 => 3}]\nnil\n[[2, 9], {1 => 2}]\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.HashEwoHashMemo (hashEwoR_kv hashEwoR_kv2 hashGet_append2 HashKvHashMemoAt)
open SpinelSem.Specs.RangeArrEwoHashMemoRewrite (fits_fmod)

/-- hash_ewo_hash_memo_rewrite.rb のメソッド表。 -/
def hwMs : Methods := [HashEwoHashMemoRewrite.«hash_mod_until», HashEwoHashMemoRewrite.«hash_parity_seen_count»,
  HashEwoHashMemoRewrite.«hash_residues_index», HashEwoHashMemoRewrite.«hash_parity_last_find»]

theorem hwMs_free : EnumrFree hwMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hwMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#any?&", "Enumerator#count&",
      "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&", "Hash#[]=", "Hash#size", "Hash#[]",
      "Array#[]"]) :
    NoDef hwMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

/-!
### Hash の `each_with_object(m)` の Enumerator の `any?` で、キーの余りをキーにして memo の Hash に書いていく

`hash_mod_until(h, k, t)` は `m = {}` のあと
`h.each_with_object(m).any? { |kv, w| break nil if kv[1] < 0; w[kv[0] % k] = kv[1]; kv[1] > t }` を呼び、最後に `m.size` を返す。
余りは重なりうるので、同じ余りが2度来ると `hashInsert` は値だけを置き換える。memo の組は `setL [] (余り) (値) 0 i`
（`HashMemoRewriteLemmas`）で、組の数は余りの違うものの数 `distinctCnt`。受け手の Hash のキーがどれも違うことは前提に要らない。
-/

/-- **`hash_mod_until` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）と `0 < k`
について、`hash_mod_until(h, k, t)` は、組を先頭からキーを `k` で割った余りをキーにして値を memo の Hash に書いていき、値が負の組に
出会えばそれを書かずに（`break nil`）、値が `t` より大きい組に出会えばそれを書いてから止まり、memo の組の数（書いた組のキーの余りの
違うものの数 `distinctCnt`）を返す。どちらにも出会わなければ全部書く（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、
組の数が繰り返しの上限より小さいこと、`k` がモードに収まること。 -/
theorem hash_mod_until_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (k t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hk0 : 0 < k) (hkf : Fits c.mode k) (hfuel : es.length < c.fuel) :
    ∃ st', table hwMs (kk + 8) "hash_mod_until" [.ref "Hash" pa, .int k, .int t] c st =
      (.ok (firstStopVal es.length (fun j => decide (vf j < 0) || decide (vf j > t))
        (.int (distinctCnt (fun j => (kf j).fmod k) es.length : Nat))
        (fun j => .int (distinctCnt (fun j => (kf j).fmod k) (if vf j < 0 then j else j + 1) : Nat))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  let f : Nat → Int := fun j => (kf j).fmod k
  have hb : ∃ S2, denote (table hwMs (kk + 7)) HashEwoHashMemoRewrite.«hash_mod_until».body c
        { st with env := ["h", "k", "t"].zip [Value.ref "Hash" pa, .int k, .int t] } =
        (.ok (firstStopVal L (fun j => decide (vf j < 0) || decide (vf j > t)) (.int (distinctCnt f L : Nat))
          (fun j => .int (distinctCnt f (if vf j < 0 then j else j + 1) : Nat))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemoRewrite.Code.«hash_mod_until_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("k", Value.int k), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoHashMemoRewrite.Code.«hash_mod_until», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("k", Value.int k), ("t", Value.int t)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlh : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlh, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    have hqa : ¬ q = pa := by omega
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hwMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hwMs_free (hwMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf j > t)
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (vf j)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hwMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not hqa a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not hqa a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not hqa a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨q0, hi, rfl, rfl, hLq0, hq0g⟩ := hashEwoR_kv2 hk hR hp
        have hqq0 : q ≠ q0 := by
          have : q < H1.length := by simp [H1, H0, q]
          omega
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "kv") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok,
            dispatch_array, dispatch_hash]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok]
          have hlk : List.lookup "k" E1 = some (.int k) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [List.lookup, show ("k" == "w") = false by decide, show ("k" == "kv") = false by decide, hlk]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (Int.ne_of_gt hk0) (fits_fmod hk0 hkf _), liftE, bindO_ok]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j)) (fun j => .int (vf j)) 0 i)
              (.int ((kf i).fmod k)) (.int (vf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [dispatch_array]
          erw [arr_index_run rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [List.lookup, show ("t" == "w") = false by decide, show ("t" == "kv") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j)) (fun j => .int (vf j)) 0 i)
              (.int ((kf i).fmod k)) (.int (vf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add, f]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk' : t < vf i
            · simp [hit, hk']
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t < vf j
              · simp [hk'] at ht
              · simp [brk, hit]; omega)
    have hsz : ∀ (i : Nat) (H : Heap) (o : List String), memo i H →
        dispatch (table hwMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int (distinctCnt f i : Nat)), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm, length_setL_int]
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append2 _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, hu, ho, hfr, i, hi, hpre, hb, hh', hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ hu⟩
      rw [firstStopVal_of_none (fun j hj => hJn j hj)]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh'])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hb, ite_false]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho, hg0 _ (hu trivial)⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp -implicitDefEqProofs only [hb, ite_true]
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoHashMemoRewrite.«hash_mod_until») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `count` で、既定値 0 の memo の Hash で値の偶奇ごとに数える

`hash_parity_seen_count(h)` は `m = Hash.new(0)` のあと
`h.each_with_object(m).count { |kv, w| break -1 if kv[1] < 0; r = kv[1] % 2; w[r] += 1; w[r] > 1 }` を返す。memo のキー `r` の値は
それまでに値の偶奇が `r` の組を数えた数（`hitCnt`、`lookup_setL_cnt`）になる。
-/

/-- **`hash_parity_seen_count` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）について、
`hash_parity_seen_count(h)` は、値が負の組がなければ、値の偶奇が同じ組が前にもあった組（`lastHit` が見つかる組）の数を、あれば -1 を
（`break -1`）返す（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数が
モードに収まること。 -/
theorem hash_parity_seen_count_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hwMs (kk + 8) "hash_parity_seen_count" [.ref "Hash" pa] c st =
      (.ok (breakCntVal es.length (fun j => decide (vf j < 0))
        (fun j => (lastHit (fun j => (vf j).fmod 2) ((vf j).fmod 2) j).isSome) (fun _ => .int (-1))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  let f : Nat → Int := fun j => (vf j).fmod 2
  have hb : ∃ S2, denote (table hwMs (kk + 7)) HashEwoHashMemoRewrite.«hash_parity_seen_count».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => (lastHit f (f j) j).isSome)
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemoRewrite.Code.«hash_parity_seen_count_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashEwoHashMemoRewrite.Code.«hash_parity_seen_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa)] : Env) = E0 from rfl]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] (.int 0) 0]
    have hlh : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlh, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    have hqa : ¬ q = pa := by omega
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hwMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hwMs_free (hwMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => (lastHit f (f j) j).isSome
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (hitCnt f (f j) (j + 1))) 0 j, .int 0, 0)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] (.int 0) 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .int 0) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (hwMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.hashGet_of_not hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨q0, hi, rfl, rfl, hLq0, hq0g⟩ := hashEwoR_kv2 hk hR hp
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "kv") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          have hf2 : Fits c.mode ((vf i).fmod 2) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          have hfi : (vf i).fmod 2 = f i := rfl
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf2, liftE, bindO_ok, assign_run, hfi]
          let Eb : Env := ("r", .int (f i)) :: ("w", Value.ref "Hash" q) :: ("kv", Value.ref "Array" q0) :: E1
          have hEb : Env.set (("w", Value.ref "Hash" q) :: ("kv", Value.ref "Array" q0) :: E1) "r" (.int (f i)) = Eb := by
            simp [Eb, Env.set, E1, E0, List.filter, f]
          have hlw : List.lookup "w" Eb = some (.ref "Hash" q) := by simp [Eb, List.lookup]
          have hlr : List.lookup "r" Eb = some (.int (f i)) := by simp [Eb, List.lookup]
          simp -implicitDefEqProofs only [hEb, hlw, hlr, dispatch_hash]
          rw [hash_get (st := ⟨Eb, s.out, s.heap, st.frames⟩) hq (by rfl)]
          simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, lookup_setL_cnt]
          have hfa : Fits c.mode ((hitCnt f (f i) i : Int) + 1) :=
            fits_of_le_fits (hfit (i + 1) (by omega)) (by omega) (by have := hitCnt_le f (f i) i; omega)
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_add hfa, liftE, bindO_ok]
          rw [hash_set (st := ⟨Eb, s.out, s.heap, st.frames⟩) hq rfl]
          have hc : ((hitCnt f (f i) (i + 1) : Nat) : Int) = (hitCnt f (f i) i : Int) + 1 := by simp [hitCnt]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (hitCnt f (f j) (j + 1))) 0 i) (.int (f i)) (.int ((hitCnt f (f i) i : Int) + 1))) (.int 0) 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ, ← hc]; simp -implicitDefEqProofs only [Nat.zero_add]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, hlw, hlr, dispatch_hash]
          rw [hash_get (st := ⟨Eb, s.out, _, st.frames⟩) hm1 (by rfl)]
          simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, lookup_setL_cnt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hh' : hit i = decide (1 < hitCnt f (f i) (i + 1)) := by simp [hit, hitCnt_succ_gt_one]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, Eb, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, hm1⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ, hh']
            have hcast : ((1 : Int) < hitCnt f (f i) (i + 1)) ↔ 1 < hitCnt f (f i) (i + 1) := by omega
            by_cases hk' : 1 < hitCnt f (f i) (i + 1) <;> simp [hk', hcast])
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append2 _ _ hh)
    rcases hcase with ⟨m, rfl, -, hu, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j hj), hm]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoHashMemoRewrite.«hash_parity_seen_count») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `find_index` で、値の余りが全部そろった位置を探す

`hash_residues_index(h)` は `m = {}` のあと
`h.each_with_object(m).find_index { |kv, w| break nil if kv[1] < 0; w[kv[1] % 3] = kv[0]; w.size == 3 }` を返す。ブロックが読む
`w.size` は、それまでの組の値の余りの違うものの数（`length_setL_int`・`distinctCnt`）。
-/

/-- **`hash_residues_index` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）について、
`hash_residues_index(h)` は、値が負の組に出会う前に、先頭から `i` 番目までの組の値を 3 で割った余りが 3 通りそろえば位置 `i` を、
先に値が負の組に出会えば nil を（`break nil`）、どちらもなければ nil を返す（`breakIdxVal`）。出力は変えず、Hash は元のまま。前提は、
組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに収まること。 -/
theorem hash_residues_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hwMs (kk + 8) "hash_residues_index" [.ref "Hash" pa] c st =
      (.ok (breakIdxVal es.length (fun j => decide (vf j < 0))
        (fun j => decide (distinctCnt (fun j => (vf j).fmod 3) (j + 1) = 3))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  let f : Nat → Int := fun j => (vf j).fmod 3
  let brk : Nat → Bool := fun j => decide (vf j < 0)
  let hit : Nat → Bool := fun j => decide (distinctCnt f (j + 1) = 3)
  have hb : ∃ S2, denote (table hwMs (kk + 7)) HashEwoHashMemoRewrite.«hash_residues_index».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakIdxVal L brk hit), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemoRewrite.Code.«hash_residues_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashEwoHashMemoRewrite.Code.«hash_residues_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlh : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlh, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    have hqa : ¬ q = pa := by omega
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hwMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hwMs_free (hwMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (kf j)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < L ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (hwMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not hqa a4⟩) (fun i s e h => h)
      (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨q0, hi, rfl, rfl, hLq0, hq0g⟩ := hashEwoR_kv2 hk hR hp
        have hqq0 : q ≠ q0 := by
          have : q < H1.length := by simp [H1, H0, q]
          omega
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "kv") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          have hf3 : Fits c.mode ((vf i).fmod 3) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          have hfi : (vf i).fmod 3 = f i := rfl
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 3)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf3, liftE, bindO_ok, hfi]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array, lit_run (fits_zero' c.mode), bindO_ok]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, dispatch_hash]
          have hsz : ∀ E : Env, hashSendO q "size" [] ⟨E, s.out, s.heap.set q (.hash (hashInsert (setL []
              (fun j => .int (f j)) (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0), st.frames⟩ =
              (.ok (.int (distinctCnt f (i + 1))), ⟨E, s.out, s.heap.set q (.hash (hashInsert (setL []
                (fun j => .int (f j)) (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0), st.frames⟩) := by
            intro E
            have hq' := hm1
            simp -implicitDefEqProofs only [memo] at hq'
            simp [hashSendO, hq', length_setL_int]
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], hi, hJ,
              by simp [brk, hneg], ?_⟩
            by_cases he : distinctCnt f (i + 1) = 3
            · simp [hit, he]
            · simp [show ¬ ((distinctCnt f (i + 1) : Int) = 3) by omega] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases he : distinctCnt f (j + 1) = 3
              · simp [he] at ht
              · simp [brk, hit, he, hneg])
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append2 _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hiS, hpre, hb, hh'⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hb⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j hj)]
      exact ⟨_, rfl, ho, hg0 _ hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hb hh']
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hb]
      exact ⟨_, rfl, ho, hg0 _ (hu trivial)⟩
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashEwoHashMemoRewrite.«hash_residues_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `find` で、値の偶奇をキーにして memo の Hash を書き換えていく

`hash_parity_last_find(h, t)` は `m = {}` のあと
`h.each_with_object(m).find { |kv, w| break nil if kv[1] < 0; w[kv[1] % 2] = kv[0]; kv[1] > t }` を返す。見つけたときに返す組の
2つ目は memo の Hash そのもので、値の偶奇ごとに最後に書いた組のキーを持つ。
-/

/-- **`hash_parity_last_find` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）について、
`hash_parity_last_find(h, t)` は、組を先頭から値の偶奇（2 で割った余り）をキーにしてキーを memo の Hash に書いていき、値が負の組にも
`t` より大きい組にも出会わないか、先に値が負の組に出会えば（`break nil`）nil を返す。先に値が `t` より大きい `i` 番目の組に出会えば、
それを書いてから組 `[[kf i, vf i], memo]` を返す（`HashKvHashMemoAt`）。memo の組は、`i` 番目までの組を順に余りからキーへの対応として
`hashInsert` で書いたもの（同じ偶奇は後の組が置き換える。`lookup_setL_int`）。出力は変えず、Hash は元のまま。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem hash_parity_last_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j))) (hfuel : es.length < c.fuel) :
    ∃ r st', table hwMs (kk + 8) "hash_parity_last_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length, (decide (vf j < 0) || decide (vf j > t)) = false) ∨
          ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          HashKvHashMemoAt st'.heap r (kf i) (vf i)
            (setL [] (fun j => .int ((vf j).fmod 2)) (fun j => .int (kf j)) 0 (i + 1))) := by
  let L := es.length
  let f : Nat → Int := fun j => (vf j).fmod 2
  let stop : Nat → Bool := fun j => decide (vf j < 0) || decide (vf j > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ vf i < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        HashKvHashMemoAt H r (kf i) (vf i) (setL [] (fun j => .int (f j)) (fun j => .int (kf j)) 0 (i + 1))
  have hb : ∃ r S2, denote (table hwMs (kk + 7)) HashEwoHashMemoRewrite.«hash_parity_last_find».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) ∧ Spec r S2.heap := by
    rw [HashEwoHashMemoRewrite.Code.«hash_parity_last_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoHashMemoRewrite.Code.«hash_parity_last_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("h", Value.ref "Hash" pa), ("t", Value.int t)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlh : E1.lookup "h" = .ref "Hash" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlh, hlm]
    have hpq : pa < q := hashGet_lt_length hh
    have hqa : ¬ q = pa := by omega
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hwMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hwMs_free (hwMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    have hqL : q < H1.length := by simp [H1, H0, q]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (kf j)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        ∃ p q0, v = .ref "Array" p ∧ H1.length ≤ p ∧ H1.length ≤ q0 ∧
          arrGet s.heap p = some [.ref "Array" q0, .ref "Hash" q] ∧ arrGet s.heap q0 = some [.int (kf i), .int (vf i)] ∧
          memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ vf i < 0
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hwMs_nodef _ (by simp)) (hwMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (hwMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not hqa a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, q0, hv, hLp, hLq, h1, h2, h3⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, q0, hv, hLp, hLq, hu.arrGet (show ¬ p = pa by omega) h1,
          hu.arrGet (show ¬ q0 = pa by omega) h2, hu.hashGet_of_not hqa h3⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, q0, hi, rfl, hLp, hLq, hpg, hq0g⟩ := hashEwoR_kv hk hR
        have hqq0 : q ≠ q0 := by omega
        have hqp : q ≠ pp := by omega
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
        rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
        simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_zero' c.mode)]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "kv") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : vf i < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, rfl, hJ, hneg⟩⟩
        · left
          have hf2 : Fits c.mode ((vf i).fmod 2) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          have hfi : (vf i).fmod 2 = f i := rfl
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1), bindO_ok, dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf2, liftE, bindO_ok, hfi]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array, lit_run (fits_zero' c.mode), bindO_ok]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok, dispatch_hash]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          have hpg' : arrGet (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (kf j)) 0 i) (.int (f i)) (.int (kf i))) .nil 0)) pp = some [.ref "Array" q0, .ref "Hash" q] := by
            rw [arrGet_set_ne hqp]; exact hpg
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array]
          erw [arr_index_run rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [List.lookup, show ("t" == "w") = false by decide, show ("t" == "kv") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, hJ, hneg, ?_,
              pp, q0, rfl, hLp, hLq, hpg', hq0g', hm1⟩
            exact Decidable.byContradiction fun hc => by simp [hc] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk' : ¬ t < vf j := fun hc => by simp [hc] at ht
              simp [stop]; omega)
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append2 _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, hu, ho, hfr, i, hi, hpre, hn, hgt, p, q0, hv, -, -, h1, h2, h3⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, hu⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ hu, .inl ⟨rfl, .inl (fun j hj => hJn j hj)⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inr ⟨i, hi, hpre, hn, hgt, p, q0, q, hv, h1, h2, h3⟩⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, hg0 _ (hu trivial), .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hg, hspec⟩ := hb
  exact ⟨r, _, table_call (m := HashEwoHashMemoRewrite.«hash_parity_last_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoHashMemoRewrite
