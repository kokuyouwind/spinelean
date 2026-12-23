import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEwoHashMemo
import SpinelSem.Specs.RangeArrEwoHashMemo
import SpinelSem.Specs.HashEwoEwiWi

/-!
# tests/programs/hash_ewo_hash_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEwoHashMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEwoHashMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEwoHashMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEwoHashMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_ewo_hash_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEwoHashMemo.program =
      { stdout := "5\n3\n2\n0\n2\n-1\n0\n3\n2\n5\n[[3, 4], {0 => 1, 1 => 2, 2 => 3}]\nnil\n[[2, 9], {0 => 1, 1 => 2}]\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.RangeArrEwoHashMemo (memoPairs memoPairs_length memoPairs_succ memoPairs_lookup_zero)

/-- hash_ewo_hash_memo.rb のメソッド表。 -/
def hhMs : Methods := [HashEwoHashMemo.«hash_copy_until», HashEwoHashMemo.«hash_count_over_first_h»,
  HashEwoHashMemo.«hash_copy_index», HashEwoHashMemo.«hash_keys_find»]

theorem hhMs_free : EnumrFree hhMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hhMs_nodef (f : String)
    (hf : f ∈ ["Hash#each_with_object", "Hash#each_with_object&", "Enumerator#any?&", "Enumerator#count&",
      "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&", "Hash#[]=", "Hash#size", "Hash#[]",
      "Array#[]"]) :
    NoDef hhMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    with_unfolding_all rfl

/-!
### 受け手の Hash の組

受け手の Hash の `j` 番目の組は整数の組 `(kf j, vf j)`。`hash_ewo_pack_stopsETX` の `%each_pack` は `i` 番目に、組の新しい配列
`[kf i, vf i]` と memo の組の配列を渡す。
-/

/-- `hashEwoR` の組を整数のキーと値で読む。 -/
theorem hashEwoR_kv {es : List (Value × Value)} {kf vf : Nat → Int} {g : Value} {L0 i : Nat} {H : Heap} {v : Value}
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j))) (hR : hashEwoR es g L0 i H v) :
    ∃ p q, i < es.length ∧ v = .ref "Array" p ∧ L0 ≤ p ∧ L0 ≤ q ∧ arrGet H p = some [.ref "Array" q, g] ∧
      arrGet H q = some [.int (kf i), .int (vf i)] := by
  obtain ⟨p, q, kv, hkv, hv, hLp, hLq, hpg, hqg⟩ := hR
  obtain ⟨hi, hkv⟩ := List.getElem?_eq_some_iff.1 hkv
  rw [← hkv, hk i hi] at hqg
  exact ⟨p, q, hi, hv, hLp, hLq, hpg, hqg⟩

/-- `hashEwoR_kv` の、渡された配列 `[x0, x1]` を読んだ形。 -/
theorem hashEwoR_kv2 {es : List (Value × Value)} {kf vf : Nat → Int} {g : Value} {L0 i : Nat} {H : Heap} {p : Nat}
    {x0 x1 : Value} (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hR : hashEwoR es g L0 i H (.ref "Array" p)) (hp : arrGet H p = some [x0, x1]) :
    ∃ q, i < es.length ∧ x0 = .ref "Array" q ∧ x1 = g ∧ L0 ≤ q ∧ arrGet H q = some [.int (kf i), .int (vf i)] := by
  obtain ⟨p', q, hi, hv, -, hLq, hpg, hqg⟩ := hashEwoR_kv hk hR
  cases hv
  rw [hp] at hpg
  simp -implicitDefEqProofs only [Option.some.injEq, List.cons.injEq, and_true] at hpg
  exact ⟨q, hi, hpg.1, hpg.2, hLq, hqg⟩

theorem hashGet_append2 {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat} (o1 o2 : HeapObj)
    (hh : hashGet h a = some (es, d, m)) : hashGet (h ++ [o1] ++ [o2]) a = some (es, d, m) :=
  hashGet_append_left (hashGet_append_left hh)

/-!
### Hash の `each_with_object(m)` の Enumerator の `any?` で、組をキーのまま memo の Hash に写していく

`hash_copy_until(h, t)` は `m = {}` のあと `h.each_with_object(m).any? { |kv, w| break nil if kv[1] < 0; w[kv[0]] = kv[1]; kv[1] > t }`
を呼び、最後に `m.size` を返す。受け手の Hash のキー `kf j` がどれも違えば、memo の Hash は `i` 回目までに写した組を写した順に持つ
（`memoPairs kf vf i`）。memo の番地 `q` を書き換えてよい番地に、受け手の Hash の番地を回している間に耐える番地に入れる。
-/

/-- **`hash_copy_until` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、キーはどれも違う、回している `each` は
ない）について、`hash_copy_until(h, t)` は、組を先頭からキーのまま memo の Hash に写していき、値が負の組に出会えばそれを写さずに
（`break nil`）、値が `t` より大きい組に出会えばそれを写してから止まり、memo の組の数を返す。どちらにも出会わなければ全部写して
組の数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_copy_until_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hnd : ∀ i < es.length, ∀ j < i, kf j ≠ kf i) (hfuel : es.length < c.fuel) :
    ∃ st', table hhMs (kk + 8) "hash_copy_until" [.ref "Hash" pa, .int t] c st =
      (.ok (firstStopVal es.length (fun j => decide (vf j < 0) || decide (vf j > t)) (.int es.length)
        (fun j => .int (if vf j < 0 then j else j + 1))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  have hb : ∃ S2, denote (table hhMs (kk + 7)) HashEwoHashMemo.«hash_copy_until».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok (firstStopVal L (fun j => decide (vf j < 0) || decide (vf j > t)) (.int L)
          (fun j => .int (if vf j < 0 then j else j + 1))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemo.Code.«hash_copy_until_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoHashMemo.Code.«hash_copy_until», RubyM.bind_run, var_run]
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
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hhMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hhMs_free (hhMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf j > t)
    let memo : Nat → Heap → Prop := fun j H => hashGet H q = some (memoPairs kf (fun j => .int (vf j)) j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hhMs_nodef _ (by simp)) (hhMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hhMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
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
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (memoPairs kf (fun j => .int (vf j)) i)
              (.int (kf i)) (.int (vf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [dispatch_array]
          erw [arr_index_run rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [List.lookup, show ("t" == "w") = false by decide, show ("t" == "kv") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs kf (fun j => .int (vf j)) i)
              (.int (kf i)) (.int (vf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, memoPairs_succ kf (fun j => .int (vf j)) i (hnd i hi)]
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
        dispatch (table hhMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int i), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm]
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
      simp -implicitDefEqProofs only [hb, ite_false]; rfl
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
  exact ⟨_, table_call (m := HashEwoHashMemo.«hash_copy_until») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `count` で、ブロックが memo の Hash の数と 0 番を読む

`hash_count_over_first_h(h)` は `m = {}` のあと
`h.each_with_object(m).count { |kv, w| break -1 if kv[1] < 0; w[w.size] = kv[1]; kv[1] > w[0] }` を返す。`i` 回目の `w.size` は `i`
なので、memo は番号 `j` から `j` 番目の組の値への対応になり、`w[0]` は最初の組の値になる。
-/

/-- **`hash_count_over_first_h` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）に
ついて、`hash_count_over_first_h(h)` は、値が負の組がなければ、値が最初の組の値より大きい組の数を、あれば -1 を（`break -1`）返す
（`breakCntVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの整数がモードに
収まること。 -/
theorem hash_count_over_first_h_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (c : Ctx)
    (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hfuel : es.length < c.fuel) (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hhMs (kk + 8) "hash_count_over_first_h" [.ref "Hash" pa] c st =
      (.ok (breakCntVal es.length (fun j => decide (vf j < 0)) (fun j => decide (vf j > vf 0))
        (fun _ => .int (-1))), st') ∧ st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  have hb : ∃ S2, denote (table hhMs (kk + 7)) HashEwoHashMemo.«hash_count_over_first_h».body c
        { st with env := ["h"].zip [Value.ref "Hash" pa] } =
        (.ok (breakCntVal L (fun j => decide (vf j < 0)) (fun j => decide (vf j > vf 0))
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemo.Code.«hash_count_over_first_h_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa)]
    simp -implicitDefEqProofs only [HashEwoHashMemo.Code.«hash_count_over_first_h», RubyM.bind_run, var_run]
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
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hhMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hhMs_free (hhMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j < 0)
    let hit : Nat → Bool := fun j => decide (vf j > vf 0)
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (memoPairs (fun j => (j : Int)) (fun j => .int (vf j)) j, .nil, 0)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hhMs_nodef _ (by simp)) (hhMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (hhMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.hashGet_of_not hqa a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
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
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, HeapUpd.refl _ _, fun _ => ⟨ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi, rfl, hJ, by simp [brk, hneg]⟩⟩
        · left
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
          simp -implicitDefEqProofs only [dispatch_hash]
          have hsz : ∀ E : Env, hashSendO q "size" [] ⟨E, s.out, s.heap, st.frames⟩ =
              (.ok (.int i), ⟨E, s.out, s.heap, st.frames⟩) := by
            intro E
            have hq' : hashGet (⟨E, s.out, s.heap, st.frames⟩ : St).heap q = _ := hq
            simp [hashSendO, hq']
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : hashGet (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (vf j)) i)
              (.int i) (.int (vf i))) .nil 0)) q =
              some (memoPairs (fun j => (j : Int)) (fun j => .int (vf j)) (i + 1), .nil, 0) := by
            rw [hashGet_set_same hql, memoPairs_succ (fun j => (j : Int)) (fun j => .int (vf j)) i (fun j hj => by omega)]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (vf j)) i)
              (.int i) (.int (vf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array]
          erw [arr_index_run rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_one, bindO_ok, lit_run (fits_zero' c.mode)]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true]
          simp -implicitDefEqProofs only [dispatch_hash]
          rw [hash_get (st := ⟨_, _, _, _⟩) hm1 (by rfl)]
          simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, memoPairs_lookup_zero, Option.getD_some]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, hm1⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, hneg]
          · rw [hm, cntPos_succ]
            by_cases hk' : vf 0 < vf i <;> simp [hk', hit])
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
  exact ⟨_, table_call (m := HashEwoHashMemo.«hash_count_over_first_h») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `find_index` で、組をキーのまま memo の Hash に写していく

`hash_copy_index(h, u, t)` は `m = {}` のあと
`h.each_with_object(m).find_index { |kv, w| break nil if kv[1] > t; w[kv[0]] = kv[1]; kv[0] == u }` を呼び、`m.size` を返す。
`hash_copy_until` と同じ不変条件を `enumr_find_index_twoTXB` に渡す。
-/

/-- **`hash_copy_index` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、キーはどれも違う、回している `each` は
ない）について、`hash_copy_index(h, u, t)` は、組を先頭からキーのまま memo の Hash に写していき、値が `t` より大きい組に出会えば
それを写さずに（`break nil`）、キーが `u` の組に出会えばそれを写してから止まり、memo の組の数を返す。どちらにも出会わなければ全部
写して組の数を返す（`firstStopVal`）。出力は変えず、Hash は元のまま。前提は、組の数が繰り返しの上限より小さいこと、組の数までの
整数がモードに収まること。 -/
theorem hash_copy_index_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (u t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j)))
    (hnd : ∀ i < es.length, ∀ j < i, kf j ≠ kf i) (hfuel : es.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ es.length → Fits c.mode (j : Int)) :
    ∃ st', table hhMs (kk + 8) "hash_copy_index" [.ref "Hash" pa, .int u, .int t] c st =
      (.ok (firstStopVal es.length (fun j => decide (vf j > t) || decide (kf j = u)) (.int es.length)
        (fun j => .int (if vf j > t then j else j + 1))), st') ∧
      st'.out = st.out ∧ hashGet st'.heap pa = some (es, d, 0) := by
  let L := es.length
  have hb : ∃ S2, denote (table hhMs (kk + 7)) HashEwoHashMemo.«hash_copy_index».body c
        { st with env := ["h", "u", "t"].zip [Value.ref "Hash" pa, .int u, .int t] } =
        (.ok (firstStopVal L (fun j => decide (vf j > t) || decide (kf j = u)) (.int L)
          (fun j => .int (if vf j > t then j else j + 1))), S2) ∧ S2.out = st.out ∧
        hashGet S2.heap pa = some (es, d, 0) := by
    rw [HashEwoHashMemo.Code.«hash_copy_index_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("u", Value.int u), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoHashMemo.Code.«hash_copy_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("h", Value.ref "Hash" pa), ("u", Value.int u), ("t", Value.int t)] : Env) = E0 from rfl]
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
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hhMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hhMs_free (hhMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (vf j > t)
    let hit : Nat → Bool := fun j => decide (kf j = u)
    let memo : Nat → Heap → Prop := fun j H => hashGet H q = some (memoPairs kf (fun j => .int (vf j)) j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < L ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := hash_ewo_pack_stopsETX (B := True) (X := False) (W := fun j => j = q) (k := kk + 2) (b := n0) (a := pa)
      (L0 := H1.length) (c := c) (h := H1) (hhMs_nodef _ (by simp)) (hhMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (hhMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, _, _, _, hv, _, _, hg, _⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j hj)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not hqa a4⟩) (fun i s e h => h)
      (fun i s H ⟨a1, a2, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, a3, a4, a5, a6, hu.hashGet_of_not hqa a7⟩)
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
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "kv") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
        have hlu : List.lookup "u" E1 = some (.int u) := by simp [E1, E0, Env.set, List.lookup]
        simp -implicitDefEqProofs only [bindO_ok, hEf]
        simp -implicitDefEqProofs only [List.lookup, show ("t" == "w") = false by decide, show ("t" == "kv") = false by decide, hlt]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_gt, liftE, bindO_ok]
        by_cases hneg : t < vf i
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
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_one]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (memoPairs kf (fun j => .int (vf j)) i)
              (.int (kf i)) (.int (vf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          simp -implicitDefEqProofs only [dispatch_array]
          erw [arr_index_run rfl hq0g']
          simp -implicitDefEqProofs only [arrIndex_pair_zero, bindO_ok]
          simp -implicitDefEqProofs only [List.lookup, show ("u" == "w") = false by decide, show ("u" == "kv") = false by decide, hlu]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs kf (fun j => .int (vf j)) i)
              (.int (kf i)) (.int (vf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, memoPairs_succ kf (fun j => .int (vf j)) i (hnd i hi)]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], hi, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk' : kf i = u
            · simp [hit, hk']
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : kf j = u
              · simp [hk'] at ht
              · simp [brk, hit, hk']; omega)
    have hsz : ∀ (i : Nat) (H : Heap) (o : List String), memo i H →
        dispatch (table hhMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int i), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm]
    have hg0 : ∀ H, HeapUpd (fun j => j = q) H1 H → hashGet H pa = some (es, d, 0) :=
      fun H hu => hu.hashGet_of_not (by omega) (hashGet_append2 _ _ hh)
    rcases hcase with ⟨rfl, -, hu, ho, hfr, hJn, hq⟩ | ⟨i, rfl, -, -, hu, ho, hfr, hi, hpre, hb, hh', hq⟩ |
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
      simp -implicitDefEqProofs only [hb, ite_false]; rfl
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
  exact ⟨_, table_call (m := HashEwoHashMemo.«hash_copy_index») rfl rfl hb, ho, hg⟩

/-!
### Hash の `each_with_object(m)` の Enumerator の `find` で、キーを memo の Hash に足していく

`hash_keys_find(h, t)` は `m = {}` のあと `h.each_with_object(m).find { |kv, w| break nil if kv[1] < 0; w[w.size] = kv[0]; kv[1] > t }`
を返す。見つけたときに返す組の2つ目は memo の Hash そのものなので、その組は止まるまでに足した番号からキーへの対応になる。
-/

/-- `find` が返す組: 値 `r` は番地 `p` の配列 `[組, memo]` で、組は番地 `q0` の配列 `[k, v]`、memo は番地 `q` の Hash（組 `ms`、
既定値 nil）。 -/
def HashKvHashMemoAt (H : Heap) (r : Value) (k v : Int) (ms : List (Value × Value)) : Prop :=
  ∃ p q0 q, r = .ref "Array" p ∧ arrGet H p = some [.ref "Array" q0, .ref "Hash" q] ∧
    arrGet H q0 = some [.int k, .int v] ∧ hashGet H q = some (ms, .nil, 0)

/-- **`hash_keys_find` の仕様**: 番地 `pa` の Hash（`j` 番目の組は整数の組 `(kf j, vf j)`、回している `each` はない）について、
`hash_keys_find(h, t)` は、組を先頭から見てキーを番号をキーにして memo の Hash に足していき、値が負の組にも `t` より大きい組にも
出会わないか、先に値が負の組に出会えば（`break nil`）nil を返す。先に値が `t` より大きい `i` 番目の組に出会えば、そのキーを足してから
組 `[[kf i, vf i], memo]` を返す。memo の組は番号 `j`（`j ≤ i`）から `kf j` への対応。出力は変えず、Hash は元のまま。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem hash_keys_find_call (kk pa : Nat) (es : List (Value × Value)) (d : Value) (kf vf : Nat → Int) (t : Int)
    (c : Ctx) (st : St) (hh : hashGet st.heap pa = some (es, d, 0))
    (hk : ∀ j (hj : j < es.length), es[j] = (.int (kf j), .int (vf j))) (hfuel : es.length < c.fuel) :
    ∃ r st', table hhMs (kk + 8) "hash_keys_find" [.ref "Hash" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      hashGet st'.heap pa = some (es, d, 0) ∧
      ((r = .nil ∧ ((∀ j < es.length, (decide (vf j < 0) || decide (vf j > t)) = false) ∨
          ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ vf i < 0)) ∨
        ∃ i < es.length, (∀ j < i, (decide (vf j < 0) || decide (vf j > t)) = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
          HashKvHashMemoAt st'.heap r (kf i) (vf i) (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) (i + 1))) := by
  let L := es.length
  let stop : Nat → Bool := fun j => decide (vf j < 0) || decide (vf j > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < L, stop j = false) ∨ ∃ i < L, (∀ j < i, stop j = false) ∧ vf i < 0)) ∨
      ∃ i < L, (∀ j < i, stop j = false) ∧ ¬ vf i < 0 ∧ vf i > t ∧
        HashKvHashMemoAt H r (kf i) (vf i) (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) (i + 1))
  have hb : ∃ r S2, denote (table hhMs (kk + 7)) HashEwoHashMemo.«hash_keys_find».body c
        { st with env := ["h", "t"].zip [Value.ref "Hash" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ hashGet S2.heap pa = some (es, d, 0) ∧ Spec r S2.heap := by
    rw [HashEwoHashMemo.Code.«hash_keys_find_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [HashEwoHashMemo.Code.«hash_keys_find», RubyM.bind_run, var_run]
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
    obtain ⟨fs1, hewo, hA⟩ := hash_each_with_object_enumr (ms := hhMs) (k := kk + 5) (a := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hhMs_free (hhMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    have hqL : q < H1.length := by simp [H1, H0, q]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) j, .nil, 0)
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
      (L0 := H1.length) (c := c) (h := H1) (hhMs_nodef _ (by simp)) (hhMs_nodef _ (by simp))
      (by simp [n0, H0, q]) (by omega) hA.obj (hashGet_append2 _ _ hh) hfuel
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp [memoPairs]
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (hhMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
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
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run]
          simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true]
          simp -implicitDefEqProofs only [dispatch_hash]
          have hsz : ∀ E : Env, hashSendO q "size" [] ⟨E, s.out, s.heap, st.frames⟩ =
              (.ok (.int i), ⟨E, s.out, s.heap, st.frames⟩) := by
            intro E
            have hq' : hashGet (⟨E, s.out, s.heap, st.frames⟩ : St).heap q = _ := hq
            simp [hashSendO, hq']
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok]
          simp -implicitDefEqProofs only [List.lookup, beq_self_eq_true, show ("kv" == "w") = false by decide]
          simp -implicitDefEqProofs only [dispatch_array, lit_run (fits_zero' c.mode)]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [arr_index_run (st := ⟨_, s.out, s.heap, st.frames⟩) rfl hq0g, arrIndex_pair_zero]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [hash_set (st := ⟨_, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) i)
              (.int i) (.int (kf i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, memoPairs_succ (fun j => (j : Int)) (fun j => .int (kf j)) i (fun j hj => by omega)]
          have hq0g' : arrGet (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) i)
              (.int i) (.int (kf i))) .nil 0)) q0 = some [.int (kf i), .int (vf i)] := by
            rw [arrGet_set_ne hqq0]; exact hq0g
          have hpg' : arrGet (s.heap.set q (.hash (hashInsert (memoPairs (fun j => (j : Int)) (fun j => .int (kf j)) i)
              (.int i) (.int (kf i))) .nil 0)) pp = some [.ref "Array" q0, .ref "Hash" q] := by
            rw [arrGet_set_ne hqp]; exact hpg
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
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
  exact ⟨r, _, table_call (m := HashEwoHashMemo.«hash_keys_find») rfl rfl hb, ho, hg, hspec⟩

end SpinelSem.Specs.HashEwoHashMemo
