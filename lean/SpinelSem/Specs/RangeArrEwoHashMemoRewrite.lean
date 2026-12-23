import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeArrEwoHashMemoRewrite
import SpinelSem.Specs.RangeArrEwoHashMemo
import SpinelSem.HashMemoRewriteLemmas

/-!
# tests/programs/range_arr_ewo_hash_memo_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeArrEwoHashMemoRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeArrEwoHashMemoRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeArrEwoHashMemoRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeArrEwoHashMemoRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_arr_ewo_hash_memo_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeArrEwoHashMemoRewrite.program =
      { stdout := "3\n3\n0\n0\n3\n-1\n0\n4\nnil\nnil\n[9, {1 => 9, 0 => 4}]\nnil\nnil\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.EnumrAllNoneBreak (firstStopVal firstStopVal_of_none firstStopVal_of_some breakIdxVal
  breakIdxVal_none breakIdxVal_hit breakIdxVal_brk)
open SpinelSem.Specs.ArrHashSliceConsCountIndexBreak (cntPos cntPos_succ breakCntVal breakCntVal_none breakCntVal_brk)
open SpinelSem.Specs.EwoTwoApply (ewoR_get)

/-- range_arr_ewo_hash_memo_rewrite.rb のメソッド表。 -/
def hrMs : Methods := [RangeArrEwoHashMemoRewrite.«range_mod_until», RangeArrEwoHashMemoRewrite.«parity_seen_count»,
  RangeArrEwoHashMemoRewrite.«all_residues_index», RangeArrEwoHashMemoRewrite.«parity_last_find»]

theorem hrMs_free : EnumrFree hrMs := by
  intro f hf
  simp -implicitDefEqProofs only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hrMs_nodef (f : String)
    (hf : f ∈ ["Array#each_with_object", "Range#each_with_object", "Enumerator#any?&", "Enumerator#count&",
      "Enumerator#find_index&", "Enumerator#find&", "Enumerator#%each_pack&", "Hash#[]=", "Hash#size", "Hash#[]"]) :
    NoDef hrMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `x % k`（`0 < k`）の値はモードに収まる。 -/
theorem fits_fmod {m : IntMode} {k : Int} (hk : 0 < k) (hkf : Fits m k) (x : Int) : Fits m (x.fmod k) :=
  fits_of_le_fits hkf (Int.fmod_nonneg_of_pos x hk) (Int.le_of_lt (Int.fmod_lt_of_pos x hk))

/-!
### Range の `each_with_object(m)` の Enumerator の `any?` で、余りをキーにして memo の Hash に書いていく

`range_mod_until(lo, up, k, t)` は `m = {}` のあと
`(lo..up).each_with_object(m).any? { |x, w| break nil if x < 0; w[x % k] = x; x > t }` を呼び、最後に `m.size` を返す。
キーの余りは `k` 個ごとに同じものに戻るので、2巡目からは `hashInsert` が値だけを置き換える。memo の組は
`setL [] (余り) (値) 0 i`（`HashMemoRewriteLemmas`）で、組の数は `distinctCnt_fmod` で `i` と `k` の小さいほうになる。
-/

/-- **`range_mod_until` の仕様**: `range_mod_until(lo, up, k, t)`（`0 < k`）は、Range `lo..up` の値を先頭から `k` で割った余りを
キーにして memo の Hash に書いていき、負の値に出会えばそれを書かずに（`break nil`）、`t` より大きい値に出会えばそれを書いてから
止まり、memo の組の数（書いた値の数と `k` の小さいほう）を返す。どちらにも出会わなければ全部書く。出力は変えない。前提は、要素の数が
繰り返しの上限より小さいこと、`k` がモードに収まること。 -/
theorem range_mod_until_call (kk : Nat) (lo up k t : Int) (c : Ctx) (st : St) (hk : 0 < k) (hkf : Fits c.mode k)
    (hfuel : rangeLen lo up false < c.fuel) :
    ∃ st', table hrMs (kk + 8) "range_mod_until" [.int lo, .int up, .int k, .int t] c st =
      (.ok (firstStopVal (rangeLen lo up false) (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t))
        (.int (min (rangeLen lo up false) k.toNat : Nat))
        (fun j => .int (min (if lo + (j : Int) < 0 then j else j + 1) k.toNat : Nat))), st') ∧
      st'.out = st.out := by
  let L := rangeLen lo up false
  let f : Nat → Int := fun j => (lo + j).fmod k
  have hb : ∃ S2, denote (table hrMs (kk + 7)) RangeArrEwoHashMemoRewrite.«range_mod_until».body c
        { st with env := ["lo", "up", "k", "t"].zip [Value.int lo, .int up, .int k, .int t] } =
        (.ok (firstStopVal L (fun j => decide (lo + (j : Int) < 0) || decide (lo + (j : Int) > t))
          (.int (min L k.toNat : Nat))
          (fun j => .int (min (if lo + (j : Int) < 0 then j else j + 1) k.toNat : Nat))), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemoRewrite.Code.«range_mod_until_eq»]
    let E0 : Env := [("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k), ("t", Value.int t)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemoRewrite.Code.«range_mod_until», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith,
      show ([("lo", Value.int lo), ("up", Value.int up), ("k", Value.int k), ("t", Value.int t)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlo : E1.lookup "lo" = .int lo := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hup : E1.lookup "up" = .int up := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlo, hup, hlm, bindO_ok, rangeM_run]
    obtain ⟨fs1, hewo, hA⟩ := range_each_with_object_enumr (ms := hrMs) (k := kk + 5) (lo := lo) (up := up) (x := false)
      (g := .ref "Hash" q) (c := c) (st := { st with env := E1, heap := H0 }) hrMs_free (hrMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "any?") = "Enumerator#any?" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (lo + (j : Int) < 0)
    let hit : Nat → Bool := fun j => decide (lo + (j : Int) > t)
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (lo + j)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : St → Prop := fun s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true ∧ memo (i + 1) s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < L, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true ∧
        memo i s.heap
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (range_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (p := H1.length) (c := c) (h := H1)
        hrMs_free (by simp [n0, H0, q]) hA.obj hfuel)))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_pred_twoTXB (k := kk + 2) (a := n0) (h := H1) (g := blockName "Enumerator#any?")
      (f := "any?") (b0 := false) (stopT := true) builtinEnumTarget_enumrAny (by decide)
      (hrMs_nodef _ (by simp [blockName])) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩)
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun s e h => h)
      (fun s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      (fun e s H ⟨a1, a2, i, a3, a4, a5, a6, a7⟩ hu _ => ⟨a1, a2, i, a3, a4, a5, a6, hu.hashGet_of_not id a7⟩)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hiL : i < L := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : lo + (i : Int) < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hiL, rfl, hJ, by simp [brk, hneg], hq⟩⟩
        · left
          have hlk : List.lookup "k" E1 = some (.int k) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide,
            show ("k" == "w") = false by decide, show ("k" == "x") = false by decide, hlk]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (Int.ne_of_gt hk) (fits_fmod hk hkf _), liftE, bindO_ok,
            List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int (lo + i)) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j)) (fun j => .int (lo + j)) 0 i)
              (.int ((lo + i).fmod k)) (.int (lo + i))) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add, f]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hiL, hJ,
              by simp [brk, hneg], ?_, hm1⟩
            by_cases hk' : t < lo + (i : Int)
            · simp [hit, hk']
            · simp [hk'] at ht
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · by_cases hk' : t < lo + (j : Int)
              · simp [hk'] at ht
              · simp [brk, hit]; omega)
    have hsz : ∀ (i : Nat) (H : Heap) (o : List String), memo i H →
        dispatch (table hrMs (kk + 7)) (.ref "Hash" q) "size" [] c ⟨E1, o, H, st.frames⟩ =
          (.ok (.int (min i k.toNat : Nat)), ⟨E1, o, H, st.frames⟩) := by
      intro i H o hm
      rw [dispatch_hash]; simp [hashSendO, show hashGet H q = _ from hm, length_setL_int, f, distinctCnt_fmod hk]
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, hq⟩ | ⟨rfl, -, -, -, ho, hfr, i, hi, hpre, hb, hh, hq⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w, rfl, -, ⟨ho, hfr, i, hi, he, hpre, hb, hq⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_none (fun j hj => hJn j (by simpa using hj))]
      simp [L]
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hh])]
      simp -implicitDefEqProofs only [brk, decide_eq_false_iff_not] at hb
      simp -implicitDefEqProofs only [hb, ite_false]
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      simp -implicitDefEqProofs only [bindO_ok, hlm]
      erw [hsz _ _ _ hq]
      refine ⟨⟨E1, s'.out, s'.heap, st.frames⟩, ?_, ho⟩
      rw [firstStopVal_of_some hi hpre (by simp [hb])]
      simp -implicitDefEqProofs only [brk, decide_eq_true_eq] at hb
      simp -implicitDefEqProofs only [hb, ite_true]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeArrEwoHashMemoRewrite.«range_mod_until») rfl rfl hb, ho⟩


/-!
### 配列の `each_with_object(m)` の Enumerator の `count` で、既定値 0 の memo の Hash で偶奇ごとに数える

`parity_seen_count(xs)` は `m = Hash.new(0)` のあと
`xs.each_with_object(m).count { |x, w| break -1 if x < 0; r = x % 2; w[r] += 1; w[r] > 1 }` を返す。`w[r] += 1` は
`w[r] = w[r] + 1` と読むので、memo のキー `r` の値はそれまでに偶奇 `r` の要素を数えた数（`hitCnt`、`lookup_setL_cnt`）になる。
-/

/-- **`parity_seen_count` の仕様**: 番地 `pa` の整数の配列 `xs` について、`parity_seen_count(xs)` は、負の要素がなければ、同じ偶奇の
要素が前にもあった要素（`lastHit` が見つかる要素）の数を、あれば -1 を（`break -1`）返す（`breakCntVal`）。出力は変えない。前提は、
要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem parity_seen_count_call (kk pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table hrMs (kk + 8) "parity_seen_count" [.ref "Array" pa] c st =
      (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0))
        (fun j => (lastHit (fun j => (xs.getD j 0).fmod 2) ((xs.getD j 0).fmod 2) j).isSome)
        (fun _ => .int (-1))), st') ∧ st'.out = st.out := by
  let f : Nat → Int := fun j => (xs.getD j 0).fmod 2
  have hb : ∃ S2, denote (table hrMs (kk + 7)) RangeArrEwoHashMemoRewrite.«parity_seen_count».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (breakCntVal xs.length (fun j => decide (xs.getD j 0 < 0)) (fun j => (lastHit f (f j) j).isSome)
          (fun _ => .int (-1))), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemoRewrite.Code.«parity_seen_count_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemoRewrite.Code.«parity_seen_count», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl]
    simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] (.int 0) 0]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := hrMs) (k := kk + 5) (b := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hrMs_free (hrMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "count") = "Enumerator#count" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
    let hit : Nat → Bool := fun j => (lastHit f (f j) j).isSome
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (hitCnt f (f j) (j + 1))) 0 j, .int 0, 0)
    let J : Nat → Nat → St → Prop := fun i m s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, brk j = false) ∧ m = cntPos i hit ∧ memo i s.heap
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length (.int (-1)) ∧ (∀ j < i, brk j = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        hrMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] (.int 0) 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .int 0) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_count_twoTX (k := kk + 2) (a := n0) (h := H1)
      (hrMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J Q rfl
      (fun i m s e h => h) (fun i m s H ⟨a1, a2, a3, a4, a5⟩ hu => ⟨a1, a2, a3, a4, hu.hashGet_of_not id a5⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, by simp [cntPos], hq0⟩
      (by
        intro i hil m s p x0 x1 ⟨ho, hfr, hJ, hm, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        have hgi : xs.getD i 0 = xs[i] := by simp [List.getElem?_eq_getElem hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : xs[i] < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode (-1)),
            handleO, excO, excFix, bindO_ok, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg]⟩⟩
        · left
          have hf2 : Fits c.mode (xs[i].fmod 2) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          have hfi : xs[i].fmod 2 = f i := by simp [f, List.getElem?_eq_getElem hi']
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf2, liftE, bindO_ok, assign_run, hfi]
          let Eb : Env := ("r", .int (f i)) :: ("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1
          have hEb : Env.set (("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1) "r" (.int (f i)) = Eb := by
            simp [Eb, Env.set, E1, E0, List.filter]
          have hlw : List.lookup "w" Eb = some (.ref "Hash" q) := by simp [Eb, List.lookup]
          have hlr : List.lookup "r" Eb = some (.int (f i)) := by simp [Eb, List.lookup]
          simp -implicitDefEqProofs only [hEb, hlw, hlr, dispatch_hash]
          rw [hash_get (st := ⟨Eb, s.out, s.heap, st.frames⟩) hq (by rfl)]
          simp -implicitDefEqProofs only [bindO_ok, hashLookup_int, lookup_setL_cnt, lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 1)]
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
          have hh : hit i = decide (1 < hitCnt f (f i) (i + 1)) := by simp [hit, hitCnt_succ_gt_one]
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := fun j => j = q) rfl _, ho,
            by simp [restoreVars, Eb, E1, E0, Env.set, List.lookup, List.filter], ?_, ?_, hm1⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · simp [brk, List.getElem?_eq_getElem hi', hneg]
          · rw [hm, cntPos_succ, hh]
            have hcast : ((1 : Int) < hitCnt f (f i) (i + 1)) ↔ 1 < hitCnt f (f i) (i + 1) := by omega
            by_cases hk : 1 < hitCnt f (f i) (i + 1) <;> simp [hk, hcast])
    have hS : (xs.map Value.int).length = xs.length := by simp
    rcases hcase with ⟨m, rfl, -, -, ho, hfr, hpre, hm, -⟩ | ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ |
      ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hz⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_none (fun j hj => hpre j (by rw [hS]; exact hj)), hm, hS]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakCntVal_brk hiS hpre hz]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeArrEwoHashMemoRewrite.«parity_seen_count») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `find_index` で、余りが全部そろった位置を探す

`all_residues_index(xs)` は `m = {}` のあと
`xs.each_with_object(m).find_index { |x, w| break nil if x < 0; w[x % 3] = x; w.size == 3 }` を返す。ブロックが読む
`w.size` は、それまでの要素の余りの違うものの数（`length_setL_int`・`distinctCnt`）。
-/

/-- **`all_residues_index` の仕様**: 番地 `pa` の整数の配列 `xs` について、`all_residues_index(xs)` は、負の要素に出会う前に、先頭から
`i` 番目までの要素を 3 で割った余りが 3 通りそろえば位置 `i` を、先に負の要素に出会えば nil を（`break nil`）、どちらもなければ nil を
返す（`breakIdxVal`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと、要素の数までの整数がモードに収まること。 -/
theorem all_residues_index_call (kk pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ j : Nat, j ≤ xs.length → Fits c.mode (j : Int)) :
    ∃ st', table hrMs (kk + 8) "all_residues_index" [.ref "Array" pa] c st =
      (.ok (breakIdxVal xs.length (fun j => decide (xs.getD j 0 < 0))
        (fun j => decide (distinctCnt (fun j => (xs.getD j 0).fmod 3) (j + 1) = 3))), st') ∧ st'.out = st.out := by
  let f : Nat → Int := fun j => (xs.getD j 0).fmod 3
  let brk : Nat → Bool := fun j => decide (xs.getD j 0 < 0)
  let hit : Nat → Bool := fun j => decide (distinctCnt f (j + 1) = 3)
  have hb : ∃ S2, denote (table hrMs (kk + 7)) RangeArrEwoHashMemoRewrite.«all_residues_index».body c
        { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (breakIdxVal xs.length brk hit), S2) ∧ S2.out = st.out := by
    rw [RangeArrEwoHashMemoRewrite.Code.«all_residues_index_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemoRewrite.Code.«all_residues_index», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa)] : Env) = E0 from rfl]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := hrMs) (k := kk + 5) (b := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hrMs_free (hrMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find_index") = "Enumerator#find_index" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int (f j)) (fun j => .int (xs.getD j 0)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, (brk j || hit j) = false) ∧ memo i s.heap
    let TT : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      i < xs.length ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = false ∧ hit i = true
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, (brk j || hit j) = false) ∧ brk i = true
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        hrMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_index_twoTXB (k := kk + 2) (a := n0) (h := H1)
      (hrMs_nodef _ (by simp)) hA.obj.valsTwo (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      (fun _ _ _ ⟨p, hv, _, _, hg⟩ => ⟨p, _, _, hv, hg⟩) (fun j hj => hfit j (by simpa using hj))
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun i s e h => h)
      (fun i s H h _ _ => h) (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s p x0 x1 ⟨ho, hfr, hJ, hq⟩ _ hR hp
        obtain ⟨hi, rfl, rfl⟩ := ewoR_get hR hp
        have hi' : i < xs.length := by simpa using hi
        have hql : q < s.heap.length := hashGet_lt_length hq
        have hfi : xs[i].fmod 3 = f i := by simp [f, List.getElem?_eq_getElem hi']
        have hgi : xs.getD i 0 = xs[i] := by simp [List.getElem?_eq_getElem hi']
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set]
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        by_cases hneg : xs[i] < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by simp [brk, List.getElem?_eq_getElem hi', hneg]⟩⟩
        · left
          have hf3 : Fits c.mode (xs[i].fmod 3) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 3)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf3, liftE, bindO_ok, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide, dispatch_hash, hfi]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j))
              (fun j => .int (xs.getD j 0)) 0 i) (.int (f i)) (.int xs[i])) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add, hgi]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            dispatch_hash]
          have hsz : hashSendO q "size" [] ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap.set q
              (.hash (hashInsert (setL [] (fun j => .int (f j)) (fun j => .int (xs.getD j 0)) 0 i) (.int (f i))
                (.int xs[i])) .nil 0), st.frames⟩ =
              (.ok (.int (distinctCnt f (i + 1))), ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out,
                s.heap.set q (.hash (hashInsert (setL [] (fun j => .int (f j)) (fun j => .int (xs.getD j 0)) 0 i)
                  (.int (f i)) (.int xs[i])) .nil 0), st.frames⟩) := by
            have hq' := hm1
            simp -implicitDefEqProofs only [memo, List.getD_eq_getElem?_getD] at hq'
            simp [hashSendO, hq', length_setL_int]
          rw [hsz]
          simp -implicitDefEqProofs only [bindO_ok]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_eq, liftE, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], hi', hJ,
              by simp [brk, List.getElem?_eq_getElem hi', hneg], ?_⟩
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
              · simp [brk, hit, he, List.getElem?_eq_getElem hi', hneg])
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, -⟩ | ⟨i, rfl, -, -, -, ho, hfr, hiS, hpre, hb, hh⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hb⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_none (fun j hj => hJn j (by simpa using hj))]
      exact ⟨_, rfl, ho⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_hit hiS hpre hb hh]
      exact ⟨_, rfl, ho⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      rw [breakIdxVal_brk hiS hpre hb]
      exact ⟨_, rfl, ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := RangeArrEwoHashMemoRewrite.«all_residues_index») rfl rfl hb, ho⟩

/-!
### 配列の `each_with_object(m)` の Enumerator の `find` で、偶奇をキーにして memo の Hash を書き換えていく

`parity_last_find(xs, t)` は `m = {}` のあと `xs.each_with_object(m).find { |x, w| break nil if x < 0; w[x % 2] = x; x > t }` を返す。
見つけたときに返す組の2つ目は memo の Hash そのもので、偶奇ごとに最後に書いた要素を持つ。
-/

open SpinelSem.Specs.RangeArrEwoHashMemo (HashMemoPairAt)

/-- **`parity_last_find` の仕様**: 番地 `pa` の整数の配列 `xs` について、`parity_last_find(xs, t)` は、要素を先頭から偶奇（2 で割った余り）をキーにして
memo の Hash に書いていき、負の要素にも `t` より大きい要素にも出会わないか、先に負の要素に出会えば（`break nil`）nil を返す。先に
`t` より大きい `i` 番目の要素に出会えば、それを足してから組 `[xs[i], memo]` の配列を返す。memo の組は、`i` 番目までの要素を順に余りから要素への対応として
`hashInsert` で書いたもの（同じ偶奇は後の要素が置き換える。`lookup_setL_int`）。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem parity_last_find_call (kk pa : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) :
    ∃ r st', table hrMs (kk + 8) "parity_last_find" [.ref "Array" pa, .int t] c st = (.ok r, st') ∧ st'.out = st.out ∧
      ((r = .nil ∧ ((∀ j < xs.length, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∨
          ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
            xs.getD i 0 < 0)) ∨
        ∃ i < xs.length, (∀ j < i, (decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)) = false) ∧
          ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧ HashMemoPairAt st'.heap r (xs.getD i 0) (setL [] (fun j => .int ((xs.getD j 0).fmod 2)) (fun j => .int (xs.getD j 0)) 0 (i + 1))) := by
  let stop : Nat → Bool := fun j => decide (xs.getD j 0 < 0) || decide (xs.getD j 0 > t)
  let Spec : Value → Heap → Prop := fun r H =>
    (r = .nil ∧ ((∀ j < xs.length, stop j = false) ∨ ∃ i < xs.length, (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0)) ∨
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        HashMemoPairAt H r (xs.getD i 0) (setL [] (fun j => .int ((xs.getD j 0).fmod 2)) (fun j => .int (xs.getD j 0)) 0 (i + 1))
  have hb : ∃ r S2, denote (table hrMs (kk + 7)) RangeArrEwoHashMemoRewrite.«parity_last_find».body c
        { st with env := ["xs", "t"].zip [Value.ref "Array" pa, .int t] } =
        (.ok r, S2) ∧ S2.out = st.out ∧ Spec r S2.heap := by
    rw [RangeArrEwoHashMemoRewrite.Code.«parity_last_find_eq»]
    let E0 : Env := [("xs", Value.ref "Array" pa), ("t", Value.int t)]
    simp -implicitDefEqProofs only [RangeArrEwoHashMemoRewrite.Code.«parity_last_find», RubyM.bind_run, var_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith, show ([("xs", Value.ref "Array" pa), ("t", Value.int t)] : Env) = E0 from rfl,
]
    rw [hashLit_run]
    simp -implicitDefEqProofs only [bindO_ok, assign_run]
    let q := st.heap.length
    let E1 : Env := E0.set "m" (.ref "Hash" q)
    let H0 : Heap := st.heap ++ [.hash [] .nil 0]
    have hlx : E1.lookup "xs" = .ref "Array" pa := by simp [E1, E0, Env.set, Env.lookup, List.lookup]
    have hlm : E1.lookup "m" = .ref "Hash" q := by simp [E1, E0, Env.set, Env.lookup]
    simp -implicitDefEqProofs only [show E0.set "m" (.ref "Hash" st.heap.length) = E1 from rfl, hlx, hlm]
    have hpq : pa < q := arrGet_lt ha
    obtain ⟨fs1, hewo, hA⟩ := arr_each_with_object_enumr (ms := hrMs) (k := kk + 5) (b := pa) (g := .ref "Hash" q)
      (c := c) (st := { st with env := E1, heap := H0 }) hrMs_free (hrMs_nodef _ (by simp))
    let n0 := H0.length
    let H1 : Heap := H0 ++ [.fields fs1]
    erw [hewo]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "find") = "Enumerator#find" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let memo : Nat → Heap → Prop := fun j H =>
      hashGet H q = some (setL [] (fun j => .int ((xs.getD j 0).fmod 2)) (fun j => .int (xs.getD j 0)) 0 j, .nil, 0)
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      (∀ j < i, stop j = false) ∧ memo i s.heap
    let TT : Value → St → Prop := fun v s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, (∀ j < i, stop j = false) ∧ ¬ xs.getD i 0 < 0 ∧ xs.getD i 0 > t ∧
        HashMemoPairAt s.heap v (xs.getD i 0) (setL [] (fun j => .int ((xs.getD j 0).fmod 2)) (fun j => .int (xs.getD j 0)) 0 (i + 1))
    let Q : Error → St → Prop := fun e s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ i < xs.length, e = .brkOut st.frames.length .nil ∧ (∀ j < i, stop j = false) ∧ xs.getD i 0 < 0
    have hpack := chunkStopsETX_of_B (B := False) (chunkStopsETB_of_ET (chunkStopsET_of_E
      (arr_ewo_pack_stopsE (W := fun j => j = q) (k := kk + 4) (a := n0) (b := pa) (lo := H1.length) (c := c) (h := H1)
        hrMs_free (by simp [n0, H0, q]) (by omega) hA.obj (arrGet_append_list (arrGet_append_list ha _) _)
        (by simpa using hfuel))))
    have hq0 : memo 0 H1 := by
      show hashGet (st.heap ++ [.hash [] .nil 0] ++ [.fields fs1]) st.heap.length = _
      rw [hashGet_append_left (hashGet_of_eq (es := []) (d := .nil) (n := 0) (by simp))]; simp
    obtain ⟨r, s', hrun, hcase⟩ := enumr_find_TXB (k := kk + 2) (a := n0) (h := H1)
      (hrMs_nodef _ (by simp)) (fun s hs => by rw [hs]; exact Nat.le_refl _) hpack
      Y { env := E1, out := st.out, heap := H1, frames := E1 :: st.frames } J TT Q rfl
      (fun i s e h => h) (fun i s H ⟨a1, a2, a3, a4⟩ hu => ⟨a1, a2, a3, hu.hashGet_of_not id a4⟩) (fun v s e h => h)
      (fun v s H ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, h1, h2⟩ hu _ =>
        ⟨ho, hfr, i, hi, hp, hn, hg, p, q', hv, hu.arrGet id h1, hu.hashGet_of_not id h2⟩)
      (fun _ _ _ h _ _ => h)
      ⟨rfl, rfl, by simp, hq0⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ, hq⟩ _ hR
        obtain ⟨pp, rfl, hlo, hi, hpg⟩ := hR
        have hi' : i < xs.length := by simpa using hi
        have hpg' : arrGet s.heap pp = some [.int xs[i], .ref "Hash" q] := by simpa using hpg
        have hql : q < s.heap.length := hashGet_lt_length hq
        have hqp : pp ≠ q := by
          have : q < H1.length := by simp [H1, H0, q]
          omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp [bindParams, yieldArgs, Env.set, hpg']
        simp -implicitDefEqProofs only [RubyM.bind_run, var_run, bindO_ok]
        simp -implicitDefEqProofs only [Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide]
        simp -implicitDefEqProofs only [lit_run (fits_zero' c.mode), bindO_ok]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp -implicitDefEqProofs only [evalBinOp_lt, liftE, bindO_ok]
        have hEf : List.filter (fun a => a.fst != "w" && a.fst != "x") E1 = E1 := by
          simp [E1, E0, Env.set, List.filter]
        simp -implicitDefEqProofs only [hEf]
        have hgi : xs.getD i 0 = xs[i] := by simp [List.getElem?_eq_getElem hi']
        by_cases hneg : xs[i] < 0
        · right; left
          simp -implicitDefEqProofs only [decide_eq_true hneg, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run, retToO, handleO, excO,
            excFix, bindO_error]
          exact ⟨_, _, _, rfl, by simp, fun _ => ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter],
            i, hi', rfl, hJ, by rw [hgi]; exact hneg⟩⟩
        · left
          have hf2 : Fits c.mode (xs[i].fmod 2) := fits_fmod (by decide) (fits_of_le (by decide) (by decide)) _
          simp -implicitDefEqProofs only [decide_eq_false hneg, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            var_run, Env.lookup, List.lookup, beq_self_eq_true, show ("x" == "w") = false by decide,
            lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_mod (by decide) hf2, liftE, bindO_ok, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide, dispatch_hash]
          rw [hash_set (st := ⟨("w", Value.ref "Hash" q) :: ("x", Value.int xs[i]) :: E1, s.out, s.heap, st.frames⟩) hq rfl]
          simp -implicitDefEqProofs only [bindO_ok, St.setHeap, List.lookup, beq_self_eq_true,
            show ("x" == "w") = false by decide]
          have hlt : List.lookup "t" E1 = some (.int t) := by simp [E1, E0, Env.set, List.lookup]
          simp -implicitDefEqProofs only [show ("t" == "w") = false by decide, show ("t" == "x") = false by decide, hlt]
          rw [binop_run _ _ _ (by intro _ _ h; cases h)]
          simp -implicitDefEqProofs only [evalBinOp_gt, liftE, retToO, handleO, excO]
          have hm1 : memo (i + 1) (s.heap.set q (.hash (hashInsert (setL [] (fun j => .int ((xs.getD j 0).fmod 2))
              (fun j => .int (xs.getD j 0)) 0 i) (.int (xs[i].fmod 2)) (.int xs[i])) .nil 0)) := by
            show hashGet _ q = _
            rw [hashGet_set_same hql, setL_succ]; simp -implicitDefEqProofs only [Nat.zero_add, hgi]
          refine ⟨_, _, rfl, rfl, by rw [hfr]; rfl, HeapUpd.set (W := fun j => j = q) rfl _, ?_, ?_⟩
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], i, hi', hJ,
              by rw [hgi]; exact hneg, ?_, pp, q, rfl, ?_, hm1⟩
            · rw [hgi]; exact Decidable.byContradiction fun hc => by simp [hc] at ht
            · rw [hgi]; show arrGet (s.heap.set q _) pp = _; rw [arrGet_set_ne (Ne.symm hqp)]; exact hpg'
          · intro ht
            refine ⟨ho, by simp [restoreVars, E1, E0, Env.set, List.lookup, List.filter], ?_, hm1⟩
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · have hk : ¬ t < xs[j] := fun hc => by simp [hc] at ht
              simp [stop, List.getElem?_eq_getElem hi']; omega)
    rcases hcase with ⟨rfl, -, -, ho, hfr, hJn, -⟩ | ⟨v, rfl, -, -, -, ho, hfr, hT⟩ |
      ⟨_, _, _, _, ⟨-, -, _, _, he, _⟩, _⟩ | ⟨d', w', rfl, -, ⟨ho, hfr, i, hiS, he, hpre, hneg⟩, -⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inl (fun j hj => hJn j (by simpa using hj))⟩⟩
    · erw [callBlockO_ok (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inr hT⟩
    · cases he
    · cases he
      erw [callBlockO_brkOut (st := ⟨E1, st.out, H1, st.frames⟩) hrun hfr]
      exact ⟨_, _, rfl, ho, .inl ⟨rfl, .inr ⟨i, hiS, hpre, hneg⟩⟩⟩
  obtain ⟨r, S2, hb, ho, hspec⟩ := hb
  exact ⟨r, _, table_call (m := RangeArrEwoHashMemoRewrite.«parity_last_find») rfl rfl hb, ho, hspec⟩

end SpinelSem.Specs.RangeArrEwoHashMemoRewrite
