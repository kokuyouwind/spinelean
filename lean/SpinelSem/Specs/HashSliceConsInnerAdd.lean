import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsInnerAdd
import SpinelSem.Specs.HashSliceConsInnerSet
import SpinelSem.Specs.HashSliceMapRestore

/-!
# tests/programs/hash_slice_cons_inner_add.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsInnerAdd.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsInnerAdd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsInnerAdd.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsInnerAdd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_inner_add.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsInnerAdd.program =
      { stdout := "true\n{1 => -2, 3 => 4, 5 => -6, 7 => 8, last: 0}\nfalse\n{1 => -2, 3 => 4, 5 => -6, 7 => 8, last: 0}\ntrue\nfalse\ntrue\n{1 => -2, 3 => -4, 5 => 6, last: 0}\ntrue\n{1 => -2, 3 => -4, 5 => 6, last: 0}\nfalse\n{1 => -2, 3 => 4, 5 => 6, last: 0}\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_inner_add.rb のメソッド表。 -/
def iaMs : Methods := [HashSliceConsInnerAdd.«hash_slice_inner_add», HashSliceConsInnerAdd.«hash_cons_inner_add»]

theorem iaMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef iaMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 回している最中の受け手の Hash に、内の each のブロックが新しいキーを足そうとする

どちらのメソッドも、区切り・窓 `w` を `w.each { |kv| break if kv[1] < 0; h[:last] = … }` で回す。内の each は最初の組で必ず止まる:
値が負なら `break`、そうでなければ受け手の Hash `h` にまだないキー `:last` を足そうとする。Hash が回っている最中（動いている `each` の
数が 0 でない）なら RuntimeError（`hashIterAddError`）になる（`win_first_add`）。外は `hash_each_slice_stopsETXI`・
`hash_each_cons_stopsETXI` で、区切り・窓を渡すときに Hash が回っている最中かを受け取る（`HashIterAt`）。例外で抜けたあとも Hash の
数は戻っている（`ChunkStopsETX` の `X`）ので、`rescue RuntimeError` のあとの `h[:last] = 0` は通る。

`each_slice` は、組が `k` 個以上あって満ちていない最後の区切りを、Hash の `each` が終わって数を戻してから渡す（CRuby の
`enum_each_slice` も同じ。組が `k` 個より少なければ区切りの大きさを組の数にするので、唯一の区切りは `each` の中で渡す）。最後の区切りで
足すと例外にならずにキーが足される（`tests/programs/hash_slice_cons_inner_add.rb` の `hash_slice_inner_add({ 1 => 2, 3 => 4, 5 => 6 }, 2)`）。
外の約束はブロックが受け手の Hash を書き換えないことを求めるので、`hash_slice_inner_add_call` は、そのような区切りがあればその最初の
組の値が負であることを前提にする。
-/

/-- 区切り・窓（`S` 個、`j` 番目の最初の組の位置は `f j`）のどれかの最初の組の値が 0 以上。 -/
def headNonneg (vf : Nat → Int) (f : Nat → Nat) (S : Nat) : Bool := (List.range S).any (fun j => decide (0 ≤ vf (f j)))

theorem headNonneg_true_iff (vf : Nat → Int) (f : Nat → Nat) (S : Nat) :
    headNonneg vf f S = true ↔ ∃ j < S, 0 ≤ vf (f j) := by
  simp [headNonneg, List.any_eq_true]

theorem headNonneg_false_iff (vf : Nat → Int) (f : Nat → Nat) (S : Nat) :
    headNonneg vf f S = false ↔ ∀ j < S, vf (f j) < 0 := by
  simp [headNonneg, List.any_eq_false]

/-- `rescue RuntimeError` は RuntimeError を受け止める。 -/
theorem runtimeError_catches (heap : Heap) :
    rescueSelect heap "RuntimeError" [{ classes := ["RuntimeError"], var := none }] = some (0, none) := by
  have hc : (classAncestors "RuntimeError").contains "RuntimeError" = true := by decide
  have hr : (reservedClassNames.contains "RuntimeError" || isExcClass "RuntimeError") = true := by decide
  have h : ∀ n, (ancestorsH heap n "RuntimeError").contains "RuntimeError" = true := by
    intro n; cases n with
    | zero => simpa [ancestorsH] using hc
    | succ n => simp only [ancestorsH, hr, ite_true]; exact hc
  have h' := h heap.length
  simp only [List.contains] at h'
  simp [rescueSelect, RescueArm.catches, classAncestorsH]
  simpa using h'

/-- キーがどれも整数の組の列に、Symbol のキーはない。 -/
theorem hashLookup_sym_none {es : List (Value × Value)} {kf : Nat → Int} (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (s : String) : hashLookup es (.sym s) = none := by
  simp only [hashLookup, keyNorm, List.lookup_eq_none_iff]
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  simp [hkey j hj]

/-- **回している最中の Hash に新しいキーを足す**: 動いている `each` の数が 0 でない Hash にまだないキーを足すと RuntimeError
（`hashIterAddError`）。状態は変えない。 -/
theorem hash_set_busy {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (h : hashGet st.heap a = some (es, d, n)) (hn : n ≠ 0) {k : Value} (hk : hashKeyOk k = true) (hl : hashLookup es k = none)
    (v : Value) : hashSendO a "[]=" [k, v] st = (.error hashIterAddError, st) := by
  simp [hashSendO, h, hashKeyIn_of_ok es hk, hn, hl]

/-- **区切り・窓の1回分**: 外の環境 `E0`（`h` が番地 `ha` の Hash を指し、`kv` を持たない）で、区切り・窓の配列（番地 `q`、最初の
要素は整数の組 `[x, y]` の配列）を `w.each { |kv| break if kv[1] < 0; h[:last] = ge }` で回すと、最初の組で止まる。`y` が負なら
`break` で nil を返し、そうでなければ、Hash が回っている最中（数 `mh` が 0 でない）なので RuntimeError になる。どちらも状態を変えない。
`ge` は組の配列を指す `kv` のもとで状態を変えずに値を返す式。 -/
theorem win_first_add {call : Callee} {c : Ctx} {E0 : Env} {F : List Env} {out : List String} {H : Heap} {ha q p : Nat}
    {es : List (Value × Value)} {d : Value} {mh : Nat} {ps : List Value} {x y : Int} {ge : RubyM Value}
    (hge : ∀ (s : St) p x y, s.env.lookup "kv" = .ref "Array" p → arrGet s.heap p = some [.int x, .int y] →
      ∃ v, ge c s = (.ok v, s))
    (hq : arrGet H q = some ps) (hpl : 0 < ps.length) (hps0 : ps[0] = .ref "Array" p) (hp : arrGet H p = some [.int x, .int y])
    (hlh : E0.lookup "h" = .ref "Hash" ha) (hh : hashGet H ha = some (es, d, mh)) (hnew : hashLookup es (.sym "last") = none)
    (hbusy : 0 ≤ y → mh ≠ 0) (hy : ∀ z ∈ E0, z.1 ≠ "kv") (hfuel : ps.length < c.fuel) :
    sendBlock call (.ref "Array" q) "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        dispatch call (← var "h") "[]=" [← symLit "last", ← ge])) c
      { env := E0, out := out, heap := H, frames := F } =
      (if y < 0 then .ok .nil else .error hashIterAddError, { env := E0, out := out, heap := H, frames := F }) := by
  let S0 : St := { env := E0, out := out, heap := H, frames := F }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "kv") "[]" [← lit 1]) (← lit 0)).truthy then (do
            breakM .nil
          ) else (do
            pure .nil
          )
        dispatch call (← var "h") "[]=" [← symLit "last", ← ge])).run ws c s
  let e0 : Error := if y < 0 then .brk .nil else hashIterAddError
  let I : Nat → St → Prop := fun u s => u = 0 ∧ s = S0
  let Q : Error → St → Prop := fun e s => e = e0 ∧ s = S0
  have hres : restoreVars E0 ["kv"] (E0.set "kv" (.ref "Array" p)) = E0 :=
    restore_set_of_none (List.lookup_eq_none_iff.2 fun z hz => by simpa using fun h => hy z hz h.symm)
  have hstep : ∀ u (hu : u < ps.length) s, I u s →
      (∃ v s', blk [ps[u]] s = (.ok v, s') ∧ I (u + 1) s') ∨ (∃ e s', blk [ps[u]] s = (.error e, s') ∧ Q e s') := by
    intro u hu s ⟨hu0, hs⟩
    subst hu0 hs
    right
    have hkp : (E0.set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    have hlh' : (E0.set "kv" (.ref "Array" p)).lookup "h" = .ref "Hash" ha := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
    have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, hps0, S0]
    simp only [var_run, hkp, bindO_ok, lit_run hone, dispatch_array]
    rw [arr_index_run (by rfl) hp, arrIndex_pair_one]
    simp only [bindO_ok, lit_run (fits_zero' c.mode)]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
    simp only [liftE, bindO_ok]
    by_cases hneg : y < 0
    · simp [hneg, Value.truthy, RubyM.bind_run, breakM_run, excFix, hres, e0, Q, S0]
    · obtain ⟨v, hv⟩ := hge { env := E0.set "kv" (.ref "Array" p), out := out, heap := H, frames := F } p x y hkp hp
      simp only [hneg, decide_false, Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.bind_run, RubyM.pure_run, bindO_ok, var_run, hlh',
        symLit_run, hv, dispatch_hash]
      rw [hash_set_busy (st := { env := E0.set "kv" (.ref "Array" p), out := out, heap := H, frames := F }) hh
        (hbusy (by omega)) rfl hnew]
      simp only [hashIterAddError, handleO_exc, excO_error]
      simp [excFix, hres, e0, Q, hneg, S0, hashIterAddError]
  rcases each_arr_stops (mode := c.mode) (blk := blk) (ys := ps) (bound := c.fuel) (st := S0) I Q
      (fun u s ⟨_, hs⟩ => by subst hs; exact hq) hstep hfuel ⟨rfl, rfl⟩ with ⟨s', h, hlen, hs'⟩ | ⟨e, s', h, he, hs'⟩
  · omega
  · rw [sendBlock_array]
    refine h.trans ?_
    subst he hs'
    by_cases hneg : y < 0 <;> simp [e0, hneg, brkResult, hashIterAddError, S0]

/-- `K` 個以上の組があって満ちていない最後の区切りの最初の組の値が負なら、最初の組の値が 0 以上の区切りは、満ちているか、組が `K` 個
より少ないときの唯一の区切り（どちらも回している最中に渡される）。 -/
theorem busy_of_slice {L K i : Nat} {vf : Nat → Int} (hK : 0 < K) (hi : i < sliceLen L K)
    (hpart : K ≤ L → L % K ≠ 0 → vf (L / K * K) < 0) (hy : 0 ≤ vf (i * K)) : i < L / K ∨ L < K := by
  by_cases hLK : L < K
  · exact .inr hLK
  left
  by_cases hz : L % K = 0
  · rwa [sliceLen_of_dvd hK hz] at hi
  · rw [sliceLen_of_ndvd hK hz] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h
    · have := hpart (by omega) hz; omega

/-- **`hash_slice_inner_add` の仕様**: 番地 `ha` の Hash（組の列 `es`、`j` 番目のキーは整数 `kf j`、値は整数 `vf j`、動いている
`each` がない）について、`hash_slice_inner_add(h, k)`（`0 < k < 2^62`）は、区切り（`S` 個）のどれかの最初の組の値が 0 以上なら
false（その区切りで `h[:last] = …` が RuntimeError になり、`rescue` が受け止める）、なければ true を返す。どちらでも Hash は
`:last` に 0 を足したもの（`hashInsert`）になり、動いている `each` の数は 0 に戻っている。出力は変えない。前提は、組の数が繰り返しの
上限より小さいことと、組が `k` 個以上あって満ちていない最後の区切りがあれば、その最初の組の値が負であること（その区切りは数を
戻してから渡されるので、足すと例外にならずにキーが足される。外の約束はそれを扱わない）。 -/
theorem hash_slice_inner_add_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (k : Int) (c : Ctx) (st : St)
    (kf vf : Nat → Int) (hh : hashGet st.heap ha = some (es, d, 0))
    (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel)
    (hpart : k.toNat ≤ es.length → es.length % k.toNat ≠ 0 → vf (es.length / k.toNat * k.toNat) < 0) :
    ∃ st', table iaMs (kk + 8) "hash_slice_inner_add" [.ref "Hash" ha, .int k] c st =
      (.ok (.bool (!headNonneg vf (· * k.toNat) (sliceLen es.length k.toNat))), st') ∧
      hashGet st'.heap ha = some (hashInsert es (.sym "last") (.int 0), d, 0) ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast] at hpart ⊢
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hpart ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  have hSiff : ∀ j, j < S ↔ j * K < L := fun j => by rw [← hSd]; exact lt_sliceLen_iff hK
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt_length hh
  have hnew : hashLookup es (.sym "last") = none := hashLookup_sym_none hkey _
  have hb : ∃ S2, denote (table iaMs (kk + 7)) HashSliceConsInnerAdd.«hash_slice_inner_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.bool (!headNonneg vf (· * K) S)), S2) ∧
        hashGet S2.heap ha = some (hashInsert es (.sym "last") (.int 0), d, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsInnerAdd.Code.«hash_slice_inner_add_eq»]
    simp only [HashSliceConsInnerAdd.Code.«hash_slice_inner_add», rescueM, RubyM.bind_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    let E1 : Env := [("added", Value.bool true), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE1 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "added" (.bool true) = E1 := by
      simp [E1, Env.set]
    simp only [hE1]
    have hlh : E1.lookup "h" = .ref "Hash" ha := by simp [E1, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, Env.lookup, List.lookup]
    simp only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ ∀ j < i, vf (j * K) < 0
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ j < S, 0 ≤ vf (j * K)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsETXI (B := False) (X := True) (W := fun _ => False) (k := kk + 4)
      (a := ha) (h := st.heap) (iaMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ => id) hh
      Y { env := E1, out := st.out, heap := st.heap, frames := E1 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, mh, hgs, hbz⟩
        rw [hL, hSd] at hil
        rw [hL] at hbz
        have hiL : i * K < L := (hSiff i).1 hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        rw [hL] at hpl
        have hpl0 : 0 < ps.length := by rw [hpl]; exact Nat.lt_min.2 ⟨hK, by omega⟩
        obtain ⟨p, hps0, -, hpg⟩ := HashSliceConsInnerSet.assocR_kv_g hkey hv hal (hp 0 hpl0)
        simp only [Nat.add_zero] at hpg
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E1 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E1.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp only [hbind]
        have hlw : (E1.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlh' : (E1.set "w" (.ref "Array" q)).lookup "h" = .ref "Hash" ha := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
        have hres : restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) = E1 :=
          restore_set_of_none (by simp [E1, List.lookup])
        have hw1 := win_first_add (call := table iaMs (kk + 7)) (c := c) (E0 := E1.set "w" (.ref "Array" q))
          (F := st.frames) (out := s.out) (H := s.heap)
          (ge := do dispatch (table iaMs (kk + 7)) (← var "kv") "[]" [← lit 0])
          (fun _ _ _ _ hl hp => ⟨_, HashSliceConsInnerSet.kv_get0 hl hp⟩) hqg hpl0 hps0 hpg hlh' hgs hnew
          (fun hy0 => hbz (busy_of_slice hK (by rw [hSd]; exact hil) hpart hy0))
          (by simp [E1, Env.set]) (by rw [hpl]; omega)
        simp only [bind_assoc] at hw1 ⊢
        simp only [RubyM.bind_run, var_run, hlw, bindO_ok]
        erw [hw1]
        by_cases hneg : vf (i * K) < 0
        · left
          simp only [hneg, ↓reduceIte, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
          · show restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) :: st.frames = E1 :: st.frames
            rw [hres]
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · exact hneg
        · right; right
          simp only [hneg, ↓reduceIte, hashIterAddError, retToO, handleO_exc, excO_error]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hil, by omega⟩⟩
          show restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) :: st.frames = E1 :: st.frames
          rw [hres])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, hu, ho, hfr, hJn⟩ | ⟨e, rfl, ⟨rfl, ho, hfr, j, hj, hy0⟩, -, hX⟩
    · have hall : headNonneg vf (· * K) S = false := (headNonneg_false_iff _ _ _).2 hJn
      have hcb := callBlockO_ok (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap ha = some (es, d, 0) := hashGet_upd hu (fun h => h) hh
      simp only [bindO_ok, rescueO, hlh, symLit_run, lit_run (fits_zero' c.mode), dispatch_hash]
      rw [hash_set (st := ⟨E1, s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap]
      have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      refine ⟨St.mk E1 s'.out (s'.heap.set ha (.hash (hashInsert es (.sym "last") (.int 0)) d 0)) st.frames, ?_,
        hashGet_of_eq (List.getElem?_set_self hlt), ho⟩
      simp [hall, E1, Env.lookup, List.lookup]
    · have hany : headNonneg vf (· * K) S = true := (headNonneg_true_iff _ _ _).2 ⟨j, hj, hy0⟩
      simp only [hashIterAddError] at hX hrun ⊢
      have hcb := callBlockO_exc (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap ha = some (es, d, 0) := hashGet_upd (hX trivial _ _ _ rfl) (fun h => h) hh
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, runtimeError_catches]
      simp only [show ("RuntimeError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        assign_run, bindO_ok, symLit_run, lit_run (fits_zero' c.mode)]
      have hlh2 : (E1.set "added" (.bool false)).lookup "h" = .ref "Hash" ha := by
        simp [E1, Env.set, Env.lookup, List.lookup, List.filter]
      rw [hlh2, dispatch_hash, hash_set (st := ⟨E1.set "added" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap]
      have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      refine ⟨St.mk (E1.set "added" (.bool false)) s'.out (s'.heap.set ha (.hash (hashInsert es (.sym "last") (.int 0)) d 0))
        st.frames, ?_, hashGet_of_eq (List.getElem?_set_self hlt), ho⟩
      simp [hany, E1, Env.set, Env.lookup, List.filter]
  obtain ⟨S2, hb, hg, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsInnerAdd.«hash_slice_inner_add») rfl rfl hb, hg, ho⟩

/-- **`hash_cons_inner_add` の仕様**: 番地 `ha` の Hash（組の列 `es`、`j` 番目のキーは整数 `kf j`、値は整数 `vf j`、動いている
`each` がない）について、`hash_cons_inner_add(h, k)`（`0 < k < 2^62`）は、窓（`es.length + 1 - k` 個、`j` 番目の窓の最初の組は
`j` 番目）のどれかの最初の組の値が 0 以上なら false（その窓で `h[:last] = …` が RuntimeError になり、`rescue` が受け止める）、
なければ true を返す。どちらでも Hash は `:last` に 0 を足したもの（`hashInsert`）になり、動いている `each` の数は 0 に戻っている。
出力は変えない。前提は、組の数が繰り返しの上限より小さいこと（窓はどれも回している最中に渡されるので、`each_slice` のような前提は
要らない）。 -/
theorem hash_cons_inner_add_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (k : Int) (c : Ctx) (st : St)
    (kf vf : Nat → Int) (hh : hashGet st.heap ha = some (es, d, 0))
    (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ st', table iaMs (kk + 8) "hash_cons_inner_add" [.ref "Hash" ha, .int k] c st =
      (.ok (.bool (!headNonneg vf id (es.length + 1 - k.toNat))), st') ∧
      hashGet st'.heap ha = some (hashInsert es (.sym "last") (.int 0), d, 0) ∧ st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt_length hh
  have hnew : hashLookup es (.sym "last") = none := hashLookup_sym_none hkey _
  have hb : ∃ S2, denote (table iaMs (kk + 7)) HashSliceConsInnerAdd.«hash_cons_inner_add».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.bool (!headNonneg vf id S)), S2) ∧
        hashGet S2.heap ha = some (hashInsert es (.sym "last") (.int 0), d, 0) ∧ S2.out = st.out := by
    rw [HashSliceConsInnerAdd.Code.«hash_cons_inner_add_eq»]
    simp only [HashSliceConsInnerAdd.Code.«hash_cons_inner_add», rescueM, RubyM.bind_run, assign_run]
    simp only [List.zip, List.zipWith, bindO_ok]
    let E1 : Env := [("added", Value.bool true), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE1 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "added" (.bool true) = E1 := by
      simp [E1, Env.set]
    simp only [hE1]
    have hlh : E1.lookup "h" = .ref "Hash" ha := by simp [E1, Env.lookup, List.lookup]
    have hlk : E1.lookup "k" = .int K := by simp [E1, Env.lookup, List.lookup]
    simp only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E1 :: st.frames ∧ ∀ j < i, vf j < 0
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧ s.frames = E1 :: st.frames ∧
      ∃ j < S, 0 ≤ vf j
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsETXI (B := False) (X := True) (W := fun _ => False) (k := kk + 4)
      (a := ha) (h := st.heap) (iaMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ => id) hh
      Y { env := E1, out := st.out, heap := st.heap, frames := E1 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨rfl, rfl, by simp⟩
      (by
        intro i hil s v ⟨ho, hfr, hJ⟩ _ ⟨hR, mh, hgs, hbz⟩
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hpl0 : 0 < ps.length := by rw [hpl]; exact hK
        obtain ⟨p, hps0, -, hpg⟩ := HashSliceConsInnerSet.assocR_kv_g hkey hv hal (hp 0 hpl0)
        simp only [Nat.add_zero] at hpg
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E1 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E1.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp only [hbind]
        have hlw : (E1.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := Env.lookup_set_self _ _ _
        have hlh' : (E1.set "w" (.ref "Array" q)).lookup "h" = .ref "Hash" ha := by
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
        have hres : restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) = E1 :=
          restore_set_of_none (by simp [E1, List.lookup])
        have hw1 := win_first_add (call := table iaMs (kk + 7)) (c := c) (E0 := E1.set "w" (.ref "Array" q))
          (F := st.frames) (out := s.out) (H := s.heap)
          (ge := do dispatch (table iaMs (kk + 7)) (← var "kv") "[]" [← lit 1])
          (fun _ _ _ _ hl hp => ⟨_, HashSliceConsInnerSet.kv_get1 hl hp⟩) hqg hpl0 hps0 hpg hlh' hgs hnew
          (fun _ => hbz trivial)
          (by simp [E1, Env.set]) (by rw [hpl]; omega)
        simp only [bind_assoc] at hw1 ⊢
        simp only [RubyM.bind_run, var_run, hlw, bindO_ok]
        erw [hw1]
        by_cases hneg : vf i < 0
        · left
          simp only [hneg, ↓reduceIte, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
          · show restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) :: st.frames = E1 :: st.frames
            rw [hres]
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact hJ j hj
            · exact hneg
        · right; right
          simp only [hneg, ↓reduceIte, hashIterAddError, retToO, handleO_exc, excO_error]
          refine ⟨_, _, _, _, rfl, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, ho, ?_, i, hil, by omega⟩⟩
          show restoreVars E1 ["w"] (E1.set "w" (.ref "Array" q)) :: st.frames = E1 :: st.frames
          rw [hres])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, hu, ho, hfr, hJn⟩ | ⟨e, rfl, ⟨rfl, ho, hfr, j, hj, hy0⟩, -, hX⟩
    · have hall : headNonneg vf id S = false := (headNonneg_false_iff _ _ _).2 hJn
      have hcb := callBlockO_ok (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 : hashGet s'.heap ha = some (es, d, 0) := hashGet_upd hu (fun h => h) hh
      simp only [bindO_ok, rescueO, hlh, symLit_run, lit_run (fits_zero' c.mode), dispatch_hash]
      rw [hash_set (st := ⟨E1, s'.out, s'.heap, st.frames⟩) hg1 (by rfl) (Value.int 0)]
      simp only [bindO_ok, St.setHeap]
      have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      refine ⟨St.mk E1 s'.out (s'.heap.set ha (.hash (hashInsert es (.sym "last") (.int 0)) d 0)) st.frames, ?_,
        hashGet_of_eq (List.getElem?_set_self hlt), ho⟩
      simp [hall, E1, Env.lookup, List.lookup]
    · have hany : headNonneg vf id S = true := (headNonneg_true_iff _ _ _).2 ⟨j, hj, hy0⟩
      simp only [hashIterAddError] at hX hrun ⊢
      have hcb := callBlockO_exc (st := ⟨E1, st.out, st.heap, st.frames⟩) hrun
      erw [hcb]
      have hg1 : hashGet s'.heap ha = some (es, d, 0) := hashGet_upd (hX trivial _ _ _ rfl) (fun h => h) hh
      simp only [excFix_exc, popFrameSt, hfr, rescueO]
      simp only [List.headD_cons, List.tail_cons, runtimeError_catches]
      simp only [show ("RuntimeError" = "RangeError") = False by decide, and_false, false_and, ↓reduceIte, pickM,
        assign_run, bindO_ok, symLit_run, lit_run (fits_zero' c.mode)]
      have hlh2 : (E1.set "added" (.bool false)).lookup "h" = .ref "Hash" ha := by
        simp [E1, Env.set, Env.lookup, List.lookup, List.filter]
      rw [hlh2, dispatch_hash, hash_set (st := ⟨E1.set "added" (.bool false), s'.out, s'.heap, st.frames⟩) hg1 (by rfl)
        (Value.int 0)]
      simp only [bindO_ok, St.setHeap]
      have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
      refine ⟨St.mk (E1.set "added" (.bool false)) s'.out (s'.heap.set ha (.hash (hashInsert es (.sym "last") (.int 0)) d 0))
        st.frames, ?_, hashGet_of_eq (List.getElem?_set_self hlt), ho⟩
      simp [hany, E1, Env.set, Env.lookup, List.filter]
  obtain ⟨S2, hb, hg, ho⟩ := hb
  exact ⟨_, table_call (m := HashSliceConsInnerAdd.«hash_cons_inner_add») rfl rfl hb, hg, ho⟩

end SpinelSem.Specs.HashSliceConsInnerAdd
