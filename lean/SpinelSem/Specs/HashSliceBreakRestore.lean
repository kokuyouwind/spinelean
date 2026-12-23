import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceBreakRestore
import SpinelSem.HashSliceConsWiRevLemmas

/-!
# tests/programs/hash_slice_break_restore.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceBreakRestore.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceBreakRestore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceBreakRestore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceBreakRestore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_break_restore.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceBreakRestore.program =
      { stdout := "1\n4\n1\n0\n2\n5\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_break_restore.rb のメソッド表。 -/
def hbMs : Methods := [HashSliceBreakRestore.«slice_count_then_add», HashSliceBreakRestore.«cons_count_then_add»]

theorem hbMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef hbMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 区切りを決まった数だけ数えて `break` で抜け、そのあと新しいキーを足す

`slice_count_then_add(h, n, m, k)` は `h.each_slice(n) { |s| break if c >= m; c += 1 }` のあとに `h[k] = 0` を実行して `c` を返す。
`each_slice` は `hash_each_slice_stopsETB` を `B` を真にして使う。`break` で抜けたときも Hash の「動いている `each` の数」が呼び出しの前の 0 に
戻っているので、`h[k] = 0` は RuntimeError にならない（`hash_set`）。外の `break` は `callBlockO_brkOut` が受け止める。
-/

/-- **`slice_count_then_add` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）で動いている `each` がない（数が 0）とき、
`slice_count_then_add(h, n, m, k)` は、組を `n` 個ずつに区切った `S = sliceLen L n` 個の区切りのうち前から `min S m` 個（`m` が負なら 0 個）を数えて返し、Hash は `k` に 0 を足したもの
（`hashInsert`）になる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、`0 < n < 2^62`（`each_slice` の引数の範囲）、
`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem slice_count_then_add_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n m t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (es, d, 0)) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) :
    ∃ st', table hbMs (kk + 8) "slice_count_then_add" [.ref "Hash" ha, .int n, .int m, .int t] c st =
      (.ok (.int ((min (sliceLen es.length n.toNat) m.toNat : Nat) : Int)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (hashInsert es (.int t) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  simp only [hSd]
  have hSL : ∀ i, i < S → i < L := fun i hi => by
    have h1 := (lt_sliceLen_iff hK).1 (hSd ▸ hi)
    have h2 : i ≤ i * K := Nat.le_mul_of_pos_right i hK
    omega
  let C := min S m.toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hbMs (kk + 7)) HashSliceBreakRestore.«slice_count_then_add».body c
        { st with env := ["h", "n", "m", "k"].zip [Value.ref "Hash" ha, .int K, .int m, .int t] } =
        (.ok (.int C), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (hashInsert es (.int t) (.int 0), d, 0) := by
    rw [HashSliceBreakRestore.Code.«slice_count_then_add_eq»]
    let Et : Nat → Env := fun j =>
      [("c", .int j), ("h", Value.ref "Hash" ha), ("n", Value.int K), ("m", Value.int m), ("k", Value.int t)]
    simp only [HashSliceBreakRestore.Code.«slice_count_then_add», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("n", Value.int K), ("m", Value.int m), ("k", Value.int t)] : Env) "c"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hln : (Et 0).lookup "n" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hln]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsETB (B := True) (W := fun _ => False) (k := kk + 4) (a := ha)
      (h := st.heap) (hbMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ _
        rw [hL, hSd] at hil
        let Ex : Env := (Et i).set "s" v
        have hlc : Ex.lookup "c" = .int i := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["s"] (yieldArgs ["s"] [v] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]; split <;> rfl
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 数えた数が m 個に達した: break で抜ける（ヒープは変えない）
          have hiC' : i = C := by simp only [C] at hiC ⊢; omega
          right; left
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, by simp only [C]; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["s"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp only [C] at hiC ⊢; omega
          have hc1 : Fits c.mode ((i : Int) + 1) := hfitL _ (by omega) (by have := hSL i hil; omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["s"] (Ex.set "c" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup])
    rw [hL, hSd] at hcase
    -- 回し切ったときも break で抜けたときも、ローカル変数は `Et C`、Hash は元のまま
    rcases hcase with ⟨v', rfl, -, hu, hSC, ho, hfr⟩ | ⟨e, rfl, ⟨rfl, hCS, ho, hfr⟩, hB⟩
    · have hCS : C = S := by simp only [C] at hSC ⊢; omega
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 := hashGet_upd hu id hh
      simp only [bindO_ok, Et, Env.lookup, List.lookup, show ("h" == "c") = false by decide, show ("h" == "h") = true from rfl,
        show ("k" == "c") = false by decide, show ("k" == "h") = false by decide, show ("k" == "n") = false by decide,
        show ("k" == "m") = false by decide, show ("k" == "k") = true from rfl, show ("c" == "c") = true from rfl, dispatch_hash]
      rw [hash_set (st := { env := Et S, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 rfl (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Et, List.lookup, show ("c" == "c") = true from rfl]
      simp only [hCS]
      refine ⟨_, rfl, ho, hashGet_of_eq ?_⟩
      · have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt]
    · have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 := hashGet_upd (hB trivial _ _ rfl) id hh
      simp only [bindO_ok, Et, Env.lookup, List.lookup, show ("h" == "c") = false by decide, show ("h" == "h") = true from rfl,
        show ("k" == "c") = false by decide, show ("k" == "h") = false by decide, show ("k" == "n") = false by decide,
        show ("k" == "m") = false by decide, show ("k" == "k") = true from rfl, show ("c" == "c") = true from rfl, dispatch_hash]
      rw [hash_set (st := { env := Et C, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 rfl (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Et, List.lookup, show ("c" == "c") = true from rfl]
      refine ⟨_, rfl, ho, hashGet_of_eq ?_⟩
      · have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt]
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashSliceBreakRestore.«slice_count_then_add») rfl rfl hb, ho, hg⟩

/-!
### 窓を決まった数だけ数えて `break` で抜け、そのあと新しいキーを足す

`cons_count_then_add(h, n, m, k)` は `h.each_cons(n) { |w| break if c >= m; c += 1 }` のあとに `h[k] = 0` を実行して `c` を返す。
`each_cons` は `hash_each_cons_stopsETB` を `B` を真にして使う。`break` で抜けたときも Hash の「動いている `each` の数」が呼び出しの前の 0 に
戻っているので、`h[k] = 0` は RuntimeError にならない（`hash_set`）。外の `break` は `callBlockO_brkOut` が受け止める。
-/

/-- **`cons_count_then_add` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）で動いている `each` がない（数が 0）とき、
`cons_count_then_add(h, n, m, k)` は、長さ `n` の `S = L + 1 - n` 個の窓のうち前から `min S m` 個（`m` が負なら 0 個）を数えて返し、Hash は `k` に 0 を足したもの
（`hashInsert`）になる。`break` で抜けても RuntimeError にならない。出力は変えない。前提は、`0 < n < 2^62`（`each_cons` の引数の範囲）、
`L` が繰り返しの上限より小さいこと（Spinel モードでは `Integer` の上限より小さいこと）。 -/
theorem cons_count_then_add_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n m t : Int) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (es, d, 0)) (hn : 0 < n) (hn' : n < 2 ^ 62)
    (hfuel : es.length < c.fuel) (hmode : c.mode = .cruby ∨ es.length < 9223372036854775807) :
    ∃ st', table hbMs (kk + 8) "cons_count_then_add" [.ref "Hash" ha, .int n, .int m, .int t] c st =
      (.ok (.int ((min (es.length + 1 - n.toNat) m.toNat : Nat) : Int)), st') ∧ st'.out = st.out ∧
      hashGet st'.heap ha = some (hashInsert es (.int t) (.int 0), d, 0) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, n = (K : Int) := ⟨n.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hmode ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hSL : ∀ i, i < S → i < L := fun i hi => by omega
  let C := min S m.toNat
  have hfitL : ∀ x : Int, 0 ≤ x → x ≤ L → Fits c.mode x := fun x h0 h1 =>
    fits_of_or (hmode.imp id (fun h => ⟨h0, by omega⟩))
  have hb : ∃ S2, denote (table hbMs (kk + 7)) HashSliceBreakRestore.«cons_count_then_add».body c
        { st with env := ["h", "n", "m", "k"].zip [Value.ref "Hash" ha, .int K, .int m, .int t] } =
        (.ok (.int C), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (hashInsert es (.int t) (.int 0), d, 0) := by
    rw [HashSliceBreakRestore.Code.«cons_count_then_add_eq»]
    let Et : Nat → Env := fun j =>
      [("c", .int j), ("h", Value.ref "Hash" ha), ("n", Value.int K), ("m", Value.int m), ("k", Value.int t)]
    simp only [HashSliceBreakRestore.Code.«cons_count_then_add», RubyM.bind_run, var_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEt0 : Env.set ([("h", Value.ref "Hash" ha), ("n", Value.int K), ("m", Value.int m), ("k", Value.int t)] : Env) "c"
        (Value.int 0) = Et 0 := by
      simp [Et, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [hEt0]
    have hlh : (Et 0).lookup "h" = .ref "Hash" ha := by simp [Et, Env.lookup, List.lookup]
    have hln : (Et 0).lookup "n" = .int K := by simp [Et, Env.lookup, List.lookup]
    simp only [hlh, hln]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ C ∧ s.out = st.out ∧ s.frames = Et i :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧ C < S ∧
      s.out = st.out ∧ s.frames = Et C :: st.frames
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsETB (B := True) (W := fun _ => False) (k := kk + 4) (a := ha)
      (h := st.heap) (hbMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) id (fun _ _ h => h) hh
      Y { env := Et 0, out := st.out, heap := st.heap, frames := Et 0 :: st.frames } J Q trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h _ => h) (fun _ _ _ h _ _ => h) ⟨Nat.zero_le _, rfl, rfl⟩
      (by
        intro i hil s v ⟨hiC, ho, hfr⟩ _ _
        rw [hL, hSd] at hil
        let Ex : Env := (Et i).set "w" v
        have hlc : Ex.lookup "c" = .int i := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Et, Env.set, Env.lookup, List.lookup]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams (Et i) ["w"] (yieldArgs ["w"] [v] s.heap) = Ex := by
          simp [yieldArgs, bindParams, Ex]; split <;> rfl
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlc, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_ge]
        simp only [liftE, bindO_ok]
        by_cases hge : (i : Int) ≥ m
        · -- 数えた数が m 個に達した: break で抜ける（ヒープは変えない）
          have hiC' : i = C := by simp only [C] at hiC ⊢; omega
          right; left
          simp only [decide_eq_true hge, Value.truthy, ↓reduceIte, RubyM.bind_run, breakM_run]
          refine ⟨_, _, _, rfl, by simp, fun _ => HeapUpd.refl _ _, fun _ => ⟨rfl, by simp only [C]; omega, ho, ?_⟩⟩
          show restoreVars (Et i) ["w"] Ex :: st.frames = Et C :: st.frames
          rw [← hiC']
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup]
        · left
          have hiC' : i + 1 ≤ C := by simp only [C] at hiC ⊢; omega
          have hc1 : Fits c.mode ((i : Int) + 1) := hfitL _ (by omega) (by have := hSL i hil; omega)
          simp only [decide_eq_false hge, Value.truthy, Bool.false_eq_true, ite_false, RubyM.bind_run, bindO_ok,
            RubyM.pure_run, var_run, hlc, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
          rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
          simp only [liftE, bindO_ok, assign_run, retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, hiC', ho, ?_⟩
          show restoreVars (Et i) ["w"] (Ex.set "c" _) :: st.frames = Et (i + 1) :: st.frames
          simp [restoreVars, Ex, Et, Env.set, List.filter, List.lookup])
    rw [hL, hSd] at hcase
    -- 回し切ったときも break で抜けたときも、ローカル変数は `Et C`、Hash は元のまま
    rcases hcase with ⟨v', rfl, -, hu, hSC, ho, hfr⟩ | ⟨e, rfl, ⟨rfl, hCS, ho, hfr⟩, hB⟩
    · have hCS : C = S := by simp only [C] at hSC ⊢; omega
      have hcb := callBlockO_ok (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 := hashGet_upd hu id hh
      simp only [bindO_ok, Et, Env.lookup, List.lookup, show ("h" == "c") = false by decide, show ("h" == "h") = true from rfl,
        show ("k" == "c") = false by decide, show ("k" == "h") = false by decide, show ("k" == "n") = false by decide,
        show ("k" == "m") = false by decide, show ("k" == "k") = true from rfl, show ("c" == "c") = true from rfl, dispatch_hash]
      rw [hash_set (st := { env := Et S, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 rfl (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Et, List.lookup, show ("c" == "c") = true from rfl]
      simp only [hCS]
      refine ⟨_, rfl, ho, hashGet_of_eq ?_⟩
      · have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt]
    · have hcb := callBlockO_brkOut (st := ⟨Et 0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hg1 := hashGet_upd (hB trivial _ _ rfl) id hh
      simp only [bindO_ok, Et, Env.lookup, List.lookup, show ("h" == "c") = false by decide, show ("h" == "h") = true from rfl,
        show ("k" == "c") = false by decide, show ("k" == "h") = false by decide, show ("k" == "n") = false by decide,
        show ("k" == "m") = false by decide, show ("k" == "k") = true from rfl, show ("c" == "c") = true from rfl, dispatch_hash]
      rw [hash_set (st := { env := Et C, out := s'.out, heap := s'.heap, frames := st.frames }) hg1 rfl (Value.int 0)]
      simp only [bindO_ok, St.setHeap, Et, List.lookup, show ("c" == "c") = true from rfl]
      refine ⟨_, rfl, ho, hashGet_of_eq ?_⟩
      · have hlt : ha < s'.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hg1)).1
        simp [hlt]
  obtain ⟨S2, hb, ho, hg⟩ := hb
  exact ⟨_, table_call (m := HashSliceBreakRestore.«cons_count_then_add») rfl rfl hb, ho, hg⟩

end SpinelSem.Specs.HashSliceBreakRestore
