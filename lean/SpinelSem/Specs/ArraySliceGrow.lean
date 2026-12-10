import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArraySliceGrow
import SpinelSem.ArrSliceGrowLemmas
import SpinelSem.ElemsEachPushLemmas
import SpinelSem.RangeHashFindLemmas

/-!
# tests/programs/array_slice_grow.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArraySliceGrow.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArraySliceGrow.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArraySliceGrow.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArraySliceGrow

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_slice_grow.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArraySliceGrow.program =
      { stdout := "[2, 1]\n[1, 2, 0, 0]\n[1, 1, 1]\n[2, 2, 1]\n[1, 2, 3, 0, 0]\n[2, 2, 2]\n[1, 2, 3, 4, 0, 0]\n[]\n[5, 5, 5, 5]\n[:a, :a, :a]\n[7]\n[1, 2, 3, 1, 3]\n[[1, 2], [3]]\n[1, 2, 3, 8, 9]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- array_slice_grow.rb のメソッド表。 -/
def rfMs : Methods := [ArraySliceGrow.«repeat_first»]

/-!
### 要素が1つの配列を、区切りの最初の要素で伸ばす

`repeat_first(xs, k, m)` は `xs.each_slice(k) { |s| xs << s[0] if xs.size < m }; xs`。要素が1つの配列では区切りの大きさが
1 になり（`sliceCap_single`。CRuby の `limit_by_enum_size`）、区切りはどれも満ちて `each` の途中で渡るので、ブロックが足した
要素も続けて回る（`eachSliceO_grow`）。以前の意味論は大きさを `k` のまま回していたので、`k ≥ 2` なら要素2つで止まっていた。
-/

/-- **`repeat_first` の仕様**: 番地 `aa` の配列が要素1つ `[x]` のとき、`repeat_first(xs, k, m)`（`0 < k`、`1 ≤ m`）は配列を
`x` が `m` 個の配列に伸ばして返す。出力は変えない。前提は、`m` が繰り返しの上限より小さいこと。 -/
theorem repeat_first_call (kk aa : Nat) (x : Value) (K m : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some [x]) (hK : 0 < K) (hm : 1 ≤ m) (hfuel : m < c.fuel) :
    ∃ st', table rfMs (kk + 1) "repeat_first" [.ref "Array" aa, .int K, .int m] c st = (.ok (.ref "Array" aa), st') ∧
      st'.out = st.out ∧ arrGet st'.heap aa = some (List.replicate m x) := by
  let call := table rfMs kk
  let E0 : Env := [("xs", Value.ref "Array" aa), ("k", Value.int K), ("m", Value.int m)]
  have hb : ∃ S2, denote call ArraySliceGrow.«repeat_first».body c
        { st with env := ["xs", "k", "m"].zip [Value.ref "Array" aa, .int K, .int m] } =
        (.ok (.ref "Array" aa), S2) ∧ S2.out = st.out ∧ arrGet S2.heap aa = some (List.replicate m x) := by
    rw [ArraySliceGrow.Code.«repeat_first_eq»]
    simp only [ArraySliceGrow.Code.«repeat_first», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa), ("k", Value.int K), ("m", Value.int m)] = E0 from rfl, hlx, hlk, bindO_ok]
    rw [sendBlock_array]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["s"] ["s"] _).run ws c s) = B
    let I : Nat → St → Prop := fun i s => s.env = E0 ∧ s.out = st.out ∧ s.frames = st.frames ∧
      arrGet s.heap aa = some (List.replicate (min (i + 1) m) x)
    obtain ⟨s', h, he, ho, -, hag⟩ := eachSliceO_grow (blk := B) (recv := .ref "Array" aa) (bound := c.fuel)
      (st := { env := E0, out := st.out, heap := st.heap, frames := st.frames }) hK (sliceCap_single hK ha) Nat.one_pos m I
      (by
        intro i hi s ⟨he, ho, hfr, hag⟩
        have hmin : min (i + 1) m = i + 1 := by omega
        rw [hmin] at hag
        refine ⟨_, hag, by simp, ?_⟩
        have hsl : ((List.replicate (i + 1) x).drop (i * 1)).take 1 = [x] := by
          simp [List.drop_replicate]
        rw [hsl]
        let q := s.heap.length
        let H := s.heap ++ [HeapObj.arr [x]]
        have hqg : arrGet H q = some [x] := arrGet_append_self _ _
        have hag' : arrGet H aa = some (List.replicate (i + 1) x) := arrGet_append_left hag
        have hal : aa < H.length := arrGet_lt hag'
        subst hB
        obtain ⟨env0, out0, heap0, fr0⟩ := s
        simp only at he ho hfr hag hqg hag' hal q H
        subst he ho hfr
        simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
          bindParams, List.headD_cons, RubyM.bind_run, var_run]
        simp only [Env.lookup_set_of_ne _ _ (show "xs" ≠ "s" by decide), hlx, dispatch_array, bindO_ok]
        rw [arr_size_run rfl hag']
        have hlm : (Env.set E0 "s" (.ref "Array" heap0.length)).lookup "m" = .int m := by
          simp [E0, Env.set, Env.lookup, List.lookup]
        simp only [hlm, bindO_ok, List.length_replicate]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
        simp only [liftE, bindO_ok]
        by_cases hlt : i + 1 < m
        · simp only [show ((i + 1 : Nat) : Int) < (m : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
            RubyM.bind_run, var_run, Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "xs" ≠ "s" by decide), hlx,
            bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run rfl hqg]
          simp only [bindO_ok, arrIndex, normIndex]
          rw [arr_shovel_run rfl hag']
          refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
          · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
          · show arrGet (H.set aa (.arr (List.replicate (i + 1) x ++ [x]))) aa = _
            rw [arrGet_set_self hal, show min (i + 1 + 1) m = i + 1 + 1 by omega, List.replicate_succ' (n := i + 1)]
        · simp only [show ¬ (((i + 1 : Nat) : Int) < (m : Int)) by omega, decide_false, Value.truthy,
            Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
          refine ⟨_, _, rfl, ?_, rfl, rfl, ?_⟩
          · simp [restoreVars, E0, Env.set, List.filter, List.lookup]
          · rw [show min (i + 1 + 1) m = i + 1 by omega]
            exact hag')
      (fun s ⟨_, _, _, hag⟩ => ⟨_, hag, by simp⟩) hfuel ⟨rfl, rfl, rfl, by simpa [show min 1 m = 1 by omega] using ha⟩
    refine ⟨s', ?_, ho, by rwa [show min (m + 1) m = m by omega] at hag⟩
    have h' : blockSendO c.mode B c.fuel (.ref "Array" aa) "each_slice" [.int K]
        { env := E0, out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" aa), s') := by
      simpa [blockSendO] using h
    rw [h']
    simp [bindO, he, hlx]
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := ArraySliceGrow.«repeat_first») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.ArraySliceGrow
