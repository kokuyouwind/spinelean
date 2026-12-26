import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SumUntilStop
import SpinelSem.AseqSizeLemmas
import SpinelSem.BlockCtlLemmas
import SpinelSem.EnumLemmas
import SpinelSem.FoldLemmas

/-!
# tests/programs/sum_until_stop.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SumUntilStop.Code.<メソッド名>`）と、
それが評価器と一致すること（`SumUntilStop.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SumUntilStop.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SumUntilStop

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/sum_until_stop.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SumUntilStop.program =
      { stdout := "12\n-1\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `break` で抜けるブロックつきの `sum`: `x` の前の要素 `ys` の値を足せるなら、`x` で `break w` したときの値は `w`。 -/
theorem sum_arr_brk {mode : IntMode} {blk : List Value → St → Outcome Value} {b n : Nat} {ys zs : List Value} {x w v : Value}
    {g : Value → Value} {st : St} (ha : arrGet st.heap b = some (ys ++ x :: zs)) (hx : blk [x] st = (.error (.brk w), st))
    (hb : ∀ y ∈ ys, blk [y] st = (.ok (g y), st)) (hs : sumInts mode (.int 0) (ys.map g) = .ok v) (hn : ys.length < n) :
    blockSendO mode blk n (.ref "Array" b) "sum" [] st = (.ok w, st) := by
  have h := sumLoop_brk (chk := sumOk (blockSumO mode (.int 0))) (next := arrNext b) (g := g) hx ys [] 0 n hn
    (fun j hj => by rw [arrNext_eq ha, Nat.zero_add, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]) (by rw [arrNext_eq ha]; simp) hb (by simp [sumOk, blockSumO, hs])
  exact sumStopO_of_iter (by simp [sumIterO, h])

/-- **`total_or_stop(xs, stop)` は、`stop` が `xs` にあれば -1、なければ `xs` の合計**を返し、状態を変えない。
Spinel モードでは、途中の和が 64 ビットに収まることを前提にする（CRuby モードでは `Fits` はいつも成り立つ）。 -/
theorem total_or_stop_call (ms : Methods) (hms : ms.find? "total_or_stop" = some SumUntilStop.«total_or_stop») (b k : Nat)
    (xs : List Int) (s : Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hfit : ∀ i, Fits c.mode (0 + (xs.take i).sum)) :
    table ms (k + 1) "total_or_stop" [.ref "Array" b, .int s] c st = (.ok (.int (if s ∈ xs then -1 else xs.sum)), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("stop", .int s)] }
  have ha' : arrGet S.heap b = some (ints xs) := ha
  have hc1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have hb : ∀ x : Int, (blockM ["x"] ["x"] (do
      let _ ← if (← binop .eq (← var "x") (← var "stop")).truthy then (do breakM (← lit (-1))) else (do pure .nil)
      var "x")).run [.int x] c S = (if x = s then .error (.brk (.int (-1))) else .ok (.int x), S) := by
    intro x
    by_cases h : x = s
    · simp [S, h, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, breakM_run, handleO, excO, lit_run hc1]
    · simp [S, h, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, breakM_run, handleO, excO]
  refine table_call_pure (m := SumUntilStop.«total_or_stop») S hms rfl ?_ rfl rfl
  rw [SumUntilStop.Code.«total_or_stop_eq»]
  have hp : SumUntilStop.«total_or_stop».params = ["xs", "stop"] := rfl
  simp only [SumUntilStop.Code.«total_or_stop», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok]
  rw [show ({ st with env := [("xs", Value.ref "Array" b), ("stop", Value.int s)] } : St) = S from rfl, sendBlock_array]
  have hpure : ∀ ys : List Int, s ∉ ys → ∀ y ∈ ints ys, (blockM ["x"] ["x"] (do
      let _ ← if (← binop .eq (← var "x") (← var "stop")).truthy then (do breakM (← lit (-1))) else (do pure .nil)
      var "x")).run [y] c S = (.ok (id y), S) := by
    intro ys hys y hy
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    rw [hb n, if_neg (fun h : n = s => hys (h ▸ hn))]; rfl
  by_cases hs : s ∈ xs
  · obtain ⟨ys, zs, rfl, hys⟩ := List.eq_append_cons_of_mem hs
    have hsum := sumInts_ints (mode := c.mode) 0 ys (fun i => by
      have h := hfit (min i ys.length)
      rwa [List.take_append_of_le_length (Nat.min_le_right _ _), ← List.take_eq_take_min] at h)
    rw [if_pos hs]
    exact sum_arr_brk (g := id) (ys := ints ys) (x := .int s) (zs := ints zs) (by simpa [ints] using ha')
      (by rw [hb s, if_pos rfl]) (hpure ys hys) (by rw [List.map_id]; exact hsum) (by simp [ints] at hfuel ⊢; omega)
  · rw [if_neg hs]
    exact sum_arr_pure (g := id) ha' (hpure xs hs) (by simpa [ints] using hfuel)
      (by rw [List.map_id, sumInts_ints 0 xs hfit, Int.zero_add])

end SpinelSem.Specs.SumUntilStop
