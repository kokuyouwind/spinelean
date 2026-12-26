import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PeakTemperature
import SpinelSem.FoldLemmas
import SpinelSem.ErrinfoLemmas

/-!
# tests/programs/peak_temperature.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PeakTemperature.Code.<メソッド名>`）と、
それが評価器と一致すること（`PeakTemperature.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PeakTemperature.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PeakTemperature

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/peak_temperature.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PeakTemperature.program =
      { stdout := "25\n\"unknown\"\n\"unknown\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 比べられない測定値

`peak(first, second)` は、整数2つなら大きいほうを、片方が整数でもう片方が文字列なら `"unknown"` を返す。どの整数と文字列でも成り立つ。
`max` が ArgumentError になることは、CRuby の `ary_max_generic` を写した意味論（`scalarPickE`）で決まる。
-/

/-- メソッド表。 -/
abbrev methods : Methods := [PeakTemperature.«peak»]

/-- `readings` に入れた配列を置いた後の状態。 -/
def after (st : St) (a b : Value) : St := { st with heap := st.heap ++ [.arr [a, b]] }

/-- 中で配列を1つ作るほかは、状態を変えずに `v` を返すこと。 -/
def Peak (a b v : Value) : Prop :=
  ∀ (k : Nat) (c : Ctx) (st : St), table methods (k + 1) "peak" [a, b] c st = (.ok v, after st a b)

theorem new_arr (st : St) (xs : List Value) : arrGet (st.heap ++ [.arr xs]) st.heap.length = some xs := by
  simp [arrGet]

/-- 整数と文字列を比べた `max` は ArgumentError。 -/
theorem max_mixed {m : IntMode} {st : St} {i : Nat} (n : Int) (s : String) {a b : Value}
    (hv : (a = .int n ∧ b = .str s) ∨ (a = .str s ∧ b = .int n)) (h : arrGet st.heap i = some [a, b]) :
    ∃ msg, arraySendO m i "max" [] st = (.error (.exc "ArgumentError" msg), st) := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [arraySendO, h]
    exact ⟨_, rfl⟩

/-- `peak` の本体は、配列を作って `max` を呼び、その結果に `rescue` を当てたもの。 -/
theorem peak_run {a b v : Value}
    (h : ∀ (m : IntMode) (st : St) (i : Nat), arrGet st.heap i = some [a, b] →
      arraySendO m i "max" [] st = (.ok v, st) ∨
        v = .str "unknown" ∧ ∃ msg, arraySendO m i "max" [] st = (.error (.exc "ArgumentError" msg), st))
    (hr : ∀ (h : Heap) (i : Nat), arrGet h i = some [a, b] → objCmpRoute [] (arrGet h i) = false) : Peak a b v := by
  intro k c st
  refine table_call (m := PeakTemperature.«peak»)
    (st2 := { after st a b with env := [("readings", .ref "Array" st.heap.length), ("first", a), ("second", b)] }) rfl rfl ?_
  rw [PeakTemperature.Code.«peak_eq»]
  have ha := new_arr st [a, b]
  have h1 := h c.mode { after st a b with env := [("readings", .ref "Array" st.heap.length), ("first", a), ("second", b)] } _ ha
  have h2 := dispatch_array_cmp (table methods k) (c := c) (st := { after st a b with env := [("readings", .ref "Array" st.heap.length), ("first", a), ("second", b)] })
    _ (.inr (.inl rfl)) [] (hr (after st a b).heap _ ha)
  replace h1 := h1.imp (fun h1 => h2.trans (by rw [h1, aryOrderO_ok]))
    fun ⟨hv, msg, h1⟩ => And.intro hv (Exists.intro msg (h2.trans (by rw [h1, aryOrderO_exc])))
  simp only [after] at h1
  simp [rubym, PeakTemperature.Code.«peak», PeakTemperature.«peak», rescueM, arrLit, allocO, Env.lookup, Env.set, List.lookup,
    after]
  rcases h1 with h1 | ⟨rfl, msg, h1⟩
  · simp [h1, rescueO]
  · have hc := classAncestorsH_reserved (st.heap ++ [.arr [a, b]]) "ArgumentError" "ArgumentError" (by decide) (by decide)
    rw [List.contains_iff_mem] at hc
    simp [h1, rescueO, rescueSelect, RescueArm.catches, hc, pickM, strLit, liftE,
      show evalStr "unknown" = .ok (.str "unknown") from rfl]

/-- **整数2つなら、大きいほうを返す。** -/
theorem peak_numbers (a b : Int) : Peak (.int a) (.int b) (.int (max a b)) := by
  refine peak_run (fun m st i h => .inl ?_) (fun h i ha => by simp [ha, objCmpRoute, Value.isUserObj])
  rw [arr_max_run (ns := [a, b]) h]
  simp [intsMax]

/-- **片方が整数でもう片方が文字列なら、`"unknown"` を返す。** -/
theorem peak_text (n : Int) (s : String) : Peak (.int n) (.str s) (.str "unknown") ∧ Peak (.str s) (.int n) (.str "unknown") :=
  ⟨peak_run (fun _ _ _ h => .inr ⟨rfl, max_mixed n s (.inl ⟨rfl, rfl⟩) h⟩) (fun h i ha => by simp [ha, objCmpRoute, Value.isUserObj]),
   peak_run (fun _ _ _ h => .inr ⟨rfl, max_mixed n s (.inr ⟨rfl, rfl⟩) h⟩) (fun h i ha => by simp [ha, objCmpRoute, Value.isUserObj])⟩

end SpinelSem.Specs.PeakTemperature
