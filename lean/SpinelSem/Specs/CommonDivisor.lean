import SpinelSem.SpecSupport
import SpinelSem.FromRuby.CommonDivisor
import SpinelSem.FoldLemmas
import SpinelSem.Specs.IntArrays

/-!
# tests/programs/common_divisor.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`CommonDivisor.Code.<メソッド名>`）と、
それが評価器と一致すること（`CommonDivisor.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/CommonDivisor.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.CommonDivisor

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/common_divisor.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel CommonDivisor.program =
      { stdout := "6\n2\n0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 名前 `:gcd` で渡したブロックの値。 -/
def gcdG (a x : Value) : Value := match a, x with
  | .int a, .int x => .int (Int.gcd a x : Int)
  | _, _ => .nil

/-- 全部の最大公約数（0 から始める）。 -/
def gcdAll (xs : List Int) : Int := xs.foldl (fun a x => (Int.gcd a x : Int)) 0

theorem injFold_gcd : ∀ (a : Int) (l : List Int),
    injFold gcdG (some (.int a)) (ints l) = some (.int (l.foldl (fun a x => (Int.gcd a x : Int)) a))
  | _, [] => rfl
  | a, x :: l => by
    simp only [ints, List.map_cons, injFold, gcdG, List.foldl_cons]
    exact injFold_gcd _ l

theorem dvd_foldl_gcd (d : Int) : ∀ (l : List Int) (a : Int),
    d ∣ l.foldl (fun a x => (Int.gcd a x : Int)) a ↔ d ∣ a ∧ ∀ x ∈ l, d ∣ x
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, dvd_foldl_gcd d l, Int.dvd_coe_gcd_iff]
    simp [and_assoc]

/-- **`gcdAll xs` は最大公約数**: `d` が割り切るのは、`xs` の要素をどれも割り切るとき、そのときに限る。 -/
theorem dvd_gcdAll (d : Int) (xs : List Int) : d ∣ gcdAll xs ↔ ∀ x ∈ xs, d ∣ x := by
  simp [gcdAll, dvd_foldl_gcd]

/-- **`common_divisor(xs)` は `xs` の全部の最大公約数 `gcdAll xs` を返し、状態を変えない。**
プログラムが `Integer#gcd` を定義していないことと、絶対値がモードの範囲と `while` の上限に収まることを前提にする。 -/
theorem common_divisor_call (ms : Methods) (hms : ms.find? "common_divisor" = some CommonDivisor.«common_divisor»)
    (hnd : NoDef ms (methodKey "Integer" "gcd")) (b k : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hacc : ∀ i, Fits c.mode (gcdAll (xs.take i))) (hfit : ∀ x ∈ xs, Fits c.mode (x.natAbs : Int) ∧ x.natAbs < c.fuel) :
    table ms (k + 2) "common_divisor" [.ref "Array" b] c st = (.ok (.int (gcdAll xs)), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hb : ∀ i (hi : i < (ints xs).length) m, injFold gcdG (some (.int 0)) ((ints xs).take i) = some m →
      (blockM ["__sr_1", "__sr_2"] ["__sr_1", "__sr_2"] (do
        dispatch (table ms (k + 1)) (← var "__sr_1") "gcd" [← var "__sr_2"])).run [m, (ints xs)[i]] c S =
        (.ok (gcdG m (ints xs)[i]), S) := by
    intro i hi m hm
    have hi' : i < xs.length := by simpa [ints] using hi
    rw [show (ints xs).take i = ints (xs.take i) by simp [ints, List.map_take], injFold_gcd] at hm
    cases hm
    have hx : (ints xs)[i] = .int xs[i] := by simp [ints]
    obtain ⟨h1, h2⟩ := hfit _ (List.getElem_mem hi')
    have h0 : ∀ l : List Int, 0 ≤ gcdAll l := by
      intro l
      rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
      · simp [gcdAll]
      · simp [gcdAll, List.foldl_append]
    have hg : Fits c.mode ((gcdAll (xs.take i)).natAbs : Int) := by rw [Int.natAbs_of_nonneg (h0 _)]; exact hacc i
    have hs := fun s => IntArrays.int_gcd_send ms hnd k (gcdAll (xs.take i)) xs[i] c s hg h1 h2
    rw [hx]
    simp only [gcdAll] at hs
    simp [S, gcdG, Block.run, blockM, blockO, bindParams, restoreVars, Env.set, List.lookup, rubym, hs]
  have hinj := injectO_pure (blk := fun ws s => Block.run (blockM ["__sr_1", "__sr_2"] ["__sr_1", "__sr_2"] (do
      dispatch (table ms (k + 1)) (← var "__sr_1") "gcd" [← var "__sr_2"])) ws c s)
    (next := arrNext b) (ys := ints xs) (g := gcdG) (init := some (.int 0)) (st := S) (bound := c.fuel)
    (fun i => arrNext_eq (show arrGet S.heap b = _ from ha) i) hb (by simpa [ints] using hfuel)
  refine table_call_pure (m := CommonDivisor.«common_divisor») S hms rfl ?_ rfl rfl
  rw [CommonDivisor.Code.«common_divisor_eq»]
  have hp : CommonDivisor.«common_divisor».params = ["xs"] := rfl
  simp only [CommonDivisor.Code.«common_divisor», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, lit_run hc0]
  rw [show ({ st with env := [("xs", Value.ref "Array" b)] } : St) = S from rfl, sendBlock_array]
  simp only [blockSendO]
  rw [hinj, injFold_gcd]
  rfl

end SpinelSem.Specs.CommonDivisor
