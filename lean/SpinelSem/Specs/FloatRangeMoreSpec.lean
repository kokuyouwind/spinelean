import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatRangeMoreSpec
import SpinelSem.FloatRangeMoreLemmas

/-!
# tests/programs/float_range_more_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatRangeMoreSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatRangeMoreSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatRangeMoreSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatRangeMoreSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_range_more_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatRangeMoreSpec.program =
      { stdout := "10\n10\n0\n-3\ntrue\nfalse\nfalse\n[1, 2.5]\n[nil, nil]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階98: Float の Range の残り

docs/decisions/2026-12-05-float-range-more.md。補題は `lean/SpinelSem/FloatRangeMoreLemmas.lean`。

- `int_sum_call`: `int_sum(a, b)`（`a` は Integer、`b` は NaN でない Float）は、`(a..b).each` が渡す Integer `a`, `a + 1`, ...,
  `a + N - 1` の和。`N` は `frangeIn` が真になる回数（`a + i <= b` を正確に比べる。`frangeIn_of_le` で前に向かって閉じている）
- `in10_call`: `in10?(a, b)` は `0 <= a`・`a <= 10`・`a <= b`・`b <= 10`（`(0..10).cover?(a..b)`。Integer と Float は正確に比べる）
- `bounds_call`: `bounds(a, b)`（`a` は Integer、`b` は NaN でない Float）は `[min, max]` の新しい配列（`a > b` なら `[nil, nil]`）
-/

/-- `a` から `n` 個の Integer の和 `a + (a + 1) + ... + (a + n - 1)`。 -/
def isum (a : Int) : Nat → Int
  | 0 => 0
  | i + 1 => isum a i + (a + i)

theorem isum_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n, 0 ≤ isum a n
  | 0 => by simp [isum]
  | n + 1 => by have := isum_nonneg ha n; simp only [isum]; omega

theorem isum_mono {a : Int} (ha : 0 ≤ a) {i : Nat} : ∀ n, i ≤ n → isum a i ≤ isum a n
  | 0, h => by obtain rfl : i = 0 := by omega
               exact Int.le_refl _
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · have := isum_mono ha (i := i) n (by omega); simp only [isum]; omega
    · obtain rfl : i = n + 1 := by omega
      exact Int.le_refl _

/-- **`int_sum(a, b)` の仕様**（`a` は Integer、`b` は NaN でない Float）: `(a..b).each` が `a + i` を渡すのが `i < N` のとき
（`frangeIn`）なら、和 `isum a N` を返し、状態を変えない。Spinel モードでは `a ≥ 0` で、和が int64 に収まること。
繰り返しの上限は `N` より大きいこと。 -/
theorem int_sum_call (ms : Methods) (hf : ms.find? "int_sum" = some FloatRangeMoreSpec.«int_sum») (a : Int) (b : Float.Model)
    (N k : Nat) (c : Ctx) (st : St) (hn : (cmpIntFloat a b).isSome = true)
    (hlt : ∀ i, i < N → frangeIn a (.float b) false i = true) (hge : frangeIn a (.float b) false N = false)
    (hm : c.mode = .cruby ∨ (0 ≤ a ∧ isum a N ≤ 9223372036854775807)) (hfuel : N < c.fuel) :
    table ms (k + 1) "int_sum" [.int a, .float b] c st = (.ok (.int (isum a N)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ N → Fits c.mode (isum a i) := fun i hi => by
    rcases hm with h | ⟨ha, hs⟩
    · exact .inl h
    · have h1 := isum_mono ha N hi
      have h0 := isum_nonneg ha i
      exact fits_of_nonneg h0 (by omega)
  let S : Nat → St := fun i =>
    { env := [("t", .int (isum a i)), ("a", .int a), ("b", .float b)], out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["i"] ["i"] (do assign "t" (← binop .add (← var "t") (← var "i")))).run ws c s
  have hE : blockSendO c.mode blk c.fuel (.frange (.int a) (.float b) false) "each" [] (S 0) =
      (.ok (.frange (.int a) (.float b) false), S N) := by
    have hstep : ∀ i, i < N → ∀ s, s = S i → ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode (isum a i + (a + i)) := hfit (i + 1) (by omega)
      refine ⟨.int (isum a (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, isum]
    obtain ⟨s', h, hs'⟩ := each_frange_inv (mode := c.mode) (blk := blk) (bound := c.fuel) (st := S 0) hlt hge
      (fun i s => s = S i) hstep hfuel rfl
    rw [h, hs']
  refine table_call_pure (m := FloatRangeMoreSpec.«int_sum») (S N) hf rfl ?_ rfl
  rw [FloatRangeMoreSpec.Code.«int_sum_eq»]
  have hs0 : St.mk (Env.set [("a", Value.int a), ("b", Value.float b)] "t" (.int 0)) st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, isum]
  have hp : FloatRangeMoreSpec.«int_sum».params = ["a", "b"] := rfl
  simp only [FloatRangeMoreSpec.Code.«int_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.float b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_if false a b hn, bindO_ok, sendBlock_frange (lo := .int a) (f := "each") (hb := rfl), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- NaN でない Float はどの Integer とも比べられる。 -/
theorem cmpIntFloat_isSome_of {n n' : Int} {b : Float.Model} (h : (cmpIntFloat n b).isSome = true) :
    (cmpIntFloat n' b).isSome = true := by
  unfold cmpIntFloat at h ⊢
  split at h <;> simp_all

/-- `(0..10).cover?(a..b)`（`a` は Integer、`b` は NaN でない Float）の値。 -/
theorem cover10 {a : Int} {b : Float.Model} (hn : (cmpIntFloat a b).isSome = true) :
    coverRangeR (.int 0) (.int 10) false (.int a) (.float b) false =
      (decide (0 ≤ a) && decide (a ≤ 10) && ordLe (cmpIntFloat a b) && ordGe (cmpIntFloat 10 b)) := by
  have h10 : (cmpIntFloat 10 b).isSome = true := cmpIntFloat_isSome_of hn
  simp only [coverRangeR, rLess, numOrd, RangeEnd.toValue, Option.getD_some, cmp_ne_gt, Bool.false_eq_true, ite_false,
    beq_self_eq_true, ite_true]
  cases h1 : cmpIntFloat a b <;> cases h2 : cmpIntFloat 10 b <;> simp_all [ordLe, ordGe] <;>
    rename_i o1 o2 <;> cases o1 <;> cases o2 <;> simp [ord_facts] <;> omega

/-- **`in10?(a, b)` の仕様**（`a` は Integer、`b` は NaN でない Float）: `(0..10).cover?(a..b)` は、`a..b` が空でなく
（`a <= b`）、`0 <= a <= 10` で、`b <= 10` のとき true（状態は変えない）。 -/
theorem in10_call (ms : Methods) (hf : ms.find? "in10?" = some FloatRangeMoreSpec.«in10?») (a : Int) (b : Float.Model)
    (k : Nat) (c : Ctx) (st : St) (hn : (cmpIntFloat a b).isSome = true) (h10 : Fits c.mode 10 := by exact fits_of_le (by decide) (by decide)) :
    table ms (k + 1) "in10?" [.int a, .float b] c st =
      (.ok (.bool (decide (0 ≤ a) && decide (a ≤ 10) && ordLe (cmpIntFloat a b) && ordGe (cmpIntFloat 10 b))), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  refine table_call_pure { st with env := [("a", .int a), ("b", .float b)] } hf rfl ?_ rfl rfl
  show denote (table ms k) FloatRangeMoreSpec.«in10?».body c { st with env := [("a", .int a), ("b", .float b)] } = _
  rw [FloatRangeMoreSpec.Code.«in10?_eq»]
  simp only [FloatRangeMoreSpec.Code.«in10?», RubyM.bind_run, lit_run hc0, lit_run h10, bindO_ok, rangeM_run, var_run]
  simp only [Env.lookup_cons, show ("b" = "a") = False by decide, ↓reduceIte]
  rw [rangeM_if false a b hn, bindO_ok, dispatch_range_cover_frange, cover10 hn]

/-- **`bounds(a, b)` の仕様**（`a` は Integer、`b` は NaN でない Float）: `(a..b).minmax` は `[min, max]` の新しい配列
（番地はいまのヒープの長さ）。`a <= b` なら `[a, b]`、`a > b` なら `[nil, nil]`（CRuby の `range_min`・`range_max`）。 -/
theorem bounds_call (ms : Methods) (hf : ms.find? "bounds" = some FloatRangeMoreSpec.«bounds»)
    (hms : NoDef ms "Range#minmax") (a : Int) (b : Float.Model) (k : Nat) (c : Ctx) (st : St)
    (hn : (cmpIntFloat a b).isSome = true) :
    table ms (k + 2) "bounds" [.int a, .float b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++
        [.arr (if ordLe (cmpIntFloat a b) then [.int a, .float b] else [.nil, .nil])] }) := by
  let L : List Value := if ordLe (cmpIntFloat a b) then [.int a, .float b] else [.nil, .nil]
  have hmm : ∃ m, frangeMax (.int a) (.float b) false = .ok m ∧ [frangeMin (.int a) (.float b) false, m] = L := by
    cases h1 : cmpIntFloat a b with
    | none => simp [h1] at hn
    | some o => cases o <;> simp [frangeMax, frangeMin, numOrd, RangeEnd.toValue, h1, L, ordLe]
  obtain ⟨m, hmax, hL⟩ := hmm
  have hS : ∀ s : St, s.heap = st.heap →
      dispatch (table ms (k + 1)) (.frange (.int a) (.float b) false) "minmax" [] c s =
        (.ok (.ref "Array" st.heap.length), { s with heap := st.heap ++ [.arr L] }) := by
    intro s hs
    have hfb : frangeFallback (.float b) "minmax" = true := by first | decide | rfl
    simp only [dispatch, dispatchO, hfb, RangeEnd.isStr_int, Bool.false_and, Bool.not_false, Bool.and_self, ite_true]
    rw [frange_minmax_call hms hmax, hL, hs]
  have h := table_call (k := k + 1) (c := c) (st := st) (m := FloatRangeMoreSpec.«bounds») (vs := [.int a, .float b])
    (st2 := { st with env := [("a", .int a), ("b", .float b)], heap := st.heap ++ [.arr L] })
    (v := .ref "Array" st.heap.length) hf rfl (by
      rw [FloatRangeMoreSpec.Code.«bounds_eq»]
      have hp : FloatRangeMoreSpec.«bounds».params = ["a", "b"] := rfl
      simp only [FloatRangeMoreSpec.Code.«bounds», RubyM.bind_run, var_run, bindO_ok, hp, List.zip_cons_cons,
        List.zip_nil_left]
      simp only [Env.lookup_cons, show ("b" = "a") = False by decide, ↓reduceIte]
      rw [rangeM_if false a b hn, bindO_ok]
      exact hS _ rfl)
  rw [h]

end SpinelSem.Specs.FloatRangeMoreSpec
