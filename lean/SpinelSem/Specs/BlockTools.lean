import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BlockTools
import SpinelSem.BlockBuiltinLemmas
import SpinelSem.Specs.Grades

/-!
# tests/programs/block_tools.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BlockTools.Code.<メソッド名>`）と、
それが評価器と一致すること（`BlockTools.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BlockTools.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BlockTools

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/block_tools.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BlockTools.program =
      { stdout := "5050\n0\n55\n2\n3\n[6, 15, 7]\n3...\n2...\n1...\nA\nB\nC\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby SpinelSem.Specs.Grades

/-- 本体の繰り返しが済んだ後の、引数の表と `s` の値。 -/
private def env2 (x y : String) (a b : Int) (s : String) (v : Int) : Env := [(s, .int v), (x, .int a), (y, .int b)]

/-! ### sum_upto（upto） -/

/-- **`sum_upto(a, b)` の仕様**: `a + (a + 1) + ... + b`（`rangeSum a b`。a > b なら 0）を返し、状態を変えない。
Spinel モードでは a ≥ 0 で和が int64 に収まること。繰り返しの上限は回数より大きいこと。 -/
theorem sum_upto_call (ms : Methods) (hf : ms.find? "sum_upto" = some BlockTools.«sum_upto») (a b : Int) (k : Nat)
    (c : Ctx) (st : St) (hm : c.mode = .cruby ∨ (0 ≤ a ∧ rangeSum a b ≤ 9223372036854775807))
    (hfuel : rangeLen a b false < c.fuel) :
    table ms (k + 1) "sum_upto" [.int a, .int b] c st = (.ok (.int (rangeSum a b)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ rangeLen a b false → Fits c.mode (psum a i) := fun i hi => by
    rcases hm with h | ⟨ha, hs⟩
    · exact .inl h
    · have h1 := psum_mono ha (rangeLen a b false) hi
      have h0 := psum_nonneg ha i
      exact fits_of_nonneg h0 (by simp only [rangeSum] at hs; omega)
  let S : Nat → St := fun i =>
    { env := [("s", .int (psum a i)), ("a", .int a), ("b", .int b)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table ms k) (.int a) "upto" [.int b]
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))) c (S 0) =
      (.ok (.int a), S (rangeLen a b false)) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))).run ws c s
    have hstep : ∀ i, i < rangeLen a b false → ∀ s, s = S i → ∃ v s',
        blk [.int (a + i)] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode (psum a i + (a + i)) := hfit (i + 1) (by omega)
      refine ⟨.int (psum a (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, psum]
    obtain ⟨s', h, hs'⟩ := upto_inv (blk := blk) (bound := c.fuel) (st := S 0) (fun i s => s = S i) hstep hfuel rfl
    rw [sendBlock_int, ← hs']; exact h
  refine table_call_pure (m := BlockTools.«sum_upto») (S (rangeLen a b false)) hf rfl ?_ rfl
  rw [BlockTools.Code.«sum_upto_eq»]
  have hs0 : ({ env := Env.set [("a", Value.int a), ("b", Value.int b)] "s" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, psum]
  have hp : BlockTools.«sum_upto».params = ["a", "b"] := rfl
  simp only [BlockTools.Code.«sum_upto», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.int b) (by simp [S, Env.lookup_cons]), bindO_ok,
    hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, rangeSum]

example : rangeSum 1 100 = 5050 := by decide +kernel

/-! ### sum_downto（downto） -/

/-- a から1つずつ減らして i 個の整数の和 `a + (a - 1) + ... + (a - i + 1)`。 -/
def dsum (a : Int) : Nat → Int
  | 0 => 0
  | i + 1 => dsum a i + (a - i)

/-- `a.downto(b)` で足す和（仕様）。 -/
def downSum (a b : Int) : Int := dsum a (downLen a b)

/-- 逆から足しても同じ: `a.downto(b)` の和は `b.upto(a)` の和。 -/
theorem dsum_eq_psum (a : Int) : ∀ n : Nat, dsum a n = psum (a - n + 1) n
  | 0 => by simp [dsum, psum]
  | n + 1 => by
    have ih := dsum_eq_psum a n
    -- psum c (n+1) を先頭の c から崩す
    have hshift : ∀ (c : Int) (m : Nat), psum c (m + 1) = c + psum (c + 1) m := by
      intro c m
      induction m with
      | zero => simp [psum]
      | succ m ihm => simp only [psum] at ihm ⊢; push_cast at ihm ⊢; omega
    rw [hshift]
    simp only [dsum, ih]
    have : a - ↑(n + 1) + 1 + 1 = a - n + 1 := by push_cast; omega
    rw [this]
    push_cast
    omega

theorem downSum_eq_rangeSum (a b : Int) : downSum a b = rangeSum b a := by
  have hl : downLen a b = rangeLen b a false := by simp [downLen, rangeLen]
  by_cases h : b ≤ a
  · rw [downSum, dsum_eq_psum, rangeSum, ← hl]
    have : a - ((downLen a b : Nat) : Int) + 1 = b := by simp [downLen]; omega
    rw [this]
  · have h0 : downLen a b = 0 := by simp [downLen]; omega
    simp [downSum, rangeSum, ← hl, h0, dsum, psum]

theorem dsum_nonneg_mono {a b : Int} (hb : 0 ≤ b) : ∀ i, i ≤ downLen a b → 0 ≤ dsum a i ∧ dsum a i ≤ downSum a b := by
  intro i hi
  have key : ∀ j, j ≤ downLen a b → 0 ≤ dsum a j := by
    intro j
    induction j with
    | zero => simp [dsum]
    | succ j ih => intro hj; simp only [dsum]; have := ih (by omega); simp [downLen] at hj; omega
  have mono : ∀ j, i + j ≤ downLen a b → dsum a i ≤ dsum a (i + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      rw [← Nat.add_assoc]; simp only [dsum]
      simp [downLen] at hj; omega
  refine ⟨key i hi, ?_⟩
  have := mono (downLen a b - i) (by omega)
  rw [show i + (downLen a b - i) = downLen a b by omega] at this
  exact this

/-- **`sum_downto(a, b)` の仕様**: `a + (a - 1) + ... + b` を返し、状態を変えない。値は `b.upto(a)` の和と同じ（`downSum_eq_rangeSum`）。
Spinel モードでは b ≥ 0 で和が int64 に収まること。 -/
theorem sum_downto_call (ms : Methods) (hf : ms.find? "sum_downto" = some BlockTools.«sum_downto») (a b : Int) (k : Nat)
    (c : Ctx) (st : St) (hm : c.mode = .cruby ∨ (0 ≤ b ∧ downSum a b ≤ 9223372036854775807))
    (hfuel : downLen a b < c.fuel) :
    table ms (k + 1) "sum_downto" [.int a, .int b] c st = (.ok (.int (downSum a b)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ downLen a b → Fits c.mode (dsum a i) := fun i hi => by
    rcases hm with h | ⟨hb, hs⟩
    · exact .inl h
    · obtain ⟨h0, h1⟩ := dsum_nonneg_mono hb i hi
      exact fits_of_nonneg h0 (by omega)
  let S : Nat → St := fun i =>
    { env := [("s", .int (dsum a i)), ("a", .int a), ("b", .int b)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table ms k) (.int a) "downto" [.int b]
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))) c (S 0) =
      (.ok (.int a), S (downLen a b)) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["i"] ["i"] (do assign "s" (← binop .add (← var "s") (← var "i")))).run ws c s
    have hstep : ∀ i, i < downLen a b → ∀ s, s = S i → ∃ v s',
        blk [.int (a - i)] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode (dsum a i + (a - i)) := hfit (i + 1) (by omega)
      refine ⟨.int (dsum a (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, dsum]
    obtain ⟨s', h, hs'⟩ := downto_inv (blk := blk) (bound := c.fuel) (st := S 0) (fun i s => s = S i) hstep hfuel rfl
    rw [sendBlock_int, ← hs']; exact h
  refine table_call_pure (m := BlockTools.«sum_downto») (S (downLen a b)) hf rfl ?_ rfl
  rw [BlockTools.Code.«sum_downto_eq»]
  have hs0 : ({ env := Env.set [("a", Value.int a), ("b", Value.int b)] "s" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, dsum]
  have hp : BlockTools.«sum_downto».params = ["a", "b"] := rfl
  simp only [BlockTools.Code.«sum_downto», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.int a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.int b) (by simp [S, Env.lookup_cons]), bindO_ok,
    hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, downSum]

example : downSum 10 1 = 55 := by decide

/-! ### count_char（each_char） -/

/-- 文字列 `s` の中の1文字の String `ch` の数（仕様）。 -/
def charCount (s ch : String) : Nat := (strChars s).count ch

theorem count_take_succ (xs : List String) (x : String) {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).count x = (xs.take i).count x + (if xs[i] = x then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append]
  by_cases h : xs[i] = x <;> simp [h, List.count_cons]

/-- **`count_char(str, ch)` の仕様**: `str` の中の `ch` の数を返し、状態を変えない。
Spinel モードでは文字数が int64 に収まること（いつも収まるが、意味論の String の長さには上限がないので前提にする）。 -/
theorem count_char_call (ms : Methods) (hf : ms.find? "count_char" = some BlockTools.«count_char») (s ch : String)
    (k : Nat) (c : Ctx) (st : St) (hm : c.mode = .cruby ∨ (strChars s).length ≤ 9223372036854775807)
    (hfuel : (strChars s).length < c.fuel) :
    table ms (k + 1) "count_char" [.str s, .str ch] c st = (.ok (.int (charCount s ch)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  let cnt : Nat → Nat := fun i => ((strChars s).take i).count ch
  have hcnt : ∀ i, cnt i ≤ i := fun i => by
    have := List.count_le_length (a := ch) (l := (strChars s).take i)
    simp only [List.length_take] at this
    exact Nat.le_trans this (Nat.min_le_left _ _)
  have hfit : ∀ i, i ≤ (strChars s).length → Fits c.mode (cnt i) := fun i hi => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by have := hcnt i; omega)
  let S : Nat → St := fun i =>
    { env := [("n", .int (cnt i)), ("str", .str s), ("ch", .str ch)], out := st.out, heap := st.heap, frames := st.frames }
  let body : RubyM Value := do
    if (← binop .eq (← var "c") (← var "ch")).truthy then assign "n" (← binop .add (← var "n") (← lit 1)) else pure .nil
  have hE : sendBlock (table ms k) (.str s) "each_char" [] (blockM ["c"] ["c"] body) c (S 0) =
      (.ok (.str s), S (strChars s).length) := by
    let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["c"] ["c"] body).run ws c s'
    have hstep : ∀ i (h : i < (strChars s).length) st', st' = S i →
        ∃ v st'', blk [.str ((strChars s)[i]'h)] st' = (.ok v, st'') ∧ st'' = S (i + 1) := by
      intro i hi st' hs
      subst hs
      have hc : cnt (i + 1) = cnt i + (if (strChars s)[i] = ch then 1 else 0) := count_take_succ _ _ hi
      by_cases hch : (strChars s)[i] = ch
      · have hadd : Fits c.mode (↑(cnt i) + 1) := by
          have := hfit (i + 1) (by omega); rw [hc, ite_eq_left_iff.mpr (fun h => absurd hch h)] at this; push_cast at this; exact this
        refine ⟨.int (cnt (i + 1)), S (i + 1), ?_, rfl⟩
        simp [List.lookup, blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
          evalBinOp_eq_str, hch, lit_run hc1, evalBinOp_add hadd, hc]
      · refine ⟨.nil, S (i + 1), ?_, ?_⟩
        · simp [List.lookup, blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
            Env.lookup_cons, evalBinOp_eq_str, hch, hc]
        · rfl
    obtain ⟨s', h, hs'⟩ := each_char_inv (blk := blk) (bound := c.fuel) (st := S 0) (fun i st' => st' = S i) hstep hfuel rfl
    rw [sendBlock_str, ← hs']; exact h
  refine table_call_pure (m := BlockTools.«count_char») (S (strChars s).length) hf rfl ?_ rfl
  rw [BlockTools.Code.«count_char_eq»]
  have hs0 : ({ env := Env.set [("str", Value.str s), ("ch", Value.str ch)] "n" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, cnt]
  have hp : BlockTools.«count_char».params = ["str", "ch"] := rfl
  simp only [BlockTools.Code.«count_char», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : var "str" c (S 0) = (.ok (.str s), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, cnt, charCount]

example : charCount "hello world" "o" = 2 := by decide

/-! ### count_slices（each_slice） -/

/-- `each_slice` で作られた配列（ヒープの末尾に順に増える）。 -/
def sliceObjs (xs : List Value) (k n : Nat) : List HeapObj := (List.range n).map (fun j => .arr (sliceAt xs k j))

/-- **`count_slices(xs, k)` の仕様**: 番地 `b` の配列 `xs` を k 個ずつ（k は正）に分けた数 `sliceLen xs.length k` を返す。
分けた配列はヒープの末尾に順に置かれ、ほかの状態は変えない。Spinel モードでは長さが int64 に収まること。 -/
theorem count_slices_call (ms : Methods) (hf : ms.find? "count_slices" = some BlockTools.«count_slices») (b kk : Nat)
    (xs : List Value) (k : Nat) (c : Ctx) (st : St) (hk : 0 < kk) (ha : arrGet st.heap b = some xs)
    (hm : c.mode = .cruby ∨ xs.length ≤ 9223372036854775807) (hfuel : sliceLen xs.length kk < c.fuel) :
    table ms (k + 1) "count_slices" [.ref "Array" b, .int kk] c st =
      (.ok (.int (sliceLen xs.length kk)), { st with heap := st.heap ++ sliceObjs xs kk (sliceLen xs.length kk) }) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hlen : sliceLen xs.length kk ≤ xs.length := by
    rcases Nat.eq_zero_or_pos (sliceLen xs.length kk) with h0 | hpos
    · omega
    · have h1 := (lt_sliceLen_iff (n := xs.length) hk).1 (show sliceLen xs.length kk - 1 < sliceLen xs.length kk by omega)
      have h2 : sliceLen xs.length kk - 1 ≤ (sliceLen xs.length kk - 1) * kk := Nat.le_mul_of_pos_right _ hk
      omega
  have hfit : ∀ i, i ≤ sliceLen xs.length kk → Fits c.mode (i : Int) := fun i hi => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by omega)
  have hb : b < st.heap.length := by
    simp only [arrGet] at ha
    split at ha
    · rename_i h; exact (List.getElem?_eq_some_iff.mp h).1
    · simp at ha
  let H : Nat → Heap := fun i => st.heap ++ sliceObjs xs kk i
  let S : Nat → St := fun i =>
    { env := [("n", .int i), ("xs", .ref "Array" b), ("k", .int kk)], out := st.out, heap := H i, frames := st.frames }
  have hHb : ∀ i, arrGet (H i) b = some xs := by
    intro i
    simp only [H, arrGet, List.getElem?_append_left hb]
    simpa [arrGet] using ha
  have hE : sendBlock (table ms k) (.ref "Array" b) "each_slice" [.int kk]
      (blockM ["sl"] ["sl"] (do assign "n" (← binop .add (← var "n") (← lit 1)))) c (S 0) =
      (.ok (.ref "Array" b), S (sliceLen xs.length kk)) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["sl"] ["sl"] (do assign "n" (← binop .add (← var "n") (← lit 1)))).run ws c s
    have hstep : ∀ i, i < sliceLen xs.length kk → ∀ s, s = S i →
        ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr (sliceAt xs kk i)] } = (.ok v, s') ∧
          s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      have hadd : Fits c.mode ((i : Int) + 1) := by have := hfit (i + 1) (by omega); push_cast at this; exact this
      have hH : H i ++ [.arr (sliceAt xs kk i)] = H (i + 1) := by
        simp [H, sliceObjs, List.range_succ]
      refine ⟨.int (i + 1), S (i + 1), ?_, by simp [S]⟩
      simp only [S]
      rw [hH]
      simp [List.lookup, blk, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        lit_run hc1, evalBinOp_add hadd]
    obtain ⟨s', h, hs'⟩ := each_slice_inv (blk := blk) (bound := c.fuel) (st := S 0) hk (fun i s => s = S i)
      (fun i s hs => by subst hs; exact hHb i) hstep hfuel rfl
    rw [sendBlock_array, ← hs']; exact h
  rw [table_call (m := BlockTools.«count_slices») (st2 := S (sliceLen xs.length kk))
    (v := .int (sliceLen xs.length kk)) hf rfl]
  rw [BlockTools.Code.«count_slices_eq»]
  have hs0 : ({ env := Env.set [("xs", Value.ref "Array" b), ("k", Value.int kk)] "n" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, H, Env.set, sliceObjs]
  have hp : BlockTools.«count_slices».params = ["xs", "k"] := rfl
  simp only [BlockTools.Code.«count_slices», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "xs" (.ref "Array" b) (by simp [S, Env.lookup_cons]), bindO_ok, hv "k" (.int kk) (by simp [S, Env.lookup_cons]),
    bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

example : sliceLen 5 2 = 3 := by decide

end SpinelSem.Specs.BlockTools
