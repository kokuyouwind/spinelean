import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EarlyReturn
import SpinelSem.ReturnLemmas

/-!
# tests/programs/early_return.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EarlyReturn.Code.<メソッド名>`）と、
それが評価器と一致すること（`EarlyReturn.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EarlyReturn.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EarlyReturn

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/early_return.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EarlyReturn.program =
      { stdout := "-1\n0\n1\n14\n\n0\n3\n4\n1000\n14\n\n-8\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 1600) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 1600) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階12: メソッドからの早期 return を使う Ruby のプログラムの定理

`tests/programs/early_return.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-return.md）。
流れは段階11（`Specs/Grades.lean`）と同じで、翻訳した Lean のコード（`FromRuby/EarlyReturn.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
-/

/-- early_return.rb のメソッド表（後に定義したものが先頭）。 -/
def erMethods : Methods :=
  [EarlyReturn.«first_multiple», EarlyReturn.«isqrt», EarlyReturn.«double_positive», EarlyReturn.«sign»]

/-! ## sign（ガード節の return） -/

/-- 符号の仕様。 -/
def signSpec (x : Int) : Int := if x < 0 then -1 else if x = 0 then 0 else 1

theorem sign_call (x : Int) (k : Nat) (c : Ctx) (st : St) :
    table erMethods (k + 1) "sign" [.int x] c st = (.ok (.int (signSpec x)), st) := by
  refine table_call_ret_pure (m := EarlyReturn.«sign») rfl rfl ⟨{ st with env := [("x", .int x)] }, ?_, rfl, rfl⟩
  rw [EarlyReturn.Code.«sign_eq»]
  by_cases h1 : x < 0
  · right; simp [rubym, EarlyReturn.Code.«sign», EarlyReturn.«sign», signSpec, h1]
  · by_cases h2 : x = 0
    · right; simp [rubym, EarlyReturn.Code.«sign», EarlyReturn.«sign», signSpec, h1, h2]
    · left; simp [rubym, EarlyReturn.Code.«sign», EarlyReturn.«sign», signSpec, h1, h2]

/-! ## double_positive（値なしの return） -/

/-- 正の数なら 2 倍、そうでなければ nil（仕様）。 -/
def doublePositiveSpec (x : Int) : Value := if 0 < x then .int (x * 2) else .nil

/-- Spinel モードでは `x * 2` が int64 に収まること。 -/
theorem double_positive_call (x : Int) (k : Nat) (c : Ctx) (st : St) (hm : Fits c.mode (x * 2)) :
    table erMethods (k + 2) "double_positive" [.int x] c st = (.ok (doublePositiveSpec x), st) := by
  refine table_call_ret_pure (m := EarlyReturn.«double_positive») rfl rfl
    ⟨{ st with env := [("x", .int x)] }, ?_, rfl, rfl⟩
  rw [EarlyReturn.Code.«double_positive_eq»]
  have h2 : Fits c.mode 2 := fits_of_nonneg (by decide) (by decide)
  by_cases h : 0 < x
  · left
    simp [rubym, EarlyReturn.Code.«double_positive», EarlyReturn.«double_positive», doublePositiveSpec, h,
      lit_run h2, evalBinOp_mul hm]
  · right
    simp [rubym, EarlyReturn.Code.«double_positive», EarlyReturn.«double_positive», doublePositiveSpec, h]

/-! ## isqrt（while の中の return） -/

/-- r は n の整数の平方根（n が負なら 0）: `r² ≤ max n 0 < (r + 1)²`。 -/
def IsIsqrt (n : Int) (r : Nat) : Prop := (r : Int) * r ≤ max n 0 ∧ n < ((r : Int) + 1) * ((r : Int) + 1)

/-- 整数の平方根を、i = 0 から順に試して求める（仕様の計算。f は試す回数の上限）。 -/
def isqrtGo (n : Int) : Nat → Nat → Nat
  | i, 0 => i
  | i, f + 1 => if n < ((i : Int) + 1) * ((i : Int) + 1) then i else isqrtGo n (i + 1) f

/-- 整数の平方根（仕様）。 -/
def isqrtSpec (n : Int) : Nat := isqrtGo n 0 (n.toNat + 1)

theorem succ_le_sq (i : Nat) : (i : Int) + 1 ≤ ((i : Int) + 1) * ((i : Int) + 1) := by
  have h := Nat.le_mul_self (i + 1)
  exact_mod_cast h

theorem isqrtGo_spec (n : Int) : ∀ (f i : Nat), (i : Int) * i ≤ max n 0 → n.toNat < i + f + 1 → IsIsqrt n (isqrtGo n i f)
  | 0, i, h1, h2 => by
    refine ⟨h1, ?_⟩
    have := succ_le_sq i
    simp only [isqrtGo]
    omega
  | f + 1, i, h1, h2 => by
    simp only [isqrtGo]
    split
    · exact ⟨h1, by assumption⟩
    · rename_i hn
      refine isqrtGo_spec n f (i + 1) ?_ (by omega)
      push_cast
      omega

theorem isqrtSpec_spec (n : Int) : IsIsqrt n (isqrtSpec n) :=
  isqrtGo_spec n _ 0 (by simp only [Int.natCast_zero, Int.mul_zero]; omega) (by omega)

/-- 整数の平方根はただ1つ。 -/
theorem IsIsqrt.unique {n : Int} {r s : Nat} (hr : IsIsqrt n r) (hs : IsIsqrt n s) : r = s := by
  have key : ∀ {r s : Nat}, IsIsqrt n r → IsIsqrt n s → ¬ r < s := by
    intro r s hr hs hlt
    have hle : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hlt hlt
    have hle' : ((r : Int) + 1) * ((r : Int) + 1) ≤ (s : Int) * s := by exact_mod_cast hle
    have h1 := hr.2
    have h2 := hs.1
    have hs1 : 1 ≤ s * s := Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ s by omega)
    have hs1' : (1 : Int) ≤ (s : Int) * s := by exact_mod_cast hs1
    omega
  rcases Nat.lt_trichotomy r s with h | h | h
  · exact absurd h (key hr hs)
  · exact h
  · exact absurd h (key hs hr)

theorem IsIsqrt.le_toNat {n : Int} {r : Nat} (h : IsIsqrt n r) : r ≤ n.toNat := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · omega
  · have : r ≤ r * r := Nat.le_mul_self r
    have h' : ((r * r : Nat) : Int) ≤ max n 0 := by push_cast; exact h.1
    omega

/-- `isqrt(n)` の呼び出しは整数の平方根 `isqrtSpec n` を返し、状態を変えない（`isqrtSpec_spec` で `IsIsqrt`）。
Spinel モードでは n ≤ 2⁶² - 1。繰り返しの上限は n より 1 以上大きいこと。 -/
theorem isqrt_call (n : Int) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ n ≤ 4611686018427387903) (hfuel : n.toNat + 1 < c.fuel) :
    table erMethods (k + 3) "isqrt" [.int n] c st = (.ok (.int (isqrtSpec n)), st) := by
  have hr := isqrtSpec_spec n
  generalize hR : isqrtSpec n = r at hr ⊢
  have hrn := hr.le_toNat
  -- Spinel モードでは r < 2³¹ なので、(i + 1)² は int64 に収まる
  have hfit : ∀ i : Nat, i ≤ r → Fits c.mode (((i : Int) + 1) * ((i : Int) + 1)) ∧ Fits c.mode ((i : Int) + 1) := by
    intro i hi
    rcases hm with h | h
    · exact ⟨.inl h, .inl h⟩
    · have hr31 : r < 2147483648 := by
        refine Nat.lt_of_not_le fun hge => ?_
        have := Nat.mul_le_mul hge hge
        have h' : ((r * r : Nat) : Int) ≤ max n 0 := by push_cast; exact hr.1
        omega
      have hsq' : ((i : Int) + 1) * ((i : Int) + 1) ≤ 2147483648 * 2147483648 :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h0 : (0 : Int) ≤ ((i : Int) + 1) * ((i : Int) + 1) := by have := succ_le_sq i; omega
      exact ⟨fits_of_nonneg h0 (by omega), fits_of_nonneg (by omega) (by omega)⟩
  have h0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by decide) (by decide)
  let E : Nat → Env := fun i => [("i", .int i), ("n", .int n)]
  let P : St → Prop := fun s => ∃ i : Nat, i ≤ r ∧ s = { st with env := E i }
  let Q : Outcome Value → Prop := fun x => ∃ s2 : St, x = (.error (.ret (.int r)), s2) ∧ s2.out = st.out ∧ s2.heap = st.heap
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int x => (r + 1 - x).toNat
    | _ => 0
  have hW : Q (whileM (do pure (.bool true)) (do
      let _ ← if (← binop .gt (← binop .mul (← binop .add (← var "i") (← lit 1)) (← binop .add (← var "i") (← lit 1)))
          (← var "n")).truthy then (do returnM (← var "i")) else (do pure .nil)
      assign "i" (← binop .add (← var "i") (← lit 1))) c { st with env := E 0 }) := by
    refine whileM_of_inv' P Q μ ?_ ⟨0, by omega, rfl⟩ ?_
    · rintro s ⟨i, hi, rfl⟩
      refine ⟨.bool true, _, rfl, fun _ => ?_, fun h => by simp at h⟩
      obtain ⟨hf2, hf1⟩ := hfit i hi
      rcases Nat.lt_or_ge i r with hlt | hge
      · -- まだ平方根に届かない: (i + 1)² ≤ n なので return せず、i を 1 増やす
        left
        have hle : (i + 1) * (i + 1) ≤ r * r := Nat.mul_le_mul hlt hlt
        have hle' : ((i : Int) + 1) * ((i : Int) + 1) ≤ (r : Int) * r := by exact_mod_cast hle
        have hpos : (1 : Int) ≤ ((i : Int) + 1) * ((i : Int) + 1) := by
          have := succ_le_sq i; omega
        have hng : ¬ (((i : Int) + 1) * ((i : Int) + 1) > n) := by have := hr.1; omega
        refine ⟨.int ((i : Int) + 1), { st with env := E (i + 1) }, ?_, ⟨i + 1, by omega, rfl⟩, ?_⟩
        · simp [rubym, E, lit_run h1, evalBinOp_add hf1, evalBinOp_mul hf2, hng, Env.set]
        · simp [μ, E, rubym]; omega
      · -- i = r: (r + 1)² > n なので return r
        right
        obtain rfl : i = r := by omega
        have hg : ((i : Int) + 1) * ((i : Int) + 1) > n := hr.2
        refine ⟨.ret (.int i), { st with env := E i }, ?_, ret_ne_next _, ret_ne_brk _, _, rfl, rfl, rfl⟩
        simp [rubym, E, lit_run h1, evalBinOp_add hf1, evalBinOp_mul hf2, hg]
    · simp [μ, E, rubym]; omega
  obtain ⟨s2, hw, ho, hh⟩ := hW
  refine table_call_ret_pure (m := EarlyReturn.«isqrt») rfl rfl ⟨s2, .inr ?_, ho, hh⟩
  rw [EarlyReturn.Code.«isqrt_eq»]
  have he : Env.set [("n", Value.int n)] "i" (.int 0) = E 0 := by simp [E, Env.set]
  simp only [EarlyReturn.Code.«isqrt», RubyM.bind_run, lit_run h0, bindO_ok, assign_run, EarlyReturn.«isqrt»,
    List.zip_cons_cons, List.zip_nil_left]
  rw [he]
  exact hw

/-! ## first_multiple（`(a..b).each` のブロックの中の return） -/

/-- `p` を満たす最小の `j < n`（なければ none）。 -/
def firstIdx (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match firstIdx p n with
    | some j => some j
    | none => if p n then some n else none

theorem firstIdx_some {p : Nat → Bool} :
    ∀ {n j : Nat}, firstIdx p n = some j → j < n ∧ p j = true ∧ ∀ l, l < j → p l = false
  | 0, _, h => by simp [firstIdx] at h
  | n + 1, j, h => by
    simp only [firstIdx] at h
    split at h
    · rename_i j' hj'
      cases h
      obtain ⟨h1, h2, h3⟩ := firstIdx_some hj'
      exact ⟨by omega, h2, h3⟩
    · rename_i hn
      split at h
      · rename_i hp
        cases h
        refine ⟨by omega, hp, fun l hl => ?_⟩
        cases hq : p l
        · rfl
        · exfalso
          -- l < n で p l = true なら、firstIdx p n は none にならない
          have key : ∀ m, l < m → firstIdx p m ≠ none := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              simp only [firstIdx]
              split
              · simp
              · rename_i hm'
                by_cases hlm : l < m
                · exact absurd hm' (ih hlm)
                · obtain rfl : l = m := by omega
                  simp [hq]
          exact key n hl hn
      · cases h

theorem firstIdx_none {p : Nat → Bool} : ∀ {n : Nat}, firstIdx p n = none → ∀ l, l < n → p l = false
  | 0, _, l, hl => by omega
  | n + 1, h, l, hl => by
    simp only [firstIdx] at h
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · rename_i hp
        rcases Nat.lt_or_ge l n with hl' | hl'
        · exact firstIdx_none hn l hl'
        · obtain rfl : l = n := by omega
          simpa using hp

/-- a 以上 b 以下で最初の k の倍数の、a からの位置（仕様）。 -/
def fmIdx (a b k : Int) : Option Nat := firstIdx (fun i => decide ((a + i) % k = 0)) (rangeLen a b false)

/-- a 以上 b 以下で最初の k の倍数。なければ nil（仕様）。 -/
def firstMultipleSpec (a b k : Int) : Value :=
  match fmIdx a b k with
  | some j => .int (a + j)
  | none => .nil

/-- `first_multiple(a, b, k)` の呼び出しは `firstMultipleSpec a b k` を返し、状態を変えない。
k は正で（Spinel モードでは int64 に収まり）、繰り返しの上限は要素の数より大きいこと。 -/
theorem first_multiple_call (a b k : Int) (n : Nat) (c : Ctx) (st : St) (hk : 0 < k) (hkm : Fits c.mode k)
    (hfuel : rangeLen a b false < c.fuel) :
    table erMethods (n + 1) "first_multiple" [.int a, .int b, .int k] c st = (.ok (firstMultipleSpec a b k), st) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  have hmodfit : ∀ z : Int, Fits c.mode (Int.fmod z k) := fun z => by
    rw [Int.fmod_eq_emod_of_nonneg z (by omega)]
    rcases hkm with h | ⟨_, h2⟩
    · exact .inl h
    · have := Int.emod_nonneg z (show k ≠ 0 by omega)
      have := Int.emod_lt_of_pos z hk
      exact fits_of_le (by simp [int64Min]; omega) (by omega)
  let S : St := { env := [("a", .int a), ("b", .int b), ("k", .int k)], out := st.out, heap := st.heap, frames := st.frames }
  let body : RubyM Value := do
    if (← binop .eq (← binop .mod (← var "i") (← var "k")) (← lit 0)).truthy then returnM (← var "i") else pure .nil
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["i"] ["i"] body).run ws c s
  have hblk : ∀ i : Nat, blk [.int (a + i)] S =
      if (a + i) % k = 0 then (.error (.ret (.int (a + i))), { S with env := ("i", .int (a + i)) :: S.env })
      else (.ok .nil, S) := by
    intro i
    have hm := Int.fmod_eq_emod_of_nonneg (a + i) (show 0 ≤ k by omega)
    by_cases hd : (a + i) % k = 0
    · simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_mod (show k ≠ 0 by omega) (hmodfit _), hm, hd, lit_run h0, List.lookup]
    · simp [blk, body, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_mod (show k ≠ 0 by omega) (hmodfit _), hm, hd, lit_run h0, List.lookup]
  have hcall : ∀ st2 : St, (EarlyReturn.Code.«first_multiple» (table erMethods n) c S = (.ok (firstMultipleSpec a b k), st2) ∨
      EarlyReturn.Code.«first_multiple» (table erMethods n) c S = (.error (.ret (firstMultipleSpec a b k)), st2)) →
      st2.out = st.out → st2.heap = st.heap →
      table erMethods (n + 1) "first_multiple" [.int a, .int b, .int k] c st = (.ok (firstMultipleSpec a b k), st) :=
    fun st2 h ho hh => table_call_ret_pure (m := EarlyReturn.«first_multiple») rfl rfl
      ⟨st2, by rw [EarlyReturn.Code.«first_multiple_eq»]; exact h, ho, hh⟩
  have hcode : EarlyReturn.Code.«first_multiple» (table erMethods n) c S =
      bindO (blockSendO c.mode blk c.fuel (.range a b false) "each" [] S) (fun _ s => (.ok .nil, s)) := by
    simp only [EarlyReturn.Code.«first_multiple», RubyM.bind_run, var_run, S, Env.lookup_cons, ite_true, ite_false,
      bindO_ok, rangeM_run, sendBlock_range]
    rfl
  cases hf : fmIdx a b k with
  | none =>
    have hall := firstIdx_none hf
    obtain ⟨s', h, hs'⟩ := each_range_inv (blk := blk) (bound := c.fuel) (st := S) (fun _ s => s = S)
      (fun i hi s hs => ⟨.nil, S, by
        have := hall i hi
        simp only [decide_eq_false_iff_not] at this
        rw [hs, hblk i, ite_eq_right this], rfl⟩) hfuel rfl
    refine hcall S (.inl ?_) rfl rfl
    rw [hcode, h, hs']
    simp [firstMultipleSpec, hf]
  | some j =>
    obtain ⟨hj, hpj, hlt⟩ := firstIdx_some hf
    simp only [decide_eq_true_eq] at hpj
    obtain ⟨e, s', h, he, hs'⟩ := each_range_stop (blk := blk) (bound := c.fuel) (st := S) (fun _ s => s = S) hj
      (fun i hi s hs => ⟨.nil, S, by
        have := hlt i hi
        simp only [decide_eq_false_iff_not] at this
        rw [hs, hblk i, ite_eq_right this], rfl⟩)
      (fun e s => e = .ret (.int (a + j)) ∧ s = { S with env := ("i", .int (a + j)) :: S.env })
      (fun s hs => ⟨_, _, by rw [hs, hblk j, ite_eq_left hpj], ret_ne_brk _, rfl, rfl⟩)
      hfuel rfl
    refine hcall { S with env := ("i", .int (a + j)) :: S.env } (.inr ?_) rfl rfl
    rw [hcode, h, he, hs']
    simp [firstMultipleSpec, hf]

/-! ## ファイル全体 -/

/-- early_return.rb の定義の並び（ファイルに書いた順）。 -/
def erDefs : List MethodDef :=
  [EarlyReturn.«sign», EarlyReturn.«double_positive», EarlyReturn.«isqrt», EarlyReturn.«first_multiple»]

theorem early_return_program_eq : EarlyReturn.program = callsProgramE erDefs
    [("sign", [.int (-5)]), ("sign", [.int 0]), ("sign", [.int 42]),
     ("double_positive", [.int 7]), ("double_positive", [.int (-7)]),
     ("isqrt", [.int 0]), ("isqrt", [.int 15]), ("isqrt", [.int 16]), ("isqrt", [.int 1000000]),
     ("first_multiple", [.int 10, .int 20, .int 7]), ("first_multiple", [.int 1, .int 5, .int 6]),
     ("first_multiple", [.int (-10), .int (-1), .int 4])] := rfl

theorem callReturns_ints (m : IntMode) (k : Nat) (f : String) (xs : List Int) (v : Value)
    (hx : ∀ x ∈ xs, Fits m x) (h : ∀ st, table erMethods k f (xs.map Value.int) { mode := m, fuel := k } st = (.ok v, st)) :
    CallReturns m erMethods k (f, xs.map Expr.int) v :=
  ⟨xs.map Value.int, fun _ _ => denoteArgs_ints xs hx, h⟩

/-- 仕様の値は、`IsIsqrt` を満たす数を示せば決まる（`IsIsqrt.unique`）。 -/
theorem isqrtSpec_eq {n : Int} {r : Nat} (h : IsIsqrt n r) : isqrtSpec n = r := (isqrtSpec_spec n).unique h

theorem isqrtSpec_0 : isqrtSpec 0 = 0 := isqrtSpec_eq (by simp [IsIsqrt])
theorem isqrtSpec_15 : isqrtSpec 15 = 3 := isqrtSpec_eq (by simp [IsIsqrt]; omega)
theorem isqrtSpec_16 : isqrtSpec 16 = 4 := isqrtSpec_eq (by simp [IsIsqrt]; omega)
theorem isqrtSpec_1000000 : isqrtSpec 1000000 = 1000 := isqrtSpec_eq (by simp [IsIsqrt]; omega)

theorem fmIdx_10_20_7 : fmIdx 10 20 7 = some 4 := by decide
theorem fmIdx_1_5_6 : fmIdx 1 5 6 = none := by decide
theorem fmIdx_m10_m1_4 : fmIdx (-10) (-1) 4 = some 2 := by decide

/-- **early_return.rb をそのまま実行すると、どちらのモードでも仕様どおりの値を1行ずつ出力して正常終了する。**
出力の値は仕様（`signSpec`・`doublePositiveSpec`・`isqrtSpec`・`firstMultipleSpec`）から計算したもの。 -/
theorem early_return_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EarlyReturn.program =
      expectedLines [.int (signSpec (-5)), .int (signSpec 0), .int (signSpec 42),
        doublePositiveSpec 7, doublePositiveSpec (-7),
        .int (isqrtSpec 0), .int (isqrtSpec 15), .int (isqrtSpec 16), .int (isqrtSpec 1000000),
        firstMultipleSpec 10 20 7, firstMultipleSpec 1 5 6, firstMultipleSpec (-10) (-1) 4] := by
  rw [early_return_program_eq]
  refine callsProgramE_correct m erDefs _ _ ⟨1000010, fun k hk => ?_⟩
    (by simp [doublePositiveSpec, firstMultipleSpec, fmIdx_10_20_7, fmIdx_1_5_6, fmIdx_m10_m1_4, Value.isObj])
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
  have hf : ∀ x : Int, -100 ≤ x → x ≤ 2000000 → Fits m x := fun x h0 h1 =>
    fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
  refine .cons (callReturns_ints m _ "sign" [-5] _ (by simp [hf]) fun st => sign_call (-5) (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "sign" [0] _ (by simp [hf]) fun st => sign_call 0 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "sign" [42] _ (by simp [hf]) fun st => sign_call 42 (k + 3) _ st) ?_
  refine .cons (callReturns_ints m _ "double_positive" [7] _ (by simp [hf]) fun st =>
    double_positive_call 7 (k + 2) _ st (hf _ (by decide) (by decide))) ?_
  refine .cons (callReturns_ints m _ "double_positive" [-7] _ (by simp [hf]) fun st =>
    double_positive_call (-7) (k + 2) _ st (hf _ (by decide) (by decide))) ?_
  refine .cons (callReturns_ints m _ "isqrt" [0] _ (by simp [hf]) fun st =>
    isqrt_call 0 (k + 1) _ st (.inr (by decide)) (show (0 : Int).toNat + 1 < k + 4 by omega)) ?_
  refine .cons (callReturns_ints m _ "isqrt" [15] _ (by simp [hf]) fun st =>
    isqrt_call 15 (k + 1) _ st (.inr (by decide)) (show (15 : Int).toNat + 1 < k + 4 by omega)) ?_
  refine .cons (callReturns_ints m _ "isqrt" [16] _ (by simp [hf]) fun st =>
    isqrt_call 16 (k + 1) _ st (.inr (by decide)) (show (16 : Int).toNat + 1 < k + 4 by omega)) ?_
  refine .cons (callReturns_ints m _ "isqrt" [1000000] _ (by simp [hf]) fun st =>
    isqrt_call 1000000 (k + 1) _ st (.inr (by decide)) (show (1000000 : Int).toNat + 1 < k + 4 by omega)) ?_
  refine .cons (callReturns_ints m _ "first_multiple" [10, 20, 7] _ (by simp [hf]) fun st =>
    first_multiple_call 10 20 7 (k + 3) _ st (by decide) (hf _ (by decide) (by decide))
      (show rangeLen 10 20 false < k + 4 by simp [rangeLen]; omega)) ?_
  refine .cons (callReturns_ints m _ "first_multiple" [1, 5, 6] _ (by simp [hf]) fun st =>
    first_multiple_call 1 5 6 (k + 3) _ st (by decide) (hf _ (by decide) (by decide))
      (show rangeLen 1 5 false < k + 4 by simp [rangeLen]; omega)) ?_
  refine .cons (callReturns_ints m _ "first_multiple" [-10, -1, 4] _ (by simp [hf]) fun st =>
    first_multiple_call (-10) (-1) 4 (k + 3) _ st (by decide) (hf _ (by decide) (by decide))
      (show rangeLen (-10) (-1) false < k + 4 by simp [rangeLen]; omega)) .nil

/-- 具体的な出力（仕様の値を計算したもの）。 -/
theorem early_return_rb_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EarlyReturn.program =
      { stdout := "-1\n0\n1\n14\n\n0\n3\n4\n1000\n14\n\n-8\n", error := none } := by
  have h := early_return_rb_program m
  rw [isqrtSpec_0, isqrtSpec_15, isqrtSpec_16, isqrtSpec_1000000] at h
  simp only [firstMultipleSpec, fmIdx_10_20_7, fmIdx_1_5_6, fmIdx_m10_m1_4, doublePositiveSpec] at h
  have he : expectedLines [.int (signSpec (-5)), .int (signSpec 0), .int (signSpec 42),
        (if (0 : Int) < 7 then .int (7 * 2) else .nil), (if (0 : Int) < -7 then .int ((-7) * 2) else .nil),
        .int ((0 : Nat) : Int), .int ((3 : Nat) : Int), .int ((4 : Nat) : Int), .int ((1000 : Nat) : Int),
        .int (10 + ((4 : Nat) : Int)), .nil, .int (-10 + ((2 : Nat) : Int))] =
      { stdout := "-1\n0\n1\n14\n\n0\n3\n4\n1000\n14\n\n-8\n", error := none } := by
    simp only [expectedLines]
    congr 1
  rw [← he]
  exact h

end SpinelSem.Specs.EarlyReturn
