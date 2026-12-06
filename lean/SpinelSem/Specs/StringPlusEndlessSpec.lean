import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringPlusEndlessSpec
import SpinelSem.StringPlusEndlessLemmas

/-!
# tests/programs/string_plus_endless_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringPlusEndlessSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringPlusEndlessSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringPlusEndlessSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringPlusEndlessSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_plus_endless_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringPlusEndlessSpec.program =
      { stdout := "\"abcbcbc\"\n\"xyz\"\n\"ababab\"\n4\n0\n4\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 終わりのない String の Range は、ほかの Range と同じく評価で状態を変えない。 -/
theorem rangeM_str_endless (x : Bool) (a : String) : rangeM x (.str a) .nil c st = (.ok (.frange (.str a) .nil x), st) := rfl

/-!
### `first_long` — 長さが `n` 以上になった最初の値

`(a..).step(t) { |w| break w if w.length >= n }` は、`plusStr a t i` のうち長さがはじめて `n` 以上になる値を返す。
-/

/-- **`first_long(a, t, n)` の仕様**: `K` 番目より前の値の長さが `n` より小さく、`K` 番目の長さが `n` 以上なら、`K` 番目の値
`plusStr a t K` を返し、状態を変えない。 -/
theorem first_long_call (ms : Methods) (hf : ms.find? "first_long" = some StringPlusEndlessSpec.«first_long») (a t : String)
    (n : Int) (K : Nat) (d : Nat) (c : Ctx) (st : St)
    (hlt : ∀ i < K, ((plusStr a t i).length : Int) < n) (hge : n ≤ (plusStr a t K).length) (hfuel : K < c.fuel) :
    table ms (d + 1) "first_long" [.str a, .str t, .int n] c st = (.ok (.str (plusStr a t K)), st) := by
  let E : Env := [("a", .str a), ("t", .str t), ("n", .int n)]
  let S : St := { env := E, out := st.out, heap := st.heap, frames := st.frames }
  refine table_call_pure' (m := StringPlusEndlessSpec.«first_long») hf rfl ?_
  rw [StringPlusEndlessSpec.Code.«first_long_eq»]
  have hp : StringPlusEndlessSpec.«first_long».params = ["a", "t", "n"] := rfl
  simp only [StringPlusEndlessSpec.Code.«first_long», RubyM.bind_run, var_run, bindO_ok, hp, List.zip_cons_cons,
    List.zip_nil_left, Env.lookup_cons, ite_true, rangeM_str_endless]
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["w"] ["w"] (do
    if (← binop .ge (← dispatch (table ms d) (← var "w") "length" []) (← var "n")).truthy then
      breakM (← var "w")
    else
      pure .nil)).run ws c s'
  have hstep : ∀ i s', i ≤ K → s' = S →
      (i < K ∧ ∃ v s'', blk [.str (plusStr a t i)] s' = (.ok v, s'') ∧ s'' = S) ∨
      (∃ v s'', blk [.str (plusStr a t i)] s' = (.error (.brk v), s'') ∧ (v = .str (plusStr a t K) ∧ s'' = S)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hi' : i < K
    · left
      refine ⟨hi', .nil, S, ?_, rfl⟩
      have h := hlt i hi'
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        dispatch_str, evalSend_length, liftE, evalBinOp_ge, Int.not_le.mpr h]
    · right
      obtain rfl : i = K := by omega
      refine ⟨_, S, ?_, rfl, rfl⟩
      simp [blk, S, E, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        dispatch_str, evalSend_length, liftE, evalBinOp_ge, hge, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, rfl⟩ := str_plus_step_inf_breaks (mode := c.mode) (blk := blk) (x := false) (bound := c.fuel)
    (st := S) (fun _ s' => s' = S) (fun v s'' => v = .str (plusStr a t K) ∧ s'' = S) K hstep hfuel rfl
  refine ⟨S, ?_, rfl, rfl⟩
  simp only [show ("t" : String) ≠ "a" by decide, ↓reduceIte]
  rw [sendBlock_srange_plus_inf]
  rw [blockSendO_srange_plus_inf] at h
  exact h

/-- **`first_long(a, t, |a| + m * |t|)`**: 幅が空でなく、`n` が `m` 番目の値の長さちょうどなら、`m` 番目の値
`plusStr a t m`（`a` に `t` を `m` 回つないだ文字列）を返す。 -/
theorem first_long_reach_call (ms : Methods) (hf : ms.find? "first_long" = some StringPlusEndlessSpec.«first_long»)
    (a t : String) (ht : t ≠ "") (m : Nat) (d : Nat) (c : Ctx) (st : St) (hfuel : m < c.fuel) :
    table ms (d + 1) "first_long" [.str a, .str t, .int ((a.length + m * t.length : Nat) : Int)] c st =
      (.ok (.str (plusStr a t m)), st) := by
  have htl : 0 < t.length := by
    rcases Nat.eq_zero_or_pos t.length with h | h
    · exact absurd (String.length_eq_zero_iff.mp h) ht
    · exact h
  refine first_long_call ms hf a t _ m d c st (fun i hi => ?_) (by simp [plusStr_length]) hfuel
  have := Nat.mul_lt_mul_of_pos_right hi htl
  simp only [plusStr_length]
  omega

/-!
### `count_upto_len` — 長さが `n` を越えるまでに渡した値の個数

`(a..).step(t) do |w| break if w.length > n; c += 1 end` は、外の変数 `c` を書き換えながら進み、長さがはじめて `n` を越えたところで
`break` する。`break` のあとも `c` は書き換えたまま残る。
-/

/-- **`count_upto_len(a, t, n)` の仕様**: `K` 番目より前の値の長さが `n` 以下で、`K` 番目の長さが `n` を越えるなら、`K` を返し、
状態を変えない（Spinel モードでは `K` が int64 に収まる前提）。 -/
theorem count_upto_len_call (ms : Methods) (hf : ms.find? "count_upto_len" = some StringPlusEndlessSpec.«count_upto_len»)
    (a t : String) (n : Int) (K : Nat) (d : Nat) (c : Ctx) (st : St)
    (hle : ∀ i < K, ((plusStr a t i).length : Int) ≤ n) (hgt : n < (plusStr a t K).length) (hfuel : K < c.fuel)
    (hm : c.mode = .cruby ∨ K < 9223372036854775807) :
    table ms (d + 1) "count_upto_len" [.str a, .str t, .int n] c st = (.ok (.int K), st) := by
  have hfits := fits_of_n (n := K) hm
  let S : Nat → St := fun i =>
    { env := [("c", .int i), ("a", .str a), ("t", .str t), ("n", .int n)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["w"] ["w"] (do
    let _ ← if (← binop .gt (← dispatch (table ms d) (← var "w") "length" []) (← var "n")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1)))).run ws c s'
  have hstep : ∀ i s', i ≤ K → s' = S i →
      (i < K ∧ ∃ v s'', blk [.str (plusStr a t i)] s' = (.ok v, s'') ∧ s'' = S (i + 1)) ∨
      (∃ v s'', blk [.str (plusStr a t i)] s' = (.error (.brk v), s'') ∧ (v = .nil ∧ s'' = S K)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hi' : i < K
    · left
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((i : Int) + 1) := by simpa using hfits (i + 1) (by omega)
      refine ⟨hi', .int ((i : Int) + 1), S (i + 1), ?_, rfl⟩
      have h := hle i hi'
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        dispatch_str, evalSend_length, liftE, evalBinOp_gt, Int.not_lt.mpr h, lit_run h1, evalBinOp_add h2]
    · right
      obtain rfl : i = K := by omega
      refine ⟨_, S i, ?_, rfl, rfl⟩
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        dispatch_str, evalSend_length, liftE, evalBinOp_gt, hgt, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, rfl⟩ := str_plus_step_inf_breaks (mode := c.mode) (blk := blk) (x := false) (bound := c.fuel)
    (st := S 0) (fun i s' => s' = S i) (fun v s'' => v = .nil ∧ s'' = S K) K hstep hfuel rfl
  refine table_call_pure (m := StringPlusEndlessSpec.«count_upto_len») (S K) hf rfl ?_ rfl
  rw [StringPlusEndlessSpec.Code.«count_upto_len_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hp : StringPlusEndlessSpec.«count_upto_len».params = ["a", "t", "n"] := rfl
  simp only [StringPlusEndlessSpec.Code.«count_upto_len», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run,
    List.zip_cons_cons, List.zip_nil_left]
  have hs0 : St.mk (Env.set [("a", Value.str a), ("t", Value.str t), ("n", Value.int n)] "c" (Value.int 0)) st.out st.heap
      st.frames = S 0 := by
    simp [S, Env.set]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, rangeM_str_endless, bindO_ok,
    hv "t" (.str t) (by simp [S, Env.lookup_cons]), bindO_ok, sendBlock_srange_plus_inf]
  rw [blockSendO_srange_plus_inf] at h
  rw [h, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`count_upto_len(a, t, |a| + m * |t|)`**: 幅が空でなく、`n` が `m` 番目の値の長さちょうどなら、`m + 1` 個を数える。 -/
theorem count_upto_len_reach_call (ms : Methods)
    (hf : ms.find? "count_upto_len" = some StringPlusEndlessSpec.«count_upto_len») (a t : String) (ht : t ≠ "") (m : Nat)
    (d : Nat) (c : Ctx) (st : St) (hfuel : m + 1 < c.fuel) (hm : c.mode = .cruby ∨ m + 1 < 9223372036854775807) :
    table ms (d + 1) "count_upto_len" [.str a, .str t, .int ((a.length + m * t.length : Nat) : Int)] c st =
      (.ok (.int ((m : Int) + 1)), st) := by
  have htl : 0 < t.length := by
    rcases Nat.eq_zero_or_pos t.length with h | h
    · exact absurd (String.length_eq_zero_iff.mp h) ht
    · exact h
  have := count_upto_len_call ms hf a t ((a.length + m * t.length : Nat) : Int) (m + 1) d c st (fun i hi => ?_) ?_ hfuel hm
  · simpa using this
  · have := Nat.mul_le_mul_right t.length (show i ≤ m by omega)
    simp only [plusStr_length]
    omega
  · simp only [plusStr_length, Nat.add_mul, Nat.one_mul]
    omega

end SpinelSem.Specs.StringPlusEndlessSpec
