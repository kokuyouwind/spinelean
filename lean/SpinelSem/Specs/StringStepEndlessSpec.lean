import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringStepEndlessSpec
import SpinelSem.StringStepEndlessLemmas
import SpinelSem.Specs.StringRangeSpec

/-!
# tests/programs/string_step_endless_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringStepEndlessSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringStepEndlessSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringStepEndlessSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringStepEndlessSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_step_endless_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringStepEndlessSpec.program =
      { stdout := "\"19\"\n\"017\"\n\"g\"\n\"ba\"\n\"x\"\n\"891011\"\n\"yabae\"\n\"\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 終わりのない String の Range は、ほかの Range と同じく評価で状態を変えない。 -/
theorem rangeM_str_endless (x : Bool) (a : String) : rangeM x (.str a) .nil c st = (.ok (.frange (.str a) .nil x), st) := rfl

/-!
### `nth_step` — `k` 個ごとに取った `m` 番目の値

`(a..).step(k)` の `i` 回目にブロックに渡す値は、`(a..).each` の `i * k` 番目。外の変数 `c` で数え、`c == m` で `break s` する。
-/

/-- **`nth_step(a, k, m)` の仕様**: `(a..).each` の先頭の `m * k + 1` 個が `f 0, f 1, ...` なら（`rb_str_upto_endless_each` を写した
`StrWalk` で）、幅 `k ≥ 1` の `step` の `m` 番目 `f (m * k)` を返し、状態を変えない（`k` は Integer なので `k.toNat` と書く。
Spinel モードでは `m` が int64 に収まる前提）。 -/
theorem nth_step_walk_call (ms : Methods) (hf : ms.find? "nth_step" = some StringStepEndlessSpec.«nth_step») (a : String)
    (k : Int) (m : Nat) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (w : StrWalk) (f : Nat → String) (d : Nat) (c : Ctx)
    (st : St) (hw : strWalkInit a none false = .ok w)
    (hp : w.pre (m * k.toNat + 1) = some ((List.range (m * k.toNat + 1)).map f))
    (hfuel : m * k.toNat + 1 < c.fuel) (hm : c.mode = .cruby ∨ m < 9223372036854775807) :
    table ms (d + 1) "nth_step" [.str a, .int k, .int m] c st = (.ok (.str (f (m * k.toNat))), st) := by
  have hfits := fits_of_n (n := m) hm
  have hkk : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (by omega)
  let S : Nat → St := fun i =>
    { env := [("c", .int i), ("a", .str a), ("k", .int k), ("m", .int m)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["s"] ["s"] (do
    let _ ← if (← binop .eq (← var "c") (← var "m")).truthy then (do
        breakM (← var "s")
      ) else (do
        pure .nil
      )
    assign "c" (← binop .add (← var "c") (← lit 1)))).run ws c s'
  have hstep : ∀ i s', i ≤ m → s' = S i →
      (i < m ∧ ∃ v s'', blk [.str (f (i * k.toNat))] s' = (.ok v, s'') ∧ s'' = S (i + 1)) ∨
      (∃ v s'', blk [.str (f (i * k.toNat))] s' = (.error (.brk v), s'') ∧ (v = .str (f (m * k.toNat)) ∧ s'' = S m)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hi' : i < m
    · left
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((i : Int) + 1) := by simpa using hfits (i + 1) (by omega)
      have hne : ¬ ((i : Int) = m) := by omega
      refine ⟨hi', .int ((i : Int) + 1), S (i + 1), ?_, rfl⟩
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        liftE, evalBinOp_eq, hne, lit_run h1, evalBinOp_add h2]
    · right
      obtain rfl : i = m := by omega
      refine ⟨_, S i, ?_, rfl, rfl⟩
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        liftE, evalBinOp_eq, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, rfl⟩ := str_step_breaks (k := k.toNat) (blk := blk) (bound := c.fuel)
    (recv := .frange (.str a) .nil false) (st := S 0) f (fun i s' => s' = S i)
    (fun v s'' => v = .str (f (m * k.toNat)) ∧ s'' = S m) m (by omega) (by rw [hkk]; exact hfix) hw hp hfuel hstep rfl
  rw [hkk] at h
  refine table_call_pure (m := StringStepEndlessSpec.«nth_step») (S m) hf rfl ?_ rfl
  rw [StringStepEndlessSpec.Code.«nth_step_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hp' : StringStepEndlessSpec.«nth_step».params = ["a", "k", "m"] := rfl
  simp only [StringStepEndlessSpec.Code.«nth_step», hp', RubyM.bind_run, bindO_ok, lit_run h0, assign_run,
    List.zip_cons_cons, List.zip_nil_left]
  have hs0 : St.mk (Env.set [("a", Value.str a), ("k", Value.int k), ("m", Value.int m)] "c" (Value.int 0)) st.out st.heap
      st.frames = S 0 := by
    simp [S, Env.set]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, rangeM_str_endless, bindO_ok,
    hv "k" (.int k) (by simp [S, Env.lookup_cons]), bindO_ok, sendBlock_srange_step_inf]
  exact h

/-- **`nth_step(a, k, m)`（数字だけの始まり）**: `a` の数に `m * k` を足して `a` の桁数に 0 で埋めた文字列を返す。 -/
theorem nth_step_num_call (ms : Methods) (hf : ms.find? "nth_step" = some StringStepEndlessSpec.«nth_step») (a : String)
    (ha : allDigits a.toList = true) (k : Int) (m : Nat) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (d : Nat) (c : Ctx)
    (st : St) (hfuel : m * k.toNat + 1 < c.fuel) (hm : c.mode = .cruby ∨ m < 9223372036854775807) :
    table ms (d + 1) "nth_step" [.str a, .int k, .int m] c st =
      (.ok (.str (padNum a.length (digitsVal a.toList + ((m * k.toNat : Nat) : Int)))), st) :=
  nth_step_walk_call ms hf a k m hk hfix _ (fun i : Nat => padNum a.length (digitsVal a.toList + (i : Int))) d c st
    (strWalkInit_num_endless a false ha) (num_pre _ _ _ _) hfuel hm

/-- **`nth_step(a, k, m)`（ほかの始まり）**: `f 0 = a` から `succ` を重ねた値を `f` とすると（`m * k` 回目まで `succ` が空でない値を
返すこと）、`f (m * k)` を返す。 -/
theorem nth_step_succ_call (ms : Methods) (hf : ms.find? "nth_step" = some StringStepEndlessSpec.«nth_step») (a : String)
    (ha : allDigits a.toList = false) (k : Int) (m : Nat) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (f : Nat → String)
    (hf0 : f 0 = a) (hsucc : ∀ i < m * k.toNat + 1, strSucc (f i) = some (f (i + 1)) ∧ (f (i + 1)).isEmpty = false)
    (d : Nat) (c : Ctx) (st : St) (hfuel : m * k.toNat + 1 < c.fuel) (hm : c.mode = .cruby ∨ m < 9223372036854775807) :
    table ms (d + 1) "nth_step" [.str a, .int k, .int m] c st = (.ok (.str (f (m * k.toNat))), st) := by
  have hp := succ_pre f false (m * k.toNat + 1) 0 (by simpa using hsucc)
  rw [hf0] at hp
  exact nth_step_walk_call ms hf a k m hk hfix _ f d c st (strWalkInit_succ_endless a false ha) (by simpa using hp) hfuel hm

/-!
### `join_first` — `k` 個ごとに取った最初の `m` 個をつないだ文字列

外の変数 `s` に値をつなぎ、`c` で数えて `c == m` で `break` する。`break` のあとも `s` は書き換えたまま残る。
-/

open SpinelSem.Specs.StringRangeSpec (joinTake joinTake_succ)

/-- 文字列どうしの `+` はつないだ文字列。 -/
theorem evalBinOp_add_str (m : IntMode) (x y : String) : evalBinOp m .add (.str x) (.str y) = .ok (.str (x ++ y)) := rfl

/-- **`join_first(a, k, m)` の仕様**: `(a..).each` の先頭の `m * k + 1` 個が `f 0, f 1, ...` なら、幅 `k ≥ 1` の `step` で取った
`f 0, f k, ..., f ((m - 1) * k)` をつないだ文字列を返し、状態を変えない（Spinel モードでは `m` が int64 に収まる前提）。 -/
theorem join_first_walk_call (ms : Methods) (hf : ms.find? "join_first" = some StringStepEndlessSpec.«join_first»)
    (a : String) (k : Int) (m : Nat) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (w : StrWalk) (f : Nat → String) (d : Nat)
    (c : Ctx) (st : St) (hw : strWalkInit a none false = .ok w)
    (hp : w.pre (m * k.toNat + 1) = some ((List.range (m * k.toNat + 1)).map f))
    (hfuel : m * k.toNat + 1 < c.fuel) (hm : c.mode = .cruby ∨ m < 9223372036854775807) :
    table ms (d + 1) "join_first" [.str a, .int k, .int m] c st =
      (.ok (.str (joinTake ((List.range m).map fun j => f (j * k.toNat)) m)), st) := by
  have hfits := fits_of_n (n := m) hm
  have hkk : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (by omega)
  let ps := (List.range m).map fun j => f (j * k.toNat)
  let S : Nat → St := fun i =>
    { env := [("c", .int i), ("s", .str (joinTake ps i)), ("a", .str a), ("k", .int k), ("m", .int m)], out := st.out,
      heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' => (blockM ["t"] ["t"] (do
    let _ ← if (← binop .eq (← var "c") (← var "m")).truthy then (do
        breakM .nil
      ) else (do
        pure .nil
      )
    let _ ← assign "s" (← binop .add (← var "s") (← var "t"))
    assign "c" (← binop .add (← var "c") (← lit 1)))).run ws c s'
  have hstep : ∀ i s', i ≤ m → s' = S i →
      (i < m ∧ ∃ v s'', blk [.str (f (i * k.toNat))] s' = (.ok v, s'') ∧ s'' = S (i + 1)) ∨
      (∃ v s'', blk [.str (f (i * k.toNat))] s' = (.error (.brk v), s'') ∧ (v = .nil ∧ s'' = S m)) := by
    intro i s' hi hs'
    subst hs'
    by_cases hi' : i < m
    · left
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((i : Int) + 1) := by simpa using hfits (i + 1) (by omega)
      have hne : ¬ ((i : Int) = m) := by omega
      have hj : joinTake ps (i + 1) = joinTake ps i ++ f (i * k.toNat) := by
        rw [joinTake_succ ps i (by simp [ps]; omega)]
        simp [ps]
      refine ⟨hi', .int ((i : Int) + 1), S (i + 1), ?_, rfl⟩
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        liftE, evalBinOp_eq, hne, lit_run h1, evalBinOp_add h2, evalBinOp_add_str, hj]
    · right
      obtain rfl : i = m := by omega
      refine ⟨_, S i, ?_, rfl, rfl⟩
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        liftE, evalBinOp_eq, breakM, RubyM.throw, handleO, excO]
  obtain ⟨v, s', h, rfl, rfl⟩ := str_step_breaks (k := k.toNat) (blk := blk) (bound := c.fuel)
    (recv := .frange (.str a) .nil false) (st := S 0) f (fun i s' => s' = S i)
    (fun v s'' => v = .nil ∧ s'' = S m) m (by omega) (by rw [hkk]; exact hfix) hw hp hfuel hstep rfl
  rw [hkk] at h
  refine table_call_pure (m := StringStepEndlessSpec.«join_first») (S m) hf rfl ?_ rfl
  rw [StringStepEndlessSpec.Code.«join_first_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hp' : StringStepEndlessSpec.«join_first».params = ["a", "k", "m"] := rfl
  simp only [StringStepEndlessSpec.Code.«join_first», hp', RubyM.bind_run, bindO_ok, lit_run h0, assign_run,
    strLit_run (s := "") (by decide), List.zip_cons_cons, List.zip_nil_left]
  have hs0 : St.mk (Env.set (Env.set [("a", Value.str a), ("k", Value.int k), ("m", Value.int m)] "s" (Value.str "")) "c"
      (Value.int 0)) st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, joinTake]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, rangeM_str_endless, bindO_ok,
    hv "k" (.int k) (by simp [S, Env.lookup_cons]), bindO_ok, sendBlock_srange_step_inf, h, bindO_ok]
  simp [var_run, S, Env.lookup_cons, ps]

/-- **`join_first(a, k, m)`（数字だけの始まり）**: `a` の数に `0, k, ..., (m - 1) * k` を足して `a` の桁数に 0 で埋めた文字列を
つないだ文字列を返す。 -/
theorem join_first_num_call (ms : Methods) (hf : ms.find? "join_first" = some StringStepEndlessSpec.«join_first»)
    (a : String) (ha : allDigits a.toList = true) (k : Int) (m : Nat) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (d : Nat)
    (c : Ctx) (st : St) (hfuel : m * k.toNat + 1 < c.fuel) (hm : c.mode = .cruby ∨ m < 9223372036854775807) :
    table ms (d + 1) "join_first" [.str a, .int k, .int m] c st =
      (.ok (.str (joinTake ((List.range m).map fun j =>
        padNum a.length (digitsVal a.toList + ((j * k.toNat : Nat) : Int))) m)), st) :=
  join_first_walk_call ms hf a k m hk hfix _ (fun i : Nat => padNum a.length (digitsVal a.toList + (i : Int))) d c st
    (strWalkInit_num_endless a false ha) (num_pre _ _ _ _) hfuel hm

end SpinelSem.Specs.StringStepEndlessSpec
