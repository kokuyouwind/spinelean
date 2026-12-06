import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringPlusStepSpec
import SpinelSem.StringPlusStepLemmas
import SpinelSem.WithIndexLemmas

/-!
# tests/programs/string_plus_step_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringPlusStepSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringPlusStepSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringPlusStepSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringPlusStepSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_plus_step_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringPlusStepSpec.program =
      { stdout := "4\n1\n0\n2\n1\n16\n12\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 引数 `a`・`b`・`t` の環境に、新しいローカル変数 `x` を足す。 -/
theorem env_set_abt (a b t : String) (x : String) (v : Value) (hx : x ∉ ["a", "b", "t"]) :
    Env.set [("a", .str a), ("b", .str b), ("t", .str t)] x v = [(x, v), ("a", .str a), ("b", .str b), ("t", .str t)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  simp [Env.set, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- **`count_plus(a, b, t)` の仕様**: String の幅 `t` の `(a..b).step(t)` が最初の `N` 個（`plusStr a t i`）を渡して `N` 番目で
止まるなら（`strPlusNext_desc`・`strPlusNext_same`・`strPlusNext_asc`・`strPlusNext_reach` で決まる）、数えた個数 `N` を返し、
状態を変えない（Spinel モードでは `N` が int64 に収まる前提）。 -/
theorem count_plus_call (ms : Methods) (hf : ms.find? "count_plus" = some StringPlusStepSpec.«count_plus») (a b t : String)
    (N : Nat) (d : Nat) (c : Ctx) (st : St)
    (hlt : ∀ i s, i < N → strPlusNext a t (some b) false i s = some (.str (plusStr a t i)))
    (hge : ∀ s, strPlusNext a t (some b) false N s = none) (hfuel : N < c.fuel)
    (hm : c.mode = .cruby ∨ N < 9223372036854775807) :
    table ms (d + 1) "count_plus" [.str a, .str b, .str t] c st = (.ok (.int N), st) := by
  have hfits := fits_of_n (n := N) hm
  let S : Nat → St := fun i =>
    { env := [("n", .int i), ("a", .str a), ("b", .str b), ("t", .str t)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["w"] ["w"] (do assign "n" (← binop .add (← var "n") (← lit 1)))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "step" [.str t] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S N) := by
    have hstep : ∀ i, i < N → ∀ s', s' = S i → ∃ v s'',
        blk [.str (plusStr a t i)] s' = (.ok v, s'') ∧ s'' = S (i + 1) := by
      intro i hi s' hs'
      subst hs'
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((i : Int) + 1) := by simpa using hfits (i + 1) (by omega)
      refine ⟨.int ((i : Int) + 1), S (i + 1), ?_, by simp [S]⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        lit_run h1, evalBinOp_add h2, liftE]
    obtain ⟨s', h, hs'⟩ := str_plus_step_inv (mode := c.mode) hlt hge (fun i s' => s' = S i) hstep hfuel rfl
    rw [h, hs']
  refine table_call_pure (m := StringPlusStepSpec.«count_plus») (S N) hf rfl ?_ rfl
  rw [StringPlusStepSpec.Code.«count_plus_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b), ("t", Value.str t)] "n" (Value.int 0)) st.out st.heap
      st.frames = S 0 := by
    rw [env_set_abt a b t "n" _ (by decide)]
    simp [S]
  have hp : StringPlusStepSpec.«count_plus».params = ["a", "b", "t"] := rfl
  simp only [StringPlusStepSpec.Code.«count_plus», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, hv "t" (.str t) (by simp [S, Env.lookup_cons]), bindO_ok,
    sendBlock_frange (hb := frangeBlockFallback_str_step a _), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`count_plus(a, a + t * m, t)`**: 終わりが始まりに空でない幅をちょうど `m` 回つないだ文字列なら、`m + 1` 個を数える。 -/
theorem count_plus_reach_call (ms : Methods) (hf : ms.find? "count_plus" = some StringPlusStepSpec.«count_plus») (a t : String)
    (ht : t ≠ "") (m : Nat) (d : Nat) (c : Ctx) (st : St) (hfuel : m + 1 < c.fuel)
    (hm : c.mode = .cruby ∨ m + 1 < 9223372036854775807) :
    table ms (d + 1) "count_plus" [.str a, .str (plusStr a t m), .str t] c st = (.ok (.int ((m : Int) + 1)), st) := by
  have := count_plus_call ms hf a (plusStr a t m) t (m + 1) d c st
    (fun i s hi => by rw [strPlusNext_reach ht]; simp [show i < m + 1 from hi])
    (fun s => by rw [strPlusNext_reach ht]; simp) hfuel hm
  simpa using this

/-- **`count_plus(a, b, t)`（始まりが終わりより後）**: 幅によらず何も渡さないので 0。 -/
theorem count_plus_desc_call (ms : Methods) (hf : ms.find? "count_plus" = some StringPlusStepSpec.«count_plus») (a b t : String)
    (h : charsCmp a.toList b.toList = 1) (d : Nat) (c : Ctx) (st : St) (hfuel : 0 < c.fuel) :
    table ms (d + 1) "count_plus" [.str a, .str b, .str t] c st = (.ok (.int 0), st) := by
  simpa using count_plus_call ms hf a b t 0 d c st (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
    (fun s => strPlusNext_desc h 0 s) hfuel (by omega)

/-- 最初の `N` 個の値の長さの合計。 -/
def lenSum (a t : String) : Nat → Nat
  | 0 => 0
  | i + 1 => lenSum a t i + (plusStr a t i).length

/-- 長さの合計の式: `2 * lenSum = N * (2 * a.length + (N - 1) * t.length)`。 -/
theorem lenSum_two (a t : String) : ∀ N, 2 * lenSum a t N = N * (2 * a.length + (N - 1) * t.length)
  | 0 => by simp [lenSum]
  | N + 1 => by
    rw [lenSum, Nat.mul_add, lenSum_two a t N, plusStr_length]
    cases N with
    | zero => simp
    | succ N =>
      simp only [Nat.add_sub_cancel]
      grind

theorem lenSum_mono (a t : String) {i j : Nat} (h : i ≤ j) : lenSum a t i ≤ lenSum a t j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (by simp [lenSum])
    · obtain rfl : i = j + 1 := by omega
      exact Nat.le_refl _

/-- **`total_len(a, b, t)` の仕様**: `count_plus` と同じ前提で、渡した値の長さの合計 `lenSum a t N` を返し、状態を変えない
（Spinel モードでは合計が int64 に収まる前提）。 -/
theorem total_len_call (ms : Methods) (hf : ms.find? "total_len" = some StringPlusStepSpec.«total_len») (a b t : String)
    (N : Nat) (d : Nat) (c : Ctx) (st : St)
    (hlt : ∀ i s, i < N → strPlusNext a t (some b) false i s = some (.str (plusStr a t i)))
    (hge : ∀ s, strPlusNext a t (some b) false N s = none) (hfuel : N < c.fuel)
    (hm : c.mode = .cruby ∨ lenSum a t N < 9223372036854775807) :
    table ms (d + 1) "total_len" [.str a, .str b, .str t] c st = (.ok (.int (lenSum a t N)), st) := by
  have hfits := fits_of_n (n := lenSum a t N) hm
  let S : Nat → St := fun i =>
    { env := [("n", .int (lenSum a t i)), ("a", .str a), ("b", .str b), ("t", .str t)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["w"] ["w"] (do assign "n" (← binop .add (← var "n") (← dispatch (table ms d) (← var "w") "length" [])))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "step" [.str t] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S N) := by
    have hstep : ∀ i, i < N → ∀ s', s' = S i → ∃ v s'',
        blk [.str (plusStr a t i)] s' = (.ok v, s'') ∧ s'' = S (i + 1) := by
      intro i hi s' hs'
      subst hs'
      have h2 : Fits c.mode ((lenSum a t (i + 1) : Nat) : Int) := hfits _ (lenSum_mono a t (by omega))
      refine ⟨.int (lenSum a t (i + 1)), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        dispatch_str, evalSend_length, liftE]
      have h2' : Fits c.mode ((lenSum a t i : Int) + ((plusStr a t i).length : Int)) := by simpa [lenSum] using h2
      simp [evalBinOp_add h2', lenSum]
    obtain ⟨s', h, hs'⟩ := str_plus_step_inv (mode := c.mode) hlt hge (fun i s' => s' = S i) hstep hfuel rfl
    rw [h, hs']
  refine table_call_pure (m := StringPlusStepSpec.«total_len») (S N) hf rfl ?_ rfl
  rw [StringPlusStepSpec.Code.«total_len_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b), ("t", Value.str t)] "n" (Value.int 0)) st.out st.heap
      st.frames = S 0 := by
    rw [env_set_abt a b t "n" _ (by decide)]
    simp [S, lenSum]
  have hp : StringPlusStepSpec.«total_len».params = ["a", "b", "t"] := rfl
  simp only [StringPlusStepSpec.Code.«total_len», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, hv "t" (.str t) (by simp [S, Env.lookup_cons]), bindO_ok,
    sendBlock_frange (hb := frangeBlockFallback_str_step a _), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`total_len(a, a + t * m, t)`**: 長さの合計 `x` は `2 * x = (m + 1) * (2 * a.length + m * t.length)` を満たす
（`a`, `a + t`, ..., `a + t * m` の長さの和）。 -/
theorem total_len_reach_call (ms : Methods) (hf : ms.find? "total_len" = some StringPlusStepSpec.«total_len») (a t : String)
    (ht : t ≠ "") (m : Nat) (d : Nat) (c : Ctx) (st : St) (hfuel : m + 1 < c.fuel)
    (hm : c.mode = .cruby ∨ lenSum a t (m + 1) < 9223372036854775807) :
    ∃ x : Nat, table ms (d + 1) "total_len" [.str a, .str (plusStr a t m), .str t] c st = (.ok (.int x), st) ∧
      2 * x = (m + 1) * (2 * a.length + m * t.length) := by
  refine ⟨lenSum a t (m + 1), total_len_call ms hf a (plusStr a t m) t (m + 1) d c st
    (fun i s hi => by rw [strPlusNext_reach ht]; simp [show i < m + 1 from hi])
    (fun s => by rw [strPlusNext_reach ht]; simp) hfuel hm, ?_⟩
  simpa using lenSum_two a t (m + 1)

end SpinelSem.Specs.StringPlusStepSpec
