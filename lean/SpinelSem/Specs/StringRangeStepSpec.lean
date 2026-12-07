import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringRangeStepSpec
import SpinelSem.StringRangeStepLemmas
import SpinelSem.Specs.StringRangeSpec

/-!
# tests/programs/string_range_step_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringRangeStepSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringRangeStepSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringRangeStepSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringRangeStepSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_range_step_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringRangeStepSpec.program =
      { stdout := "\"adgj\"\n\"abcde\"\n\"\"\n\"azbb\"\n4\n15\n27\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 800) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 800) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.StringRangeSpec (joinTake joinTake_succ)

/-- 引数 `a`・`b`・`k` の環境に、新しいローカル変数 `x` を足す。 -/
theorem env_set_abk (a b : String) (k : Int) (x : String) (v : Value) (hx : x ∉ ["a", "b", "k"]) :
    Env.set [("a", .str a), ("b", .str b), ("k", .int k)] x v = [(x, v), ("a", .str a), ("b", .str b), ("k", .int k)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  simp [Env.set, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- **`join_step(a, b, k)` の仕様**: `(a..b).each` が渡す文字列の並びを `ss` とすると（`rb_str_upto_each` を写した `StrWalk` で、
`c.fuel` 回までに終わる）、幅 `k ≥ 1` の `step` は `ss` から `k` 個ごとに取った並び `pickEvery k.toNat 0 ss` を渡すので、呼び出しは
それをつないだ文字列を返し、状態を変えない。 -/
theorem join_step_walk_call (ms : Methods) (hf : ms.find? "join_step" = some StringRangeStepSpec.«join_step») (a b : String)
    (k : Int) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (w : StrWalk) (ss : List String) (d : Nat) (c : Ctx) (st : St)
    (hw : strWalkInit a (some b) false = .ok w) (hv : w.vals c.fuel = some ss) :
    table ms (d + 1) "join_step" [.str a, .str b, .int k] c st =
      (.ok (.str (joinTake (pickEvery k.toNat 0 ss) (pickEvery k.toNat 0 ss).length)), st) := by
  let ps := pickEvery k.toNat 0 ss
  let S : Nat → St := fun i =>
    { env := [("s", .str (joinTake ps i)), ("a", .str a), ("b", .str b), ("k", .int k)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["ch"] ["ch"] (do assign "s" (← binop .add (← var "s") (← var "ch")))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "step" [.int k] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S ps.length) := by
    have hstep : ∀ j (hj : j < ps.length) s', s' = S j → ∃ v s'',
        blk [.str ps[j]] s' = (.ok v, s'') ∧ s'' = S (j + 1) := by
      intro j hj s' hs'
      subst hs'
      refine ⟨.str (joinTake ps (j + 1)), S (j + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        binop_str, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp, strBinOp, joinTake_succ ps j hj, liftE]
    rw [blockSendO_srange_step]
    have hkk : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (by omega)
    obtain ⟨s', h, hs'⟩ := strStepO_inv (k := k.toNat) (fun j s' => s' = S j) (by omega) (by rw [hkk]; exact hfix) hw hv
      hstep rfl
    rw [hkk] at h
    rw [h, hs']
  refine table_call_pure (m := StringRangeStepSpec.«join_step») (S ps.length) hf rfl ?_ rfl
  rw [StringRangeStepSpec.Code.«join_step_eq»]
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b), ("k", Value.int k)] "s" (Value.str "")) st.out st.heap
      st.frames = S 0 := by
    rw [env_set_abk a b k "s" _ (by decide)]
    simp [S, joinTake]
  have hp : StringRangeStepSpec.«join_step».params = ["a", "b", "k"] := rfl
  simp only [StringRangeStepSpec.Code.«join_step», hp, RubyM.bind_run, bindO_ok, strLit_run (s := "") (by decide), assign_run,
    List.zip_cons_cons, List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, hv "k" (.int k) (by simp [S, Env.lookup_cons]), bindO_ok,
    sendBlock_frange (hb := frangeBlockFallback_str_step a _), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]
  rfl

/-- **`count_step(a, b, k)` の仕様**: `(a..b).each` が渡す文字列の並びを `ss` とすると、幅 `k ≥ 1` の `step` で数えた個数は
`ss.length` を `k` で割って切り上げた数（`k` は Integer なので `k.toNat` と書く）で、状態を変えない（Spinel モードでは個数が int64 に収まる）。 -/
theorem count_step_walk_call (ms : Methods) (hf : ms.find? "count_step" = some StringRangeStepSpec.«count_step»)
    (a b : String) (k : Int) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (w : StrWalk) (ss : List String) (d : Nat) (c : Ctx)
    (st : St) (hw : strWalkInit a (some b) false = .ok w) (hv : w.vals c.fuel = some ss)
    (hm : c.mode = .cruby ∨ ss.length < 9223372036854775807) :
    table ms (d + 1) "count_step" [.str a, .str b, .int k] c st = (.ok (.int (((ss.length + k.toNat - 1) / k.toNat : Nat) : Int)), st) := by
  let ps := pickEvery k.toNat 0 ss
  have hlen : ps.length = (ss.length + k.toNat - 1) / k.toNat := by
    simpa using pickEvery_length k.toNat (by omega) ss 0 (by omega)
  have hle : ps.length ≤ ss.length := pickEvery_length_le k.toNat ss 0
  have hfits := fits_of_n (n := ps.length) (by rcases hm with hm | hm; exact .inl hm; exact .inr (by omega))
  let S : Nat → St := fun i =>
    { env := [("n", .int i), ("a", .str a), ("b", .str b), ("k", .int k)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["t"] ["t"] (do assign "n" (← binop .add (← var "n") (← lit 1)))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "step" [.int k] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S ps.length) := by
    have hstep : ∀ j (hj : j < ps.length) s', s' = S j → ∃ v s'',
        blk [.str ps[j]] s' = (.ok v, s'') ∧ s'' = S (j + 1) := by
      intro j hj s' hs'
      subst hs'
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((j : Int) + 1) := by simpa using hfits (j + 1) (by omega)
      refine ⟨.int ((j : Int) + 1), S (j + 1), ?_, by simp [S]⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        lit_run h1, evalBinOp_add h2, liftE]
    rw [blockSendO_srange_step]
    have hkk : ((k.toNat : Nat) : Int) = k := Int.toNat_of_nonneg (by omega)
    obtain ⟨s', h, hs'⟩ := strStepO_inv (k := k.toNat) (fun j s' => s' = S j) (by omega) (by rw [hkk]; exact hfix) hw hv
      hstep rfl
    rw [hkk] at h
    rw [h, hs']
  rw [← hlen]
  refine table_call_pure (m := StringRangeStepSpec.«count_step») (S ps.length) hf rfl ?_ rfl
  rw [StringRangeStepSpec.Code.«count_step_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b), ("k", Value.int k)] "n" (Value.int 0)) st.out st.heap
      st.frames = S 0 := by
    rw [env_set_abk a b k "n" _ (by decide)]
    simp [S]
  have hp : StringRangeStepSpec.«count_step».params = ["a", "b", "k"] := rfl
  simp only [StringRangeStepSpec.Code.«count_step», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, hv "k" (.int k) (by simp [S, Env.lookup_cons]), bindO_ok,
    sendBlock_frange (hb := frangeBlockFallback_str_step a _), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`count_step(a, b, k)` の仕様**（数字だけの端）: どちらも数字だけで、両方が1文字ではないなら、`a` の数から `b` の数までの
個数 `m` を `k` で割って切り上げた数を返す。 -/
theorem count_step_nums_call (ms : Methods) (hf : ms.find? "count_step" = some StringRangeStepSpec.«count_step»)
    (a b : String) (ha : allDigits a.toList = true) (hb : allDigits b.toList = true) (h1 : ¬ (a.length = 1 ∧ b.length = 1))
    (k : Int) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (d : Nat) (c : Ctx) (st : St)
    (hfuel : (digitsVal b.toList - digitsVal a.toList + 1).toNat < c.fuel)
    (hm : c.mode = .cruby ∨ (digitsVal b.toList - digitsVal a.toList + 1).toNat < 9223372036854775807) :
    table ms (d + 1) "count_step" [.str a, .str b, .int k] c st =
      (.ok (.int ((((digitsVal b.toList - digitsVal a.toList + 1).toNat + k.toNat - 1) / k.toNat : Nat) : Int)), st) := by
  have hv := num_vals a.length (digitsVal b.toList) _ (digitsVal a.toList) c.fuel rfl hfuel
  have hl := count_step_walk_call ms hf a b k hk hfix _ _ d c st (strWalkInit_num a b false ha hb h1) hv (by simpa using hm)
  simpa using hl

end SpinelSem.Specs.StringRangeStepSpec
