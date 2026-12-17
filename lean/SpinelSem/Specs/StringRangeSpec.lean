import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringRangeSpec
import SpinelSem.StringRangeLemmas
import SpinelSem.StringLemmas

/-!
# tests/programs/string_range_spec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringRangeSpec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringRangeSpec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringRangeSpec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringRangeSpec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_range_spec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringRangeSpec.program =
      { stdout := "\"abcde\"\n\"\"\n\"ABCDEF\"\n\"x\"\n100\n4\n0\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 文字列の並びの先頭 `i` 個をつないだ文字列。 -/
def joinTake (ss : List String) (i : Nat) : String := (ss.take i).foldl (· ++ ·) ""

theorem joinTake_succ (ss : List String) (i : Nat) (hi : i < ss.length) : joinTake ss (i + 1) = joinTake ss i ++ ss[i] := by
  simp only [joinTake]
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hi]
  rfl

/-- **`letters(a, b)` の仕様**: `(a..b).each` が渡す文字列の並びを `ss` とすると（`rb_str_upto_each` を写した `StrWalk` で、
`c.fuel` 回までに終わる）、呼び出しはそれをつないだ文字列を返し、状態を変えない。 -/
theorem letters_walk_call (ms : Methods) (hf : ms.find? "letters" = some StringRangeSpec.«letters») (a b : String) (w : StrWalk)
    (ss : List String) (k : Nat) (c : Ctx) (st : St) (hw : strWalkInit a (some b) false = .ok w)
    (hv : w.vals c.fuel = some ss) :
    table ms (k + 1) "letters" [.str a, .str b] c st = (.ok (.str (joinTake ss ss.length)), st) := by
  let S : Nat → St := fun i =>
    { env := [("s", .str (joinTake ss i)), ("a", .str a), ("b", .str b)], out := st.out, heap := st.heap,
      frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["ch"] ["ch"] (do assign "s" (← binop .add (← var "s") (← var "ch")))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "each" [] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S ss.length) := by
    have hstep : ∀ j (hj : j < ss.length) s', s' = S j → ∃ v s'',
        blk [.str ss[j]] s' = (.ok v, s'') ∧ s'' = S (j + 1) := by
      intro j hj s' hs'
      subst hs'
      refine ⟨.str (joinTake ss (j + 1)), S (j + 1), ?_, rfl⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        binop_str, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp, strBinOp, joinTake_succ ss j hj, liftE]
    rw [blockSendO_srange_each]
    obtain ⟨s', h, hs'⟩ := strUptoO_inv (fun j s' => s' = S j) hw hv hstep rfl
    rw [h, hs']
  refine table_call_pure (m := StringRangeSpec.«letters») (S ss.length) hf rfl ?_ rfl
  rw [StringRangeSpec.Code.«letters_eq»]
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b)] "s" (Value.str "")) st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, joinTake]
  have hp : StringRangeSpec.«letters».params = ["a", "b"] := rfl
  simp only [StringRangeSpec.Code.«letters», hp, RubyM.bind_run, bindO_ok, strLit_run (s := "") (by decide), assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, sendBlock_frange (lo := .str a) (f := "each") (hb := rfl), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`letters(a, b)` の仕様**（ASCII の1文字どうし）: 文字の番号が `c0` から `c0 + k` までの1文字の Range なら、それらの文字を順に
つないだ文字列を返す（ASCII でない1文字どうしの Range は、CRuby が `succ` で進むので意味論の対象外。
docs/decisions/2026-12-17-utf8-strings.md で `hy` を足した）。 -/
theorem letters_call (ms : Methods) (hf : ms.find? "letters" = some StringRangeSpec.«letters») (x y : Char) (k : Nat)
    (hk : y.toNat = x.toNat + k) (hy : y.toNat < 128) (d : Nat) (c : Ctx) (st : St) (hfuel : k + 1 < c.fuel) :
    table ms (d + 1) "letters" [.str (String.singleton x), .str (String.singleton y)] c st =
      (.ok (.str (joinTake (charSpan x.toNat k) (k + 1))), st) := by
  have hw := strWalkInit_chr x y false (by omega) hy
  have hlt : ¬ y.toNat < x.toNat := by omega
  simp only [hlt, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false] at hw
  have hv := chr_vals k x.toNat c.fuel hfuel
  rw [← hk] at hv
  have hl : (charSpan x.toNat k).length = k + 1 := by simp [charSpan]
  rw [letters_walk_call ms hf _ _ _ _ d c st hw hv, hl]

/-- **`count_nums(a, b)` の仕様**: `(a..b).each` が渡す文字列の並びを `ss` とすると、呼び出しはその個数を返し、状態を変えない
（Spinel モードでは個数が int64 に収まる）。 -/
theorem count_nums_walk_call (ms : Methods) (hf : ms.find? "count_nums" = some StringRangeSpec.«count_nums») (a b : String)
    (w : StrWalk) (ss : List String) (k : Nat) (c : Ctx) (st : St) (hw : strWalkInit a (some b) false = .ok w)
    (hv : w.vals c.fuel = some ss) (hm : c.mode = .cruby ∨ ss.length < 9223372036854775807) :
    table ms (k + 1) "count_nums" [.str a, .str b] c st = (.ok (.int ss.length), st) := by
  have hfits := fits_of_n hm
  let S : Nat → St := fun i =>
    { env := [("n", .int i), ("a", .str a), ("b", .str b)], out := st.out, heap := st.heap, frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["t"] ["t"] (do assign "n" (← binop .add (← var "n") (← lit 1)))).run ws c s'
  have hE : blockSendO c.mode blk c.fuel (.frange (.str a) (.str b) false) "each" [] (S 0) =
      (.ok (.frange (.str a) (.str b) false), S ss.length) := by
    have hstep : ∀ j (hj : j < ss.length) s', s' = S j → ∃ v s'',
        blk [.str ss[j]] s' = (.ok v, s'') ∧ s'' = S (j + 1) := by
      intro j hj s' hs'
      subst hs'
      have h1 : Fits c.mode 1 := by simpa using hfits 1 (by omega)
      have h2 : Fits c.mode ((j : Int) + 1) := by simpa using hfits (j + 1) (by omega)
      refine ⟨.int ((j : Int) + 1), S (j + 1), ?_, by simp [S]⟩
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        lit_run h1, evalBinOp_add h2, liftE]
    rw [blockSendO_srange_each]
    obtain ⟨s', h, hs'⟩ := strUptoO_inv (fun j s' => s' = S j) hw hv hstep rfl
    rw [h, hs']
  refine table_call_pure (m := StringRangeSpec.«count_nums») (S ss.length) hf rfl ?_ rfl
  rw [StringRangeSpec.Code.«count_nums_eq»]
  have h0 : Fits c.mode 0 := by simpa using hfits 0 (by omega)
  have hs0 : St.mk (Env.set [("a", Value.str a), ("b", Value.str b)] "n" (Value.int 0)) st.out st.heap st.frames = S 0 := by
    simp [S, Env.set]
  have hp : StringRangeSpec.«count_nums».params = ["a", "b"] := rfl
  simp only [StringRangeSpec.Code.«count_nums», hp, RubyM.bind_run, bindO_ok, lit_run h0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : ∀ x v, (S 0).env.lookup x = v → var x c (S 0) = (.ok v, S 0) := fun x v h => by simp [var_run, h]
  rw [hv "a" (.str a) (by simp [S, Env.lookup_cons]), bindO_ok, hv "b" (.str b) (by simp [S, Env.lookup_cons]), bindO_ok,
    rangeM_str, bindO_ok, sendBlock_frange (lo := .str a) (f := "each") (hb := rfl), hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-- **`count_nums(a, b)` の仕様**（数字だけの端）: どちらも数字だけで、両方が1文字ではないなら、`a` の数から `b` の数までの
個数（`b < a` なら 0）を返す。 -/
theorem count_nums_call (ms : Methods) (hf : ms.find? "count_nums" = some StringRangeSpec.«count_nums») (a b : String)
    (ha : allDigits a.toList = true) (hb : allDigits b.toList = true) (h1 : ¬ (a.length = 1 ∧ b.length = 1)) (k : Nat)
    (c : Ctx) (st : St) (hfuel : (digitsVal b.toList - digitsVal a.toList + 1).toNat < c.fuel)
    (hm : c.mode = .cruby ∨ (digitsVal b.toList - digitsVal a.toList + 1).toNat < 9223372036854775807) :
    table ms (k + 1) "count_nums" [.str a, .str b] c st =
      (.ok (.int (digitsVal b.toList - digitsVal a.toList + 1).toNat), st) := by
  have hv := num_vals a.length (digitsVal b.toList) _ (digitsVal a.toList) c.fuel rfl hfuel
  have hl := count_nums_walk_call ms hf a b _ _ k c st (strWalkInit_num a b false ha hb h1) hv (by simpa using hm)
  simpa using hl

end SpinelSem.Specs.StringRangeSpec
