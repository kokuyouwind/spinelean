import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringBlockSpecs
import SpinelSem.StrBlockLemmas

/-!
# tests/programs/string_block_specs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringBlockSpecs.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringBlockSpecs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringBlockSpecs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringBlockSpecs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_block_specs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringBlockSpecs.program =
      { stdout := "294\ntrue\n4\n0\n\"he[l][l]o\"\ntrue\n\"[]a[]b[]\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-! ### byte_sum（each_byte） -/

/-- 先頭の `i` 文字の番号の和。 -/
def bsum (cs : List Char) (i : Nat) : Nat := ((cs.take i).map Char.toNat).sum

theorem bsum_succ (cs : List Char) {i : Nat} (h : i < cs.length) : bsum cs (i + 1) = bsum cs i + (cs[i]'h).toNat := by
  unfold bsum
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append, List.sum_append]
  simp

theorem take_sum_le : ∀ (l : List Nat) (i : Nat), (l.take i).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, i + 1 => by have := take_sum_le xs i; simp; omega

theorem bsum_le (cs : List Char) (i : Nat) : bsum cs i ≤ (cs.map Char.toNat).sum := by
  unfold bsum
  rw [List.map_take]
  exact take_sum_le _ _

theorem bsum_full (cs : List Char) : bsum cs cs.length = (cs.map Char.toNat).sum := by
  simp [bsum]

/-- **byte_sum の仕様**: ASCII の `s` について、`byte_sum(s)` は文字の番号の和を返し、状態を変えない。
Spinel モードでは和が int64 に収まること。 -/
theorem byte_sum_call (ms : Methods) (hf : ms.find? "byte_sum" = some StringBlockSpecs.«byte_sum») (s : String)
    (hs : isAscii s = true) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ (s.toList.map Char.toNat).sum ≤ 9223372036854775807) (hfuel : s.toList.length < c.fuel) :
    table ms (k + 1) "byte_sum" [.str s] c st = (.ok (.int (s.toList.map Char.toNat).sum), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, Fits c.mode (bsum s.toList i) := fun i => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by have := bsum_le s.toList i; omega)
  let S : Nat → St := fun i =>
    { env := [("t", .int (bsum s.toList i)), ("s", .str s)], out := st.out, heap := st.heap, frames := st.frames }
  have hE : sendBlock (table ms k) (.str s) "each_byte" []
      (blockM ["b"] ["b"] (do assign "t" (← binop .add (← var "t") (← var "b")))) c (S 0) =
      (.ok (.str s), S s.toList.length) := by
    let blk : List Value → St → Outcome Value := fun ws s' =>
      (blockM ["b"] ["b"] (do assign "t" (← binop .add (← var "t") (← var "b")))).run ws c s'
    have hstep : ∀ i (h : i < (s.toList.map (fun c => Value.int c.toNat)).length),
        blk [(s.toList.map (fun c => Value.int c.toNat))[i]] (S i) = (.ok (.int (bsum s.toList (i + 1))), S (i + 1)) := by
      intro i hi
      simp only [List.length_map] at hi
      have hadd : Fits c.mode (bsum s.toList i + (s.toList[i]'hi).toNat) := by
        have := hfit (i + 1); rw [bsum_succ _ hi] at this; push_cast at this; exact this
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_add hadd, bsum_succ _ hi]
    rw [sendBlock_str, blockSendO_str_each_byte, strBlockItems_each_byte hs]
    have h := strItemsO_run (blk := blk) (bound := c.fuel) (v := .str s) (f := "each_byte") S
      (fun i => .int (bsum s.toList (i + 1))) hstep (by rw [List.length_map]; exact hfuel)
    rw [List.length_map] at h
    exact h
  refine table_call_pure (m := StringBlockSpecs.«byte_sum») (S s.toList.length) hf rfl ?_ rfl
  rw [StringBlockSpecs.Code.«byte_sum_eq»]
  have hs0 : ({ env := Env.set [("s", Value.str s)] "t" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set, bsum]
  have hp : StringBlockSpecs.«byte_sum».params = ["s"] := rfl
  simp only [StringBlockSpecs.Code.«byte_sum», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : var "s" c (S 0) = (.ok (.str s), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, bsum_full]

/-! ### line_count（each_line） -/

/-- **line_count の仕様**: ASCII の `s` について、`line_count(s)` は `s.lines` の行の数を返し、状態を変えない
（行の数は文字の数以下なので、Spinel モードでも int64 に収まることを前提にする）。 -/
theorem line_count_call (ms : Methods) (hf : ms.find? "line_count" = some StringBlockSpecs.«line_count») (s : String)
    (hs : isAscii s = true) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ (charsLines s.toList).length ≤ 9223372036854775807)
    (hfuel : (charsLines s.toList).length < c.fuel) :
    table ms (k + 1) "line_count" [.str s] c st = (.ok (.int (charsLines s.toList).length), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i ≤ (charsLines s.toList).length → Fits c.mode (i : Int) := fun i hi => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_of_nonneg (by omega) (by omega)
  let S : Nat → St := fun i =>
    { env := [("n", .int i), ("s", .str s)], out := st.out, heap := st.heap, frames := st.frames }
  let ys := (charsLines s.toList).map (fun l => Value.str (String.ofList l))
  have hE : sendBlock (table ms k) (.str s) "each_line" []
      (blockM ["l"] ["l"] (do assign "n" (← binop .add (← var "n") (← lit 1)))) c (S 0) =
      (.ok (.str s), S (charsLines s.toList).length) := by
    let blk : List Value → St → Outcome Value := fun ws s' =>
      (blockM ["l"] ["l"] (do assign "n" (← binop .add (← var "n") (← lit 1)))).run ws c s'
    have hstep : ∀ i (h : i < ys.length), blk [ys[i]] (S i) = (.ok (.int ((i + 1 : Nat) : Int)), S (i + 1)) := by
      intro i hi
      have hadd : Fits c.mode ((i : Int) + 1) := by
        have := hfit (i + 1) (by simp [ys] at hi; omega); push_cast at this; exact this
      simp [List.lookup, blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        lit_run hc1, evalBinOp_add hadd]
    rw [sendBlock_str, blockSendO_str_each_line, strBlockItems_each_line hs]
    have h := strItemsO_run (blk := blk) (bound := c.fuel) (v := .str s) (f := "each_line") S
      (fun i => .int ((i + 1 : Nat) : Int)) hstep (by simpa [ys] using hfuel)
    simpa [ys] using h
  refine table_call_pure (m := StringBlockSpecs.«line_count») (S (charsLines s.toList).length) hf rfl ?_ rfl
  rw [StringBlockSpecs.Code.«line_count_eq»]
  have hs0 : ({ env := Env.set [("s", Value.str s)] "n" (.int 0), out := st.out, heap := st.heap, frames := st.frames } : St) = S 0 := by
    simp [S, Env.set]
  have hp : StringBlockSpecs.«line_count».params = ["s"] := rfl
  simp only [StringBlockSpecs.Code.«line_count», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : var "s" c (S 0) = (.ok (.str s), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons]

/-! ### bracket（gsub のブロック） -/

/-- **bracket の仕様**: ASCII の `s`・`t` について、`bracket(s, t)` はブロックなしの `s.gsub(t, "[" + t + "]")` と同じ文字列を返し、
状態を変えない（ブロックを呼ぶ回数が fuel より小さいこと）。 -/
theorem bracket_call (ms : Methods) (hf : ms.find? "bracket" = some StringBlockSpecs.«bracket») (s t : String)
    (hs : isAscii s = true) (ht : isAscii t = true) (k : Nat) (c : Ctx) (st : St)
    (hfuel : (gsubPieces t.toList s.toList).length - 1 < c.fuel) :
    table ms (k + 1) "bracket" [.str s, .str t] c st =
      (.ok (.str (String.ofList (charsGsub t.toList ("[" ++ t ++ "]").toList s.toList))), st) := by
  let S : St := { env := [("s", .str s), ("t", .str t)], out := st.out, heap := st.heap, frames := st.frames }
  refine table_call_pure S hf rfl ?_ rfl
  rw [StringBlockSpecs.Code.«bracket_eq»]
  simp only [StringBlockSpecs.Code.«bracket», StringBlockSpecs.«bracket», List.zip, List.zipWith, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, show ("t" == "s") = false from rfl]
  rw [sendBlock_str, blockSendO_str_gsub]
  refine strGsubBlkO_const hs ht ?_ hfuel
  simp [blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
    strLit_run (show isAscii "[" = true by decide), strLit_run (show isAscii "]" = true by decide), evalBinOp_concat]

end SpinelSem.Specs.StringBlockSpecs
