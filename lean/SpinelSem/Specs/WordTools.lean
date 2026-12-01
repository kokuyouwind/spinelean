import SpinelSem.SpecSupport
import SpinelSem.FromRuby.WordTools
import SpinelSem.BuiltinLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/word_tools.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WordTools.Code.<メソッド名>`）と、
それが評価器と一致すること（`WordTools.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/WordTools.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WordTools

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/word_tools.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WordTools.program =
      { stdout := "true\nfalse\neven\nodd\n4\nPNG\n[8, 2, 6]\nd,c,a,b\ntrue\n-----\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-! ### palindrome?（downcase と reverse） -/

/-- 小文字にした文字の並びが、逆から読んでも同じか。 -/
def palSpec (s : String) : Bool :=
  decide ((s.toList.map Char.toLower) = (s.toList.map Char.toLower).reverse)

/-- `palindrome?(s)` は、ASCII の文字列 `s` について `palSpec s` を返し、状態を変えない。 -/
theorem palindrome_call (ms : Methods) (hf : ms.find? "palindrome?" = some WordTools.«palindrome?»)
    (s : String) (hs : isAscii s = true) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "palindrome?" [.str s] c st = (.ok (.bool (palSpec s)), st) := by
  refine table_call_pure' (m := WordTools.«palindrome?») hf rfl ?_
  rw [WordTools.Code.«palindrome?_eq»]
  simp [rubym, WordTools.Code.«palindrome?», WordTools.«palindrome?», evalSend_downcase hs, palSpec, String.ext_iff]

example : palSpec "Racecar" = true := by decide
example : palSpec "hello" = false := by decide

/-! ### parity（even?） -/

/-- `parity(n)` は、偶数なら `"even"`、奇数なら `"odd"` を返す（負の数でも）。 -/
theorem parity_call (ms : Methods) (hf : ms.find? "parity" = some WordTools.«parity») (n : Int) (k : Nat) (c : Ctx)
    (st : St) :
    table ms (k + 1) "parity" [.int n] c st = (.ok (.str (if n % 2 = 0 then "even" else "odd")), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := WordTools.«parity») hf rfl ?_ rfl
  rw [WordTools.Code.«parity_eq»]
  by_cases h : n % 2 = 0
  · simp [rubym, WordTools.Code.«parity», WordTools.«parity», h, strLit_run (show isAscii "even" = true by decide)]
  · simp [rubym, WordTools.Code.«parity», WordTools.«parity», h, strLit_run (show isAscii "odd" = true by decide)]

/-! ### count_words（split と length） -/

/-- `count_words(text)` は、空白で分けた単語の数を返す。`split` の配列がヒープの末尾に1つ増える。 -/
theorem count_words_call (ms : Methods) (hf : ms.find? "count_words" = some WordTools.«count_words»)
    (text : String) (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "count_words" [.str text] c st =
      (.ok (.int (strSplit text none).length),
        { st with heap := st.heap ++ [.arr ((strSplit text none).map .str)] }) := by
  rw [table_call (m := WordTools.«count_words») hf rfl
    (st2 := { st with env := [("text", .str text)], heap := st.heap ++ [.arr ((strSplit text none).map .str)] })]
  rw [WordTools.Code.«count_words_eq»]
  simp [rubym, WordTools.Code.«count_words», WordTools.«count_words», allocO, dispatch, dispatchO, strAllocO, arraySendO, arrGet]

/-- 数えた単語は、空でなく、空白を含まない（`count_words` が数えているものの性質）。 -/
theorem count_words_words (text : String) :
    ∀ w ∈ strSplit text none, w ≠ "" ∧ ∀ x ∈ w.toList, isRubySpace x = false := strSplit_words text

/-! ### evens（each・even?・<<） -/

/-- 偶数だけを順に残したリスト。 -/
def evensOf (xs : List Int) : List Int := xs.filter (fun x => x % 2 == 0)

theorem evensOf_take_succ (xs : List Int) {i : Nat} (hi : i < xs.length) :
    evensOf (xs.take (i + 1)) = evensOf (xs.take i) ++ (if xs[i] % 2 = 0 then [xs[i]] else []) := by
  simp only [evensOf]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases h : xs[i] % 2 = 0 <;> simp [h]

/-- **`evens(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、偶数だけを順に集めた新しい配列を返す。
新しい配列はヒープの末尾（番地 `st.heap.length`）に置かれ、ほかの状態は変えない。繰り返しの上限が長さより大きいこと。 -/
theorem evens_call (ms : Methods) (hms : ms.find? "evens" = some WordTools.«evens») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "evens" [.ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (ints (evensOf xs))] }) := by
  let o := st.heap.length
  have hb : b < o := by
    simp only [arrGet] at ha
    split at ha
    · rename_i h; exact (List.getElem?_eq_some_iff.mp h).1
    · simp at ha
  let H : Nat → Heap := fun i => st.heap ++ [.arr (ints (evensOf (xs.take i)))]
  let S : Nat → St := fun i =>
    { env := [("out", .ref "Array" o), ("xs", .ref "Array" b)], out := st.out, heap := H i, frames := st.frames }
  have hHb : ∀ i, arrGet (H i) b = some (ints xs) := by
    intro i
    simp only [H, arrGet, List.getElem?_append_left hb]
    simpa [arrGet] using ha
  have hHo : ∀ i, arrGet (H i) o = some (ints (evensOf (xs.take i))) := by
    intro i; simp [H, arrGet, o]
  have hset : ∀ i v, (H i).set o v = st.heap ++ [v] := by
    intro i v; simp [H, o]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do
        if (← dispatch (table ms k) (← var "x") "even?" []).truthy then
          dispatch (table ms k) (← var "out") "<<" [← var "x"]
        else
          pure .nil)) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s =>
      (blockM ["x"] ["x"] (do
        if (← dispatch (table ms k) (← var "x") "even?" []).truthy then
          dispatch (table ms k) (← var "out") "<<" [← var "x"]
        else
          pure .nil)).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      by_cases hev : xs[i] % 2 = 0
      · have hH : (H i).set o (.arr ((evensOf (xs.take i)).map .int ++ [.int xs[i]])) = H (i + 1) := by
          rw [hset]; simp [H, evensOf_take_succ xs hi, hev, ints]
        refine ⟨.ref "Array" o, S (i + 1), ?_, rfl⟩
        simp only [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, RubyM.bind_run, var_run,
          bindO_ok, Env.lookup_cons, List.filter, List.lookup]
        simp [rubym, hev, dispatch_array, arraySendO, St.setHeap, hHo i, hH, ints, List.getElem_map]
      · have hH : H (i + 1) = H i := by simp [H, evensOf_take_succ xs hi, hev]
        refine ⟨.nil, S (i + 1), ?_, rfl⟩
        simp only [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, RubyM.bind_run, var_run,
          bindO_ok, Env.lookup_cons, List.filter, List.lookup, hH]
        simp [rubym, hev, ints, List.getElem_map]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact hHb i) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  rw [table_call (m := WordTools.«evens») (st2 := S xs.length) (v := .ref "Array" st.heap.length) hms rfl]
  · simp [S, H, o]
  rw [WordTools.Code.«evens_eq»]
  have hp : WordTools.«evens».params = ["xs"] := rfl
  have hs0 : ({ env := Env.set [("xs", Value.ref "Array" b)] "out" (.ref "Array" o), out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } : St) = S 0 := by
    simp [S, H, Env.set, evensOf, ints]
  simp only [WordTools.Code.«evens», hp, RubyM.bind_run, bindO_ok, assign_run, arrLit, allocO, List.zip_cons_cons,
    List.zip_nil_left]
  rw [hs0]
  have hv : var "xs" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hv, bindO_ok, hE, bindO_ok]
  simp [var_run, S, Env.lookup_cons, o]

example : evensOf [3, 8, 5, 2, 6] = [8, 2, 6] := by decide

end SpinelSem.Specs.WordTools
