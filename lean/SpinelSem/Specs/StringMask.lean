import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StringMask
import SpinelSem.StrBangBlockLemmas

/-!
# tests/programs/string_mask.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StringMask.Code.<メソッド名>`）と、
それが評価器と一致すること（`StringMask.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StringMask.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StringMask

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/string_mask.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StringMask.program =
      { stdout := "a+b+c\na+b+c\nういう\nabc\n.a.b.c.\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **mask! の仕様**: `s` が番地 `a` の書き換えできる String（中身 `u`）なら、`mask!(s, t, r)` は番地 `a` の中身を `u.gsub(t, r)` の結果に
書き換えて、`s` そのものを返す。ほかの状態は変えない。`t` が現れず `gsub!` が nil を返すときも同じで、中身は `u` のまま
（`t` が現れる回数が fuel より小さいこと）。 -/
theorem mask_call (ms : Methods) (hf : ms.find? "mask!" = some StringMask.«mask!») (a : Nat) (u t r : String) (st : St)
    (ha : st.heap[a]? = some (.strBuf u)) (k : Nat) (c : Ctx)
    (hfuel : (gsubPieces t.toList u.toList).length - 1 < c.fuel) :
    table ms (k + 1) "mask!" [.ref "String" a, .str t, .str r] c st =
      (.ok (.ref "String" a), st.setHeap a (.strBuf (String.ofList (charsGsub t.toList r.toList u.toList)))) := by
  let S : St := { st with env := [("s", .ref "String" a), ("t", .str t), ("r", .str r)] }
  have hS : S.heap[a]? = some (.strBuf u) := ha
  have hsame : (gsubPieces t.toList u.toList).length ≤ 1 →
      st.heap.set a (.strBuf (String.ofList (charsGsub t.toList r.toList u.toList))) = st.heap := fun h => by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 ha
    rw [charsGsub_of_absent h, String.ofList_toList, ← he, List.set_getElem_self]
  rw [table_call (st2 := { S with heap := st.heap.set a (.strBuf (String.ofList (charsGsub t.toList r.toList u.toList))) })
    hf rfl ?_]
  · rfl
  rw [StringMask.Code.«mask!_eq»]
  have hp : StringMask.«mask!».params = ["s", "t", "r"] := rfl
  have h := gsub_bang_const (blk := fun ws s' => (blockM [] [] (var "r")).run ws c s') (bound := c.fuel) (t := t) (r := r) hS
    (by simp [strLock_eq hS, blockM, Block.run, blockO, bindParams, restoreVars, var_run, S, St.setHeap, Env.lookup_cons]) hfuel
  simp only [StringMask.Code.«mask!», hp, RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  have hvs : var "s" c S = (.ok (.ref "String" a), S) := by simp [var_run, S, Env.lookup_cons]
  have hvt : var "t" c S = (.ok (.str t), S) := by simp [var_run, S, Env.lookup_cons]
  show bindO (var "s" c S) _ = _
  rw [hvs, bindO_ok]
  show bindO (var "t" c S) _ = _
  rw [hvt, bindO_ok]
  rw [sendBlock_str_gsub_bang hS, h]
  split
  · rename_i hn
    simp [bindO_ok, var_run, S, Env.lookup_cons, hsame hn]
  · simp [bindO_ok, var_run, S, Env.lookup_cons, St.setHeap]

end SpinelSem.Specs.StringMask
