import SpinelSem.SpecSupport
import SpinelSem.ByteStrLemmas
import SpinelSem.StrBlockLemmas
import SpinelSem.BlockBuiltinLemmas
import SpinelSem.StrUtf8Lemmas
import SpinelSem.FromRuby.ByteRebuild

/-!
# tests/programs/byte_rebuild.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ByteRebuild.Code.<メソッド名>`）と、
それが評価器と一致すること（`ByteRebuild.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ByteRebuild.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ByteRebuild

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/byte_rebuild.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ByteRebuild.program =
      { stdout := "héllo日本\n\"\"\ntrue\n9\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **rebuild の仕様**: どんな文字列 `s` も、UTF-8 のバイトを1つずつ ASCII-8BIT の String に書き写して UTF-8 に戻すと、`s` を中身にした
書き換えできる新しい String になる。書き写している途中のバイト列は、UTF-8 として正しいとは限らない。ほかの状態は変えない。 -/
theorem rebuild_call (ms : Methods) (hf : ms.find? "rebuild" = some ByteRebuild.«rebuild») (s : String) (k : Nat) (c : Ctx)
    (st : St) (hfuel : (strBytes s).length < c.fuel) :
    table ms (k + 1) "rebuild" [.str s] c st =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf s] }) := by
  -- `i` バイト書き写したときの状態
  let S : Nat → St := fun i =>
    { env := [("out", .ref "String" st.heap.length), ("s", .str s)], out := st.out,
      heap := st.heap ++ [.byteStr .binary ((strBytes s).take i)], frames := st.frames }
  have hget : ∀ i, (S i).heap[st.heap.length]? = some (.byteStr .binary ((strBytes s).take i)) := fun i => by simp [S]
  have hE : sendBlock (table ms k) (.str s) "each_byte" []
      (blockM ["b"] ["b"] (do dispatch (table ms k) (← var "out") "<<" [← var "b"])) c (S 0) =
      (.ok (.str s), S (strBytes s).length) := by
    let blk : List Value → St → Outcome Value := fun ws s' =>
      (blockM ["b"] ["b"] (do dispatch (table ms k) (← var "out") "<<" [← var "b"])).run ws c s'
    have hstep : ∀ i (h : i < (strByteVals s).length),
        blk [(strByteVals s)[i]] (S i) = (.ok (.ref "String" st.heap.length), S (i + 1)) := by
      intro i hi
      simp only [strByteVals, List.length_map] at hi
      have hb : (strBytes s)[i] < 256 := strBytes_lt s _ (List.getElem_mem hi)
      have hp := dispatch_bytes_push (c := c)
        (st := { S i with env := [("b", .int (strBytes s)[i]), ("out", .ref "String" st.heap.length), ("s", .str s)] })
        (table ms k) st.heap.length ((strBytes s).take i) (strBytes s)[i] hb (hget i)
      have ht : (strBytes s).take (i + 1) = (strBytes s).take i ++ [(strBytes s)[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
      simp only [S] at hp
      simp [blk, S, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, strByteVals, List.lookup]
      rw [hp, ht]
      simp [St.setHeap, handleO, excO]
    rw [sendBlock_str, blockSendO_str_each_byte, strBlockItems_each_byte_utf8]
    have h := strItemsO_run (blk := blk) (bound := c.fuel) (v := .str s) (f := "each_byte") S
      (fun _ => .ref "String" st.heap.length) hstep (by simp only [strByteVals, List.length_map]; exact hfuel)
    simp only [strByteVals, List.length_map] at h
    exact h
  rw [table_call (st2 := { S 0 with heap := st.heap ++ [.strBuf s] }) hf rfl ?_]
  rw [ByteRebuild.Code.«rebuild_eq»]
  have hp : ByteRebuild.«rebuild».params = ["s"] := rfl
  simp only [ByteRebuild.Code.«rebuild», hp, RubyM.bind_run, bindO_ok, strLit_run_utf8, dispatch_str_b, assign_run, List.zip_cons_cons,
    List.zip_nil_left]
  have hs0 : St.mk (Env.set [("s", Value.str s)] "out" (.ref "String" st.heap.length)) st.out
      (st.heap ++ [.byteStr .binary (strBytes "")]) st.frames = S 0 := by
    simp [S, Env.set, strBytes]
  rw [hs0]
  have hv : ∀ i, var "s" c (S i) = (.ok (.str s), S i) := fun i => by simp [var_run, S, Env.lookup_cons]
  have ho : ∀ i, var "out" c (S i) = (.ok (.ref "String" st.heap.length), S i) := fun i => by simp [var_run, S, Env.lookup_cons]
  rw [hv, bindO_ok, hE, bindO_ok, ho, bindO_ok]
  rw [dispatch_bytes_force_utf8 _ _ _ _ s (hget _) (by rw [List.take_length]; exact bytesUtf8?_strBytes s)]
  simp [S, St.setHeap]

end SpinelSem.Specs.ByteRebuild
