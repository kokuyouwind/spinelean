import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TaggedName
import SpinelSem.ObjectIdentityLemmas

/-!
# tests/programs/tagged_name.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TaggedName.Code.<メソッド名>`）と、
それが評価器と一致すること（`TaggedName.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TaggedName.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TaggedName

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tagged_name.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TaggedName.program =
      { stdout := "\"guest!\"\n\"guest!\"\ntrue\n\"user 1!\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

theorem isDataH_strBuf (h : Heap) (s : String) : isDataH (h ++ [.strBuf s]) "String" = isDataH h "String" := by
  induction h with
  | nil => rfl
  | cons o h ih => cases o <;> simp [isDataH, ih]

/-- **名前がないとき（`tagged(nil)`）は、どちらのモードでも `"guest!"`**。リテラル `"guest"` は CRuby では書き換えでき、Spinel では
凍結しているが、返すのはどちらも新しい String で、前からあったオブジェクトは変えない。`hd` は、`String` という名前の Data のクラスが
ないこと。`hw` は、中身の同じ凍結した String の表がおかしくなっていないこと。 -/
theorem tagged_nil (ms : Methods) (hf : ms.find? "tagged" = some TaggedName.«tagged») (k : Nat) (c : Ctx) (st : St)
    (hd : isDataH st.heap "String" = false) (hw : FstrOk st.heap) :
    ∃ a new, table ms (k + 2) "tagged" [.nil] c st = (.ok (.ref "String" a), { st with heap := st.heap ++ new }) ∧
      (st.heap ++ new)[a]? = some (.strBuf "guest!") ∧ st.heap.length ≤ a := by
  cases hm : c.mode with
  | cruby =>
    refine ⟨st.heap.length, [.strBuf "guest!"], ?_, by simp, Nat.le_refl _⟩
    have h := table_call (k := k + 1) (c := c) (st := st) (m := TaggedName.«tagged») (vs := [.nil])
      (st2 := { st with env := [("out", .ref "String" st.heap.length), ("name", .nil)], heap := st.heap ++ [.strBuf "guest!"] })
      (v := .ref "String" st.heap.length) hf rfl (by
        rw [TaggedName.Code.«tagged_eq»]
        simp [TaggedName.Code.«tagged», TaggedName.«tagged», rubym, orM, bindO, strLit, evalStr, liftE, dispatch, hm, conv_lit_cruby,
          Value.truthy, Env.set, Env.lookup_cons]
        simp [Env.lookup_cons, dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, frozenQO, isDataH_strBuf, hd, show "String" ∉ neverFrozen by decide, strRefSendO,
          strGet, strOwnNames, strOwnO, strPiece, strDeref, strSetO, St.setHeap, Value.isStrRef])
    rw [h]
  | spinel =>
    obtain ⟨b, new, hi, hb, _, _⟩ := internO_ok "guest" hw
    refine ⟨(st.heap ++ new).length, new ++ [.strBuf "guest!"], ?_, by simp, by simp⟩
    have h := table_call (k := k + 1) (c := c) (st := st) (m := TaggedName.«tagged») (vs := [.nil])
      (st2 := { st with env := [("out", .ref "String" (st.heap ++ new).length), ("name", .nil)], heap := st.heap ++ (new ++ [.strBuf "guest!"]) })
      (v := .ref "String" (st.heap ++ new).length) hf rfl (by
        rw [TaggedName.Code.«tagged_eq»]
        simp [TaggedName.Code.«tagged», TaggedName.«tagged», rubym, orM, strLit, evalStr, dispatch, hm, conv_lit_spinel, Value.truthy, Env.set]
        rw [hi { st with env := [("name", .nil)] } rfl]
        simp only [bindO]
        rw [conv_frozen_fstr .spinel (st := { st with env := _, heap := st.heap ++ new }) hb]
        have hb' : (st.heap ++ new)[b]? = some (.frozen (.strBuf "guest") true) := hb
        simp [Env.lookup_cons, dispatchO, strRefSendO, hb', strSendO, strAllocO, allocO, strGet,
          strGetF, strOwnNames, strOwnO, strPiece, strDeref, strSetO, St.setHeap, Value.isStrRef])
    rw [h]

end SpinelSem.Specs.TaggedName
