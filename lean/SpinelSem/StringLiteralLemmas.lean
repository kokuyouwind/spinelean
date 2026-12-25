import SpinelSem.ArgvLemmas

/-! # 同一性か凍結が見えうる文字列リテラル（docs/decisions/2026-12-25-string-literals.md）

`nil.%conv("%str_lit", "s")` は、CRuby モードでは書き換えできる新しい String、Spinel モードでは凍結した String になる。
だから、リテラルに足す `"s" << "t"` は、CRuby モードでは `"st"` になり、Spinel モードでは FrozenError で止まる。 -/

namespace SpinelSem

variable {inv : String → List Value → St → Outcome Value} {st : St} {s : String}

/-- CRuby モードでは、書き換えできる新しい String。 -/
theorem str_lit_cruby : dispatchO .cruby inv .nil "%conv" [.str "%str_lit", .str s] st =
    (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf s] }) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, hashConvNames, allocO]

/-- Spinel モードでは、凍結した String。 -/
theorem str_lit_spinel : dispatchO .spinel inv .nil "%conv" [.str "%str_lit", .str s] st =
    (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.frozen (.strBuf s) true] }) := by
  simp [dispatchO, convO, convKind, convUserObj, convToARecv, nilConvO, hashConvNames, allocO]

/-- **Spinel モードの `"s" << "t"` は FrozenError** で、リテラルを作ったほかに、何も変えない。 -/
theorem push_str_lit_spinel {call : Callee} {c : Ctx} {t : String} : ∃ m,
    bindO (dispatchO .spinel inv .nil "%conv" [.str "%str_lit", .str s] st) (fun v => dispatch call v "<<" [.str t] c) =
      (.error (.exc "FrozenError" m), { st with heap := st.heap ++ [.frozen (.strBuf s) true] }) := by
  rw [str_lit_spinel]
  exact strRef_push_frozen (s := s) (b := true) (by simp)

/-- **CRuby モードの `"s" << "t"` は `"st"`**。 -/
theorem push_str_lit_cruby {call : Callee} {c : Ctx} {t : String} :
    bindO (dispatchO .cruby inv .nil "%conv" [.str "%str_lit", .str s] st) (fun v => dispatch call v "<<" [.str t] c) =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.strBuf (s ++ t)] }) := by
  rw [str_lit_cruby]
  simp [bindO, dispatch, dispatchO, strRefSendO, strGet, strOwnNames, strOwnO, strPiece, strDeref, strSetO, St.setHeap, Value.isStrRef]

end SpinelSem
