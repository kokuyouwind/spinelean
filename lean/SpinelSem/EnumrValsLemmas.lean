import SpinelSem.EnumPeekLemmas

/-!
# 値を分けて渡すメソッドの Enumerator の本体（`enumrValsE`）

docs/decisions/2026-12-08-enumerator-values.md。`map`・`count`・`any?` などの Enumerator の本体は、覚えたメソッドの名前で分け、
値を2つ渡す Enumerator のときだけ `yield(%x)` を `yield(%x[0], %x[1])` にする（`enumrValsE`）。

- `enumrValsE_other`: 覚えたメソッドの名前が値を2つ渡すもの（`each_with_index`・`with_index`・`each_with_object`）でも、
  受けた値をそのまま渡すもの（`enumrFwdNames`）でもなければ、本体は今までのまま
-/

namespace SpinelSem

/-- 値を2つ渡すか、受けた値をそのまま渡すメソッドの名前（`enumrValsE` が名前で分けるもの）。 -/
def enumrValsKinds : List String :=
  ["each_with_index", "with_index", "each_with_object", "%lazy_y2", "map", "collect", "flat_map", "filter_map",
    "collect_concat", "take_while", "find_index", "%each_enum"] ++ hashPairMeths.map (·.1) ++ ["%each2_vis"]

theorem caseSelect_enumrVals_other (mode : IntMode) {m : String} (hm : m ∉ enumrValsKinds) :
    caseSelect mode (.sym m)
      [[CasePat.sym "each_with_index", CasePat.sym "with_index", CasePat.sym "each_with_object",
        CasePat.sym "%lazy_y2"] ++ hashPairKinds,
       enumrFwdNames.map CasePat.sym] = .ok 2 := by
  have hne : ∀ f ∈ enumrValsKinds, ¬ f = m := fun f hf h => hm (h ▸ hf)
  simp only [enumrValsKinds, hashPairMeths, List.map, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true] at hne
  simp [caseSelect, patsMatch, enumrFwdNames, hashPairKinds, hashPairMeths, CasePat.eval, caseEq, evalBinOp_eq_sym, Value.truthy,
    Except.map, hne]

/-- **`enumrValsE` の今までの枝**: self の Enumerator が覚えたメソッドの名前 `m` が `enumrValsKinds` になければ、本体 `body` と同じ。 -/
theorem enumrValsE_other (call : Callee) (body : Expr) (c : Ctx) (st : St) {a : Nat} {fs : List (String × Value)} {m : String}
    (hcur : curRef st.env = some a) (hf : fieldsGet st.heap a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m)
    (hm : m ∉ enumrValsKinds) :
    denote call (enumrValsE body) c st = denote call body c st := by
  have hiv : ivar enumrMeth c st = (.ok (.sym m), st) := by simp [ivar, ivarO, hcur, hf, hmeth]
  simp only [enumrValsE, denote]
  rw [RubyM.bind_run_ok hiv]
  have hcs := caseSelect_enumrVals_other c.mode hm
  simp only [List.cons_append, List.nil_append] at hcs
  simp [caseM, caseO, hcs, denoteList, pickM]

/-- self の Enumerator（番地 `a`）が、ヒープ `h` で、`enumrValsKinds` にない名前のメソッドを覚えている。 -/
def ValsOther (h : Heap) (a : Nat) : Prop :=
  ∃ fs m, fieldsGet h a = some fs ∧ Env.lookup fs enumrMeth = .sym m ∧ m ∉ enumrValsKinds

/-- `enumrValsE_other` を、simp が条件つきで書き換えに使える形にしたもの（ヒープが `h` で self が `a` の状態ならどこでも）。 -/
theorem ValsOther.denote_eq {h : Heap} {a : Nat} (hv : ValsOther h a) :
    ∀ (call : Callee) (body : Expr) (c : Ctx) (s : St), curRef s.env = some a → s.heap = h →
      denote call (enumrValsE body) c s = denote call body c s := by
  intro call body c s hcur hh
  obtain ⟨fs, m, hf, hmeth, hm⟩ := hv
  exact enumrValsE_other call body c s hcur (hh ▸ hf) hmeth hm

theorem ValsOther.of_meth {h : Heap} {a : Nat} {fs : List (String × Value)} {m : String}
    (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m) (hm : m ∉ enumrValsKinds := by decide) :
    ValsOther h a := ⟨fs, m, hf, hmeth, hm⟩

/-- self の Enumerator（番地 `a`）が、ヒープ `h` で、値を2つ渡すメソッド（`each_with_index`・`with_index`・`each_with_object`）を
覚えている。 -/
def ValsTwo (h : Heap) (a : Nat) : Prop :=
  ∃ fs m, fieldsGet h a = some fs ∧ Env.lookup fs enumrMeth = .sym m ∧
    m ∈ ["each_with_index", "with_index", "each_with_object"]

theorem caseSelect_enumrVals_two (mode : IntMode) {m : String} (hm : m ∈ ["each_with_index", "with_index", "each_with_object"]) :
    caseSelect mode (.sym m)
      [[CasePat.sym "each_with_index", CasePat.sym "with_index", CasePat.sym "each_with_object",
        CasePat.sym "%lazy_y2"] ++ hashPairKinds,
       enumrFwdNames.map CasePat.sym] = .ok 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp [caseSelect, patsMatch, CasePat.eval, caseEq, evalBinOp_eq_sym, Value.truthy]

/-- **`enumrValsE` の分ける枝**: self の Enumerator が値を2つ渡すメソッドを覚えていれば、本体は `body.splitYield`。 -/
theorem ValsTwo.denote_eq {h : Heap} {a : Nat} (hv : ValsTwo h a) :
    ∀ (call : Callee) (body : Expr) (c : Ctx) (s : St), curRef s.env = some a → s.heap = h →
      denote call (enumrValsE body) c s = denote call body.splitYield c s := by
  intro call body c s hcur hh
  obtain ⟨fs, m, hf, hmeth, hm⟩ := hv
  have hiv : ivar enumrMeth c s = (.ok (.sym m), s) := by simp [ivar, ivarO, hcur, hh ▸ hf, hmeth]
  simp only [enumrValsE, denote]
  rw [RubyM.bind_run_ok hiv]
  have hcs := caseSelect_enumrVals_two c.mode hm
  simp only [List.cons_append, List.nil_append] at hcs
  simp [caseM, caseO, hcs, denoteList, pickM]

theorem ValsTwo.of_meth {h : Heap} {a : Nat} {fs : List (String × Value)} {m : String}
    (hf : fieldsGet h a = some fs) (hmeth : Env.lookup fs enumrMeth = .sym m)
    (hm : m ∈ ["each_with_index", "with_index", "each_with_object"] := by decide) :
    ValsTwo h a := ⟨fs, m, hf, hmeth, hm⟩

/-- `EnumObj` から `ValsOther`（覚えたメソッドの名前 `m` が `enumrValsKinds` にない）。 -/
theorem EnumObj.valsOther {h : Heap} {a : Nat} {r g : Value} {m : String} (hE : EnumObj h a r (.sym m) g)
    (hm : m ∉ enumrValsKinds := by decide) : ValsOther h a := by
  obtain ⟨fs, hf, -, hmeth, -⟩ := hE; exact ⟨fs, m, hf, hmeth, hm⟩

/-- `EnumObj` から `ValsTwo`（覚えたメソッドが値を2つ渡すもの）。 -/
theorem EnumObj.valsTwo {h : Heap} {a : Nat} {r g : Value} {m : String} (hE : EnumObj h a r (.sym m) g)
    (hm : m ∈ ["each_with_index", "with_index", "each_with_object"] := by decide) : ValsTwo h a := by
  obtain ⟨fs, hf, -, hmeth, -⟩ := hE; exact ⟨fs, m, hf, hmeth, hm⟩

/-- 2要素の配列の `[0]`・`[1]`。 -/
theorem dispatch_arr_get0 (call : Callee) {c : Ctx} {st : St} {p : Nat} {x0 x1 : Value}
    (h : arrGet st.heap p = some [x0, x1]) : dispatch call (.ref "Array" p) "[]" [.int 0] c st = (.ok x0, st) := by
  rw [dispatch_array]; simp [arraySendO, h, arrIndex, normIndex]

theorem dispatch_arr_get1 (call : Callee) {c : Ctx} {st : St} {p : Nat} {x0 x1 : Value}
    (h : arrGet st.heap p = some [x0, x1]) : dispatch call (.ref "Array" p) "[]" [.int 1] c st = (.ok x1, st) := by
  rw [dispatch_array]; simp [arraySendO, h, arrIndex, normIndex]

theorem arraySendO_get0 {mode : IntMode} {st : St} {p : Nat} {x0 x1 : Value}
    (h : arrGet st.heap p = some [x0, x1]) : arraySendO mode p "[]" [.int 0] st = (.ok x0, st) := by
  simp [arraySendO, h, arrIndex, normIndex]

theorem arraySendO_get1 {mode : IntMode} {st : St} {p : Nat} {x0 x1 : Value}
    (h : arrGet st.heap p = some [x0, x1]) : arraySendO mode p "[]" [.int 1] st = (.ok x1, st) := by
  simp [arraySendO, h, arrIndex, normIndex]

/-- 引数が2つ以上のブロック（`yieldBlkO`）に、2要素の配列1つを渡すのと、その要素2つを渡すのは同じ。 -/
theorem yieldBlkO_split {ps ls : List String} {run : St → Outcome Value} {s : St} {p : Nat} {x0 x1 : Value}
    (hps : 2 ≤ ps.length) (h : arrGet s.heap p = some [x0, x1]) :
    yieldBlkO ps ls run [x0, x1] s = yieldBlkO ps ls run [.ref "Array" p] s := by
  simp [yieldBlkO, yieldArgs, h, hps]

/-- 配列は Enumerator ではない（`enumrCallE` が、`map` などを覚えた Enumerator の元のレシーバを確かめる）。 -/
@[simp] theorem isAVH_array_enumerator (H : Heap) (b : Nat) : isAVH H (.ref "Array" b) "Enumerator" = false := by
  simp [isAVH, isAV, reservedClassNames, Value.className]; decide

end SpinelSem
