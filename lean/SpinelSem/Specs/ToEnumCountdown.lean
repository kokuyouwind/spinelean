import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ToEnumCountdown
import SpinelSem.ToEnumLemmas

/-!
# tests/programs/to_enum_countdown.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ToEnumCountdown.Code.<メソッド名>`）と、
それが評価器と一致すること（`ToEnumCountdown.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ToEnumCountdown.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ToEnumCountdown

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/to_enum_countdown.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ToEnumCountdown.program =
      { stdout := "[5, 4, 3, 2, 1]\n[1]\n[]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### ブロックがなければ `return to_enum(:each)` で Enumerator を返す `each`

`to_enum(:each)` は、読む前の書き換え（`harness/source_rewrite_enum_for.rb`、docs/decisions/2026-12-24-to-enum.md）で、受け手の `each` を
呼ぶだけの `each` を持つクラス `Enumerator__sr_1` のオブジェクトの Enumerator になる。`Countdown#each` は、ブロックを渡されると
`n`, `n - 1`, …, `1` を順に渡す（`each_stopsW`）。渡されなければ Enumerator を返し（`each_blockless`）、その `to_a` が同じ値を集める。
-/

/-- トップレベルの文の時点のメソッド表。 -/
def methods : Methods :=
  [ToEnumCountdown.«countdown»] ++ ToEnumCountdown.«Countdown».toMethods ++ ToEnumCountdown.«Enumerator__sr_1».toMethods

theorem methods_free : EnumrFree methods := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `Countdown.new(n)` のオブジェクト。 -/
abbrev counter (n : Nat) : Value := .obj "Countdown" [("@from", .int n)]

/-- **ブロックを渡した `Countdown#each`**: `i` 番目（`i < n`）に `n - i` を渡し、ブロックが `break` すればそこで止まる。 -/
theorem each_stopsW {W : Nat → Prop} {k n : Nat} {c : Ctx} {h : Heap} (hfit : Fits c.mode n) (hfuel : n < c.fuel) :
    PackStopsW W (fun y st => table methods (k + 1) (blockName (methodKey "Countdown" "each")) [counter n]
      { c with blk := some y } st) h n (fun i _ v => v = .int (n - i)) := by
  intro y st J Q hst hJe hJh hJ0 hy
  let c' : Ctx := { c with blk := some y }
  let E0 : Env := [("%block", .bool true), ("self", counter n)]
  let E : Nat → Env := fun i => ("i", .int (n - i)) :: E0
  let COND : RubyM Value := do binop .gt (← var "i") (← lit 0)
  let BODY : RubyM Value := do
    let _ ← yieldM [← var "i"]
    assign "i" (← binop .sub (← var "i") (← lit 1))
  have h0 : Fits c'.mode 0 := fits_of_le (by decide) (by decide)
  have h1' : Fits c'.mode 1 := fits_of_le (by decide) (by decide)
  obtain ⟨r, s', hloop, hcase⟩ := whileLoop_count_err (cond := COND) (body := BODY) (c := c') (n := n)
    (fun i s => J i s ∧ HeapUpd W h s.heap ∧ s.env = E i) (fun s => J n s ∧ HeapUpd W h s.heap ∧ s.env = E n)
    (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s) (by
      intro i s hi ⟨hJ, hu, he⟩
      have hx : Env.lookup s.env "i" = .int (n - i) := by rw [he]; rfl
      refine ⟨.bool (decide ((n : Int) - i > 0)), s, ?_, fun hlt => ⟨by rw [show decide ((n : Int) - i > 0) = true by simp; omega]; rfl, ?_⟩, fun heq => ⟨by rw [show decide ((n : Int) - i > 0) = false by simp; omega]; rfl, heq ▸ ⟨hJ, hu, he⟩⟩⟩
      · simp only [COND, RubyM.bind_run, var_run, bindO_ok, hx, lit_run h0]
        rfl
      · have hyield : yieldM [.int (n - i)] c' s = y [.int (n - i)] s := yieldM_run rfl (u := .bool true) (by rw [he]; rfl) _
        rcases hy i hlt s _ hJ hu rfl with ⟨v, s2, h1, he1, hu1, hJ1⟩ | ⟨d, w, s2, h1, -, hQ⟩
        · left
          have hsub : Fits c'.mode ((n : Int) - i - 1) := by
            rcases hfit with hm | ⟨-, hm⟩
            · exact .inl hm
            · exact fits_of_le (by simp only [int64Min]; omega) (by omega)
          have hx1 : Env.lookup s2.env "i" = .int (n - i) := by rw [he1]; exact hx
          refine ⟨.int (n - i - 1), { s2 with env := s2.env.set "i" (.int (n - i - 1)) }, ?_, hJe _ _ _ hJ1, hu.trans hu1, ?_⟩
          · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hx, hyield, h1, hx1, lit_run h1']
            simp [binop, binopO, evalBinOp_sub hsub, assign_run, liftE]
          · have hnext : (n : Int) - i - 1 = n - ((i + 1 : Nat) : Int) := by omega
            simp [he1, he, E, E0, hnext, Env.set]
        · right
          refine ⟨.brkOut d w, s2, ?_, brkOut_ne_brk d w, brkOut_ne_next d w, ⟨d, w, rfl⟩, by simpa using hQ s2.env⟩
          simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hx, hyield, h1, bindO_error])
    c.fuel 0 { st with env := E 0 } (Nat.zero_le _) (by omega) ⟨hJe _ _ _ hJ0, hst, rfl⟩
  have hrun : ∀ (r' : Except Error Value) (s1 : St), bindO (whileLoop COND BODY c' c.fuel { st with env := E 0 }) (fun _ s => selfVal c' s) = (r', s1) →
      denote (table methods k) ToEnumCountdown.Countdown.«each».body c' { st with env := E0 } = (r', s1) := by
    intro r' s1 hr
    rw [ToEnumCountdown.Code.Countdown.«each_eq», ← hr]
    simp only [ToEnumCountdown.Code.Countdown.«each», RubyM.bind_run, blockGivenM_run]
    have hfrom : ivar "@from" c' { st with env := E0 } = (.ok (.int n), { st with env := E0 }) := rfl
    have hbl : (List.lookup blockMarker E0).isSome = true := rfl
    simp only [hbl, bindO_ok, show (Value.bool true).truthy = true from rfl, ite_true, RubyM.bind_run, RubyM.pure_run]
    erw [hfrom]
    simp only [bindO_ok, assign_run, whileM_run]
    simp [E, E0, Env.set, COND, BODY, c']
  rcases hcase with ⟨rfl, hJn, hu, he⟩ | ⟨e, rfl, ⟨d, w, rfl⟩, hQ⟩
  · refine ⟨_, _, table_block_call (m := ClassMember.toMethod "Countdown" (.defn ToEnumCountdown.Countdown.«each»))
      rfl rfl rfl rfl (hrun (.ok (counter n)) s' ?_), .inl ⟨_, rfl, rfl, hu, hJe _ _ _ hJn⟩⟩
    rw [hloop, bindO_ok]
    have hself : List.lookup selfKey s'.env = some (counter n) := by rw [he]; rfl
    simp [selfVal, evalSelf, hself, liftE]
  · refine ⟨_, _, table_block_call_error (m := ClassMember.toMethod "Countdown" (.defn ToEnumCountdown.Countdown.«each»))
      rfl rfl rfl rfl (hrun (.error (.brkOut d w)) s' ?_) (brkOut_ne_ret d w), .inr ⟨_, rfl, hQ⟩⟩
    rw [hloop, bindO_error]

/-- `to_enum(:each)` のために作ったクラスの `each` は、`Countdown#each` が渡す値をそのまま渡す。 -/
theorem wrapper_stopsW {W : Nat → Prop} {k n : Nat} {c : Ctx} {h : Heap} (hfit : Fits c.mode n) (hfuel : n < c.fuel) :
    PackStopsW W (fun y st => table methods (k + 2) (blockName (methodKey "Enumerator__sr_1" "each"))
      [.obj "Enumerator__sr_1" [("@__sr_r", counter n)]] { c with blk := some y } st) h n (fun i _ v => v = .int (n - i)) := by
  refine packStopsW_yield (x := "a") (E0 := [("%block", .bool true), ("self", .obj "Enumerator__sr_1" [("@__sr_r", counter n)])])
    (by decide) (table methods (k + 1)) c (each_stopsW (k := k) hfit hfuel) (fun Y st _ => ?_) rfl rfl
  rw [table_block_call_eq (m := ClassMember.toMethod "Enumerator__sr_1" (.defn ToEnumCountdown.Enumerator__sr_1.«each»)) rfl rfl rfl rfl]
  show blockCallEnd st.env (denote (table methods (k + 1)) ToEnumCountdown.Enumerator__sr_1.«each».body _ _) = _
  rw [ToEnumCountdown.Code.Enumerator__sr_1.«each_eq»]
  rfl

/-- `Countdown.new(n)` は、`n` を覚えたオブジェクトを作る。 -/
theorem counter_new {k n : Nat} {c : Ctx} {st : St} :
    newObj (table methods (k + 1)) "Countdown" [.int n] c st = (.ok (counter n), st) := by
  refine newObj_of_body' (m := ToEnumCountdown.Countdown.«initialize») rfl rfl rfl ?_
  rw [ToEnumCountdown.Code.Countdown.«initialize_eq»]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem wrapper_new {k n : Nat} {c : Ctx} {st : St} :
    newObj (table methods (k + 1)) "Enumerator__sr_1" [counter n] c st =
      (.ok (.obj "Enumerator__sr_1" [("@__sr_r", counter n)]), st) := by
  refine newObj_of_body' (m := ToEnumCountdown.Enumerator__sr_1.«initialize») rfl rfl rfl ?_
  rw [ToEnumCountdown.Code.Enumerator__sr_1.«initialize_eq»]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- **ブロックなしの `Countdown#each`**: 値は1つも渡さず、ブロックつきの `each` を回す Enumerator を返す。 -/
theorem each_blockless {k n : Nat} {c : Ctx} {st : St} :
    ∃ fs, table methods (k + 2) (methodKey "Countdown" "each") [counter n] c st =
      (.ok (.ref "Enumerator" st.heap.length), { st with heap := st.heap ++ [.fields fs] }) ∧
      Env.lookup fs enumrRecv = .obj "Enumerator__sr_1" [("@__sr_r", counter n)] ∧ Env.lookup fs enumrMeth = .sym "each" := by
  obtain ⟨fs, hnew, hrecv, hmeth⟩ := newObj_enumr_obj (k := k) (v := .obj "Enumerator__sr_1" [("@__sr_r", counter n)]) (c := c)
    (st := { st with env := [("self", counter n)] }) methods_free
  refine ⟨fs, ?_, hrecv, hmeth⟩
  rw [table_call_ret (m := ClassMember.toMethod "Countdown" (.defn ToEnumCountdown.Countdown.«each»)) rfl rfl
    (v := .ref "Enumerator" st.heap.length) (st2 := { st with env := [("self", counter n)], heap := st.heap ++ [.fields fs] })]
  show denote (table methods (k + 1)) ToEnumCountdown.Countdown.«each».body c { st with env := [("self", counter n)] } = _
  rw [ToEnumCountdown.Code.Countdown.«each_eq»]
  have hbl : (List.lookup blockMarker [("self", counter n)]).isSome = false := rfl
  have hself : selfVal c { st with env := [("self", counter n)] } = (.ok (counter n), { st with env := [("self", counter n)] }) := rfl
  have hsym : symLit "each" c { st with env := [("self", counter n)] } = (.ok (.sym "each"), { st with env := [("self", counter n)] }) := rfl
  simp only [ToEnumCountdown.Code.Countdown.«each», RubyM.bind_run, blockGivenM_run, bindO_ok, hbl,
    show (Value.bool false).truthy = false from rfl, Bool.false_eq_true, ite_false, hself, wrapper_new, hsym, hnew, returnM_run, bindO_error]

/-- **`countdown(n)` の仕様**: どんな自然数 `n` でも、`Countdown.new(n).each.to_a` は `n` から 1 まで並んだ `n` 個の新しい配列
`[n, n - 1, …, 1]` を返す。出力は変えず、もとからあった配列やオブジェクトも変えない。前提は、`n` が整数のモードに収まることと、
繰り返しの上限より小さいこと。 -/
theorem countdown_call (k n : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hfit : Fits c.mode n) :
    ∃ st' b, table methods (k + 7) "countdown" [.int n] c st = (.ok (.ref "Array" b), st') ∧
      arrGet st'.heap b = some ((List.range n).map fun i => .int (n - i)) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let E0 : Env := [("n", .int n)]
  obtain ⟨fs, hnew, hrecv, hmeth⟩ := each_blockless (k := k + 4) (n := n) (c := c) (st := { st with env := E0 })
  let H : Heap := st.heap ++ [.fields fs]
  have hf : fieldsGet (H ++ [.arr []]) st.heap.length = some fs := by
    rw [fieldsGet_append (by simp [H])]; exact fieldsGet_append_self _ _
  have hpack := enumr_obj_stopsW (k := k + 1) (W := (· = H.length)) (c := c) (methods_free _ (by decide)) (by simp [H]) hf hrecv hmeth
    (wrapper_stopsW (k := k + 2) (h := H ++ [.arr []]) hfit hfuel)
  obtain ⟨vs, s1, hto, he1, -, hr1, hu1, hvs, ho1⟩ := enumr_to_a_yieldsW (f := "to_a") builtinEnumTarget_enumrToA
    ⟨by rfl, by rfl, by rfl⟩ (by decide) (chunkYieldsW_of_packStopsW hpack) { st with env := E0, heap := H }
    (fun i vs s => vs = (List.range i).map (fun i : Nat => Value.int (n - i)) ∧ s.out = st.out) rfl
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) ⟨rfl, rfl⟩
    (fun i _ vs s v ⟨hvs, ho⟩ _ _ hv => ⟨by simp [hvs, hv, List.range_succ], ho⟩)
  refine ⟨_, H.length, table_call (m := ToEnumCountdown.«countdown») rfl rfl (v := .ref "Array" H.length) (st2 := s1) ?_,
    hvs ▸ hr1, ho1, rfl, (HeapUpd.append _ _ _).trans (hu1.mono fun j (hj : H.length ≤ j) => by simp [H] at hj; omega)⟩
  show denote (table methods (k + 6)) ToEnumCountdown.«countdown».body c { st with env := E0 } = _
  rw [ToEnumCountdown.Code.«countdown_eq»]
  have hx : Env.lookup E0 "n" = .int n := rfl
  simp only [ToEnumCountdown.Code.«countdown», RubyM.bind_run, var_run, bindO_ok, hx, counter_new,
    dispatch_obj _ _ _ (f := "each") (by decide), hnew, dispatch_ref _ _ (cls := "Enumerator") (f := "to_a") (by decide) (by decide) (by decide)]
  exact hto

end SpinelSem.Specs.ToEnumCountdown
