import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorNewEndless
import SpinelSem.GeneratorLemmas

/-!
# tests/programs/enumerator_new_endless.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorNewEndless.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorNewEndless.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorNewEndless.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorNewEndless

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_new_endless.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorNewEndless.program =
      { stdout := "[3, 7, 11, 15, 19]\n[0, -2, -4]\n[7]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 終わりのない `Enumerator.new` の、はじめの `n` 個

`Enumerator.new { |y| … }` は、読む前の書き換え（`harness/source_rewrite_generators.rb`、docs/decisions/2026-12-24-enumerator-new.md）で、
ブロックの本体を `each` に持つクラス `Enumerator__sr_1` のオブジェクトの Enumerator になる。`each` は自分では終わらず、
`i` 番目に `from + i * step` を渡す（`each_untilW`）。`first(n)` は `n` 個目を受け取ったところで止める（`enumr_first_untilW`）。
-/

/-- トップレベルの文の時点のメソッド表。 -/
def methods : Methods := [EnumeratorNewEndless.«count_up»] ++ EnumeratorNewEndless.«Enumerator__sr_1».toMethods

theorem methods_free : EnumrFree methods := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- 本体を `each` に持つオブジェクト。 -/
def source (a s : Int) : List (String × Value) := [("@step", .int s), ("@from", .int a)]

/-- `Enumerator.new` の本体: `i` 番目に `a + i * s` を渡し、受け手が `break` するまで続ける。 -/
theorem each_untilW {W : Nat → Prop} {k N : Nat} {a s : Int} {c : Ctx} {h : Heap}
    (hfit : ∀ i ≤ N, Fits c.mode (a + i * s)) (hfuel : N < c.fuel) :
    PackUntilW W (fun y st => table methods (k + 1) (blockName (methodKey "Enumerator__sr_1" "each")) [.obj "Enumerator__sr_1" (source a s)]
      { c with blk := some y } st) h N (fun i _ v => v = .int (a + i * s)) := by
  intro y st J Q hst hJe hJh hJ0 hy
  let c' : Ctx := { c with blk := some y }
  let E : Nat → Env := fun i => [("x", .int (a + i * s)), ("step", .int s), ("from", .int a), ("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))]
  let BODY : RubyM Value := do
    let _ ← yieldM [← var "x"]
    assign "x" (← binop .add (← var "x") (← var "step"))
  have hstep : ∀ i st', i ≤ N → (J i st' ∧ HeapUpd W h st'.heap ∧ st'.env = E i) →
      (i < N ∧ ∃ v s', BODY c' st' = (.ok v, s') ∧ (J (i + 1) s' ∧ HeapUpd W h s'.heap ∧ s'.env = E (i + 1))) ∨
      (∃ d w s', BODY c' st' = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) := by
    intro i st' hi ⟨hJ, hu, he⟩
    have hyield : yieldM [.int (a + i * s)] c' st' = y [.int (a + i * s)] st' := yieldM_run rfl (u := .bool true) (by rw [he]; rfl) _
    have hx : Env.lookup st'.env "x" = .int (a + i * s) := by rw [he]; rfl
    rcases hy i hi st' _ hJ hu rfl with ⟨hlt, v, s', h1, he1, hu1, hJ1⟩ | ⟨d, w, s', h1, -, hQ⟩
    · left
      have hnext : a + (i : Int) * s + s = a + ((i + 1 : Nat) : Int) * s := by push_cast; rw [Int.add_mul]; omega
      have hadd : Fits c'.mode (a + (i : Int) * s + s) := by rw [hnext]; exact hfit _ hlt
      have hx1 : Env.lookup s'.env "x" = .int (a + i * s) := by rw [he1]; exact hx
      have hs1 : Env.lookup s'.env "step" = .int s := by rw [he1, he]; rfl
      refine ⟨hlt, .int (a + i * s + s), { s' with env := s'.env.set "x" (.int (a + i * s + s)) }, ?_, hJe _ _ _ hJ1, hu.trans hu1, ?_⟩
      · simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hx, hyield, h1, hx1, hs1]
        simp [binop, binopO, evalBinOp_add hadd, assign_run, liftE]
      · simp [he1, he, E, hnext, Env.set]
    · right
      refine ⟨d, w, s', ?_, hQ⟩
      simp only [BODY, RubyM.bind_run, var_run, bindO_ok, hx, hyield, h1, bindO_error]
  obtain ⟨d, w, s', hloop, hQ⟩ := whileLoop_until (N := N) _ (fun d w s' => ∀ E : Env, Q (.brkOut d w) { s' with env := E }) hstep
    c.fuel 0 { st with env := E 0 } (Nat.zero_le _) (by omega) ⟨hJe _ _ _ hJ0, hst, rfl⟩
  refine ⟨.brkOut d w, s', ?_, by simpa using hQ s'.env⟩
  refine table_block_call_error (m := ClassMember.toMethod "Enumerator__sr_1" (.defn EnumeratorNewEndless.Enumerator__sr_1.«each»))
    rfl rfl rfl rfl ?_ (brkOut_ne_ret d w)
  show denote (table methods k) EnumeratorNewEndless.Enumerator__sr_1.«each».body c'
    { st with env := [("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))] } = _
  rw [EnumeratorNewEndless.Code.Enumerator__sr_1.«each_eq»]
  have hfrom : ivar "@from" c' { st with env := [("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))] } =
      (.ok (.int a), { st with env := [("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))] }) := rfl
  have hs : ivar "@step" c' { st with env := [("from", .int a), ("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))] } =
      (.ok (.int s), { st with env := [("from", .int a), ("%block", .bool true), ("self", .obj "Enumerator__sr_1" (source a s))] }) := rfl
  simp only [EnumeratorNewEndless.Code.Enumerator__sr_1.«each», RubyM.bind_run, hfrom, bindO_ok, assign_run]
  erw [hs]
  simp only [bindO_ok, var_run]
  rw [whileM_run, ← hloop]
  simp [E, BODY, c', Env.set, Env.lookup, List.lookup]

/-- `Enumerator__sr_1.new(a, s)` は、`a` と `s` を覚えたオブジェクトを作る。 -/
theorem source_new {k : Nat} {a s : Int} {c : Ctx} {st : St} :
    newObj (table methods (k + 1)) "Enumerator__sr_1" [.int a, .int s] c st = (.ok (.obj "Enumerator__sr_1" (source a s)), st) := by
  refine newObj_of_body' (m := EnumeratorNewEndless.Enumerator__sr_1.«initialize») rfl rfl rfl ?_
  rw [EnumeratorNewEndless.Code.Enumerator__sr_1.«initialize_eq»]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- **`count_up(a, s, n)` の仕様**（`1 ≤ n ≤ 2^30`）: 終わりのない列から、等間隔に並んだ `n` 個の新しい配列 `[a, a + s, …, a + (n - 1) * s]` を返す。
出力は変えず、もとからあった配列やオブジェクトも変えない。前提は、並べる値が整数のモードに収まること、`n` が繰り返しの上限を超えないこと。 -/
theorem count_up_call (k n : Nat) (a s : Int) (c : Ctx) (st : St) (hn : 0 < n) (hfuel : n ≤ c.fuel)
    (hfit : ∀ i < n, Fits c.mode (a + i * s)) (hn30 : n ≤ 1073741824) :
    ∃ st' b, table methods (k + 7) "count_up" [.int a, .int s, .int n] c st = (.ok (.ref "Array" b), st') ∧
      arrGet st'.heap b = some ((List.range n).map fun i => .int (a + i * s)) ∧
      st'.out = st.out ∧ st'.env = st.env ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let E0 : Env := [("from", .int a), ("step", .int s), ("n", .int n)]
  obtain ⟨fs, hnew, hrecv, hmeth⟩ := newObj_enumr_obj (k := k + 5) (v := .obj "Enumerator__sr_1" (source a s)) (c := c)
    (st := { st with env := E0 }) methods_free
  let H : Heap := st.heap ++ [.fields fs]
  have hf : fieldsGet (H ++ [.arr []]) st.heap.length = some fs := by
    rw [fieldsGet_append (by simp [H])]; exact fieldsGet_append_self _ _
  have hpack := enumr_obj_untilW (k := k + 1) (W := (· = H.length)) (c := c) (methods_free _ (by decide)) (by simp [H]) hf hrecv hmeth
    (each_untilW (k := k + 3) (N := n - 1) (h := H ++ [.arr []]) (fun i hi => hfit i (by omega)) (by omega))
  obtain ⟨s1, hfirst, he1, ho1, hr1, hu1⟩ := enumr_first_untilW (k := k + 1) (n := n) ⟨rfl, rfl, rfl⟩
    (fieldsGet_append_self _ _) hmeth hn hpack { st with env := E0.set "numbers" (.ref "Enumerator" st.heap.length), heap := H } rfl
  refine ⟨_, H.length, table_call (m := EnumeratorNewEndless.«count_up») rfl rfl (v := .ref "Array" H.length) (st2 := s1) ?_, hr1, ho1, rfl, ?_⟩
  · show denote (table methods (k + 6)) EnumeratorNewEndless.«count_up».body c { st with env := E0 } = _
    rw [EnumeratorNewEndless.Code.«count_up_eq»]
    have hx : Env.lookup E0 "from" = .int a := rfl
    have hs : Env.lookup E0 "step" = .int s := rfl
    simp only [EnumeratorNewEndless.Code.«count_up», RubyM.bind_run, var_run, bindO_ok, assign_run, hx, hs, source_new]
    have hsym : symLit "each" c { st with env := E0 } = (.ok (.sym "each"), { st with env := E0 }) := rfl
    rw [hsym]
    simp only [bindO_ok, hnew]
    rw [← hfirst, show Env.lookup (E0.set "numbers" (.ref "Enumerator" st.heap.length)) "numbers" = .ref "Enumerator" st.heap.length by
      simp [Env.lookup_set_self], dispatch_ref _ _ (by decide) (by decide) (by decide)]
    rfl
  · exact ((HeapUpd.append _ _ _).trans (hu1.mono fun j (hj : H.length ≤ j) => by simp [H] at hj; omega))

end SpinelSem.Specs.EnumeratorNewEndless
