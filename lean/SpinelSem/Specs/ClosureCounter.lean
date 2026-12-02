import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ClosureCounter
import SpinelSem.ProcLemmas
import SpinelSem.HeapLemmas

/-!
# tests/programs/closure_counter.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ClosureCounter.Code.<メソッド名>`）と、
それが評価器と一致すること（`ClosureCounter.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ClosureCounter.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ClosureCounter

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/closure_counter.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ClosureCounter.program =
      { stdout := "22\n28\n41\n101\n28\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階8: Proc を使う Ruby のプログラムの定理

`tests/programs/closure_counter.rb`（カウンタを共有する2つの Proc を返す `make_counter` と、`&f` で受け取った Proc を
配列の要素ごとに呼ぶ `apply_each`）を Ruby のまま書き、仕様をここで証明する。流れは段階1〜7と同じで、翻訳した Lean のコード
（`FromRuby/ClosureCounter.lean` の `Code`）と、Proc の呼び出し（`table_proc_call`）について示す。

- `make_counter_run`: `make_counter(s)` は、中身 `s` のセル1つと、そのセルを参照する2つの Proc（`count = count + d` と
  `count`）と、それらを並べた配列をヒープに置く
- `inc_call` / `get_call`: 1つ目の Proc はセルの中身に `d` を足し、2つ目はセルの中身を返す
- `counter_shared`: **クロージャがカウンタを共有する**。`make_counter(s)` が返した `inc` を `ds` の順に呼んだ後、
  `get` は `s + ds.sum` を返す（2つの Proc が同じ変数を参照でとらえている）
- `apply_each_run`: `&f` で受け取った Proc を配列の要素ごとに呼ぶ `apply_each` の高階の仕様（不変条件 `J`）
- `apply_each_inc`: `apply_each(xs, &inc)` はカウンタに `xs` の和を足す
- `program_output`: closure_counter.rb 全体の出力（両モード）

docs/decisions/2026-11-30-proc.md
-/

/-- closure_counter.rb のメソッド表（トップレベルの `def` は、後に書いたものが先頭）。 -/
def ccMs : Methods := [ClosureCounter.«apply_each», ClosureCounter.«make_counter»]
/-- 1つ目の Proc の本体 `count = count + d`（`count` はとらえた変数）。 -/
def incBody : Expr := .cassign "count" (.binop .add (.cvar "count") (.var "d"))
/-- 2つ目の Proc の本体 `count`。 -/
def getBody : Expr := .cvar "count"
/-- 2つの Proc の環境: `count` は番地 `a` のセル。 -/
def cellEnv (a : Nat) : Env := [("count", .ref "%cell" a)]
/-- `make_counter` がヒープに足すもの（番地 `a` から）: セル、2つの Proc、それらの配列。 -/
def counterHeap (a : Nat) (s : Int) : Heap :=
  [.cell (.int s), .proc false ["d"] incBody (cellEnv a), .proc false [] getBody (cellEnv a),
   .arr [.ref "Proc" (a + 1), .ref "Proc" (a + 2)]]

/-- **`make_counter(s)`**: ヒープの末尾にセルと2つの Proc と配列を置き、配列を返す（ローカル変数は元に戻る）。 -/
theorem make_counter_run (k : Nat) (c : Ctx) (st : St) (s : Int) :
    table ccMs (k + 1) "make_counter" [.int s] c st =
      (.ok (.ref "Array" (st.heap.length + 3)), { st with heap := st.heap ++ counterHeap st.heap.length s }) := by
  have hb : denote (table ccMs k) ClosureCounter.«make_counter».body c { st with env := ["start"].zip [.int s] } =
      (.ok (.ref "Array" (st.heap.length + 3)),
        { st with env := [("count", .ref "%cell" st.heap.length), ("start", .int s)],
                  heap := st.heap ++ counterHeap st.heap.length s }) := by
    rw [ClosureCounter.Code.«make_counter_eq»]
    simp [ClosureCounter.Code.«make_counter», rubym, var_run, cassign, cassignO, procM, procLitO, ensureCells, ensureCell,
      procEnv, allocO, arrLit, Env.lookup, Env.set, List.lookup, counterHeap, cellEnv, incBody, getBody, selfKey, ctorKey]
  rw [table_call rfl rfl hb]

-- Proc を呼ぶ名前は、メソッド表にない（`rfl` で計算できる）
theorem cc_call_find : ccMs.find? procCallName = none := rfl
theorem cc_call_bt : blockTarget? ccMs procCallName = none := rfl
theorem cc_call_pt : procArgTarget? ccMs procCallName = none := rfl

/-- **`inc.call(d)`**: セルの中身 `v` に `d` を足して返す（足した結果が Integer の範囲に収まること）。 -/
theorem inc_call (k : Nat) (c : Ctx) (st : St) {p a : Nat} {v d : Int}
    (hp : st.heap[p]? = some (.proc false ["d"] incBody (cellEnv a)))
    (ha : st.heap[a]? = some (.cell (.int v))) (hfit : Fits c.mode (v + d)) :
    table ccMs (k + 1) procCallName [.ref "Proc" p, .int d] c st =
      (.ok (.int (v + d)), st.setHeap a (.cell (.int (v + d)))) := by
  have hb : denote (table ccMs k) incBody c { st with env := bindParams (cellEnv a) ["d"] (yieldArgs ["d"] [.int d] st.heap) } =
      (.ok (.int (v + d)), { st with env := bindParams (cellEnv a) ["d"] [.int d], heap := st.heap.set a (.cell (.int (v + d))) }) := by
    simp [incBody, denote, rubym, cvar_run, var_run, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, cellEnv, bindParams, yieldArgs, Env.set, Env.lookup, List.lookup,
      cellRead_cell ha, evalBinOp_add hfit, cassign, cassignO, St.setHeap]
  rw [table_proc_call cc_call_find cc_call_bt cc_call_pt hp hb]
  cases st; rfl

/-- **`get.call`**: セルの中身を返し、状態を変えない。 -/
theorem get_call (k : Nat) (c : Ctx) (st : St) {p a : Nat} {v : Value}
    (hp : st.heap[p]? = some (.proc false [] getBody (cellEnv a)))
    (ha : st.heap[a]? = some (.cell v)) :
    table ccMs (k + 1) procCallName [.ref "Proc" p] c st = (.ok v, st) := by
  have hb : denote (table ccMs k) getBody c { st with env := bindParams (cellEnv a) [] (yieldArgs [] [] st.heap) } =
      (.ok v, { st with env := cellEnv a }) := by
    simp [getBody, denote, cvar_run, cellEnv, bindParams, Env.lookup, List.lookup, cellRead_cell ha]
  rw [table_proc_call cc_call_find cc_call_bt cc_call_pt hp hb]

/-- `p.call(d)` を `ds` の順に呼ぶ Lean のコード（Ruby の `ds.each { |d| p.call(d) }` にあたる）。 -/
def callEach (call : Callee) (p : Value) : List Int → RubyM Unit
  | [] => pure ()
  | d :: ds => do let _ ← dispatch call p "call" [.int d]; callEach call p ds

/-- ヒープの中身が違えば番地も違う。 -/
theorem heap_ne_of {h : Heap} {p a : Nat} {o1 o2 : HeapObj} (hp : h[p]? = some o1) (ha : h[a]? = some o2)
    (hne : o1 ≠ o2) : p ≠ a := by
  rintro rfl; rw [hp] at ha; exact hne (Option.some.inj ha)

/-- `inc.call(d)` を `ds` の順に呼ぶと、セルの中身は `v + ds.sum` になり、ほかの番地は変わらない。 -/
theorem callEach_inc (k : Nat) (c : Ctx) {p a : Nat} :
    ∀ (ds : List Int) (st : St) (v : Int),
      st.heap[p]? = some (.proc false ["d"] incBody (cellEnv a)) → st.heap[a]? = some (.cell (.int v)) →
      (∀ i, i ≤ ds.length → Fits c.mode (v + (ds.take i).sum)) →
      ∃ st', callEach (table ccMs (k + 1)) (.ref "Proc" p) ds c st = (.ok (), st') ∧
        st'.heap[p]? = some (.proc false ["d"] incBody (cellEnv a)) ∧ st'.heap[a]? = some (.cell (.int (v + ds.sum))) ∧
        st'.heap.length = st.heap.length ∧ (∀ q, q ≠ a → st'.heap[q]? = st.heap[q]?) ∧
        st'.env = st.env ∧ st'.out = st.out
  | [], st, v, hp, ha, _ => ⟨st, rfl, hp, by simpa using ha, rfl, fun _ _ => rfl, rfl, rfl⟩
  | d :: ds, st, v, hp, ha, hfit => by
    have hf1 : Fits c.mode (v + d) := by simpa using hfit 1 (by simp)
    have hpa : p ≠ a := heap_ne_of hp ha (by simp)
    have hal : a < st.heap.length := by
      rcases Nat.lt_or_ge a st.heap.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ha; cases ha
    have hp' : (st.setHeap a (.cell (.int (v + d)))).heap[p]? = some (.proc false ["d"] incBody (cellEnv a)) := by
      simp [St.setHeap, List.getElem?_set, Ne.symm hpa, hp]
    have ha' : (st.setHeap a (.cell (.int (v + d)))).heap[a]? = some (.cell (.int (v + d))) := by
      simp [St.setHeap, List.getElem?_set, hal]
    have hfit' : ∀ i, i ≤ ds.length → Fits c.mode (v + d + (ds.take i).sum) := by
      intro i hi
      have := hfit (i + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.sum_cons, Int.add_assoc] using this
    obtain ⟨st', h1, h2, h3, h4, h5, h6, h7⟩ := callEach_inc k c ds _ _ hp' ha' hfit'
    refine ⟨st', ?_, h2, by simpa [Int.add_assoc] using h3, by simpa [St.setHeap] using h4, fun q hq => ?_, h6, h7⟩
    · simp only [callEach, RubyM.bind_run, dispatch_proc, inc_call k c st hp ha hf1, bindO_ok]
      exact h1
    · rw [h5 q hq]; simp [St.setHeap, List.getElem?_set, Ne.symm hq]

/-- **クロージャがカウンタを共有する**: `pair = make_counter(s); inc = pair[0]; get = pair[1]` の後、`inc.call(d)` を
`ds` の順に呼ぶと、`get.call` は `s + ds.sum` を返す。途中の和が Integer の範囲に収まること。 -/
theorem counter_shared (k : Nat) (c : Ctx) (st : St) (s : Int) (ds : List Int)
    (hfit : ∀ i, i ≤ ds.length → Fits c.mode (s + (ds.take i).sum)) :
    ∃ st', (do
      let pair ← table ccMs (k + 1) "make_counter" [.int s]
      let inc ← dispatch (table ccMs (k + 1)) pair "[]" [.int 0]
      let get ← dispatch (table ccMs (k + 1)) pair "[]" [.int 1]
      callEach (table ccMs (k + 1)) inc ds
      dispatch (table ccMs (k + 1)) get "call" [] : RubyM Value) c st = (.ok (.int (s + ds.sum)), st') ∧
      st'.env = st.env ∧ st'.out = st.out := by
  have hidx : ∀ i (o : HeapObj), (counterHeap st.heap.length s)[i]? = some o →
      (st.heap ++ counterHeap st.heap.length s)[st.heap.length + i]? = some o := by
    intro i o h; simpa [List.getElem?_append_right] using h
  have hp : (st.heap ++ counterHeap st.heap.length s)[st.heap.length + 1]? =
      some (.proc false ["d"] incBody (cellEnv st.heap.length)) := hidx 1 _ rfl
  have ha : (st.heap ++ counterHeap st.heap.length s)[st.heap.length]? = some (.cell (.int s)) := by
    simpa using hidx 0 _ rfl
  have hg : (st.heap ++ counterHeap st.heap.length s)[st.heap.length + 2]? =
      some (.proc false [] getBody (cellEnv st.heap.length)) := hidx 2 _ rfl
  have harr : arrGet (st.heap ++ counterHeap st.heap.length s) (st.heap.length + 3) =
      some [.ref "Proc" (st.heap.length + 1), .ref "Proc" (st.heap.length + 2)] := by
    simp [arrGet, hidx 3 _ rfl]
  obtain ⟨st', h1, h2, h3, _, h5, h6, h7⟩ :=
    callEach_inc k c ds { st with heap := st.heap ++ counterHeap st.heap.length s } s hp ha hfit
  have hg' : st'.heap[st.heap.length + 2]? = some (.proc false [] getBody (cellEnv st.heap.length)) := by
    rw [h5 _ (by omega)]; exact hg
  refine ⟨st', ?_, h6, h7⟩
  have hi0 : ∀ x y : Value, arrIndex [x, y] 0 = x := by intro x y; simp [arrIndex, normIndex]
  have hi1 : ∀ x y : Value, arrIndex [x, y] 1 = y := by intro x y; simp [arrIndex, normIndex]
  have hst1 : ({ st with heap := st.heap ++ counterHeap st.heap.length s } : St).heap = st.heap ++ counterHeap st.heap.length s := rfl
  simp only [RubyM.bind_run, make_counter_run, bindO_ok, dispatch_array, arr_index_run hst1 harr, hi0, hi1]
  rw [h1, bindO_ok]
  rw [dispatch_proc]; exact get_call k c st' hg' h3

/-- `apply_each` の中のローカル変数（`i` 回目）。 -/
def aeEnv (p b i : Nat) : Env := [("i", .int i), ("f", .ref "Proc" p), ("xs", .ref "Array" b)]

/-- **`apply_each(xs, &f)`**（高階の仕様）: `f` が Proc `p` で、`i` 回目の `f.call(xs[i])` が成功して不変条件 `J i` を
`J (i + 1)` に進めるなら、`apply_each` は `xs.size` を返して `J xs.size` で終わる。`J` はヒープと出力だけによる性質で、
配列 `xs` を保つこと。繰り返しの上限は `xs.size` より大きく、`xs.size` は Integer の範囲に収まること。 -/
theorem apply_each_run (k : Nat) (c : Ctx) (st : St) (p b : Nat) (xs : List Value)
    (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length)
    (J : Nat → St → Prop) (hJ : ∀ i s s', J i s → s'.heap = s.heap → s'.out = s.out → J i s')
    (hJarr : ∀ i s, J i s → arrGet s.heap b = some xs) (h0 : J 0 st)
    (hstep : ∀ i (hi : i < xs.length) s, J i s →
      ∃ v s', table ccMs k procCallName [.ref "Proc" p, xs[i]] c s = (.ok v, s') ∧ s'.env = s.env ∧ J (i + 1) s') :
    ∃ s', table ccMs (k + 1) (procArgName "apply_each") [.ref "Proc" p, .ref "Array" b] c st =
      (.ok (.int xs.length), s') ∧ s'.env = st.env ∧ J xs.length s' := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i < xs.length → Fits c.mode ((i : Int) + 1) := fun i hi => by
    have := fits_nat_le hm (x := i + 1) (by omega)
    simpa using this
  let n := xs.length
  let P : St → Prop := fun s => ∃ i, i ≤ n ∧ s.env = aeEnv p b i ∧ J i s
  let Q : St → Prop := fun s => s.env = aeEnv p b n ∧ J n s
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int m => (n - m).toNat
    | _ => 0
  have hW := whileM_of_inv (c := c) (cond := do binop .lt (← var "i") (← dispatch (table ccMs k) (← var "xs") "size" []))
    (body := do
      let _ ← dispatch (table ccMs k) (← var "f") "call" [← dispatch (table ccMs k) (← var "xs") "[]" [← var "i"]]
      assign "i" (← binop .add (← var "i") (← lit 1)))
    P Q μ ?step (s := { st with env := aeEnv p b 0 }) ⟨0, by omega, rfl, hJ 0 st _ h0 rfl rfl⟩ ?μ0
  case μ0 => simp [μ, aeEnv, Env.lookup_cons]; omega
  case step =>
    rintro s ⟨i, hi, hse, hJi⟩
    have hli : s.env.lookup "i" = .int i := by simp [hse, aeEnv, Env.lookup_cons]
    have hlx : s.env.lookup "xs" = .ref "Array" b := by simp [hse, aeEnv, Env.lookup_cons]
    have hlf : s.env.lookup "f" = .ref "Proc" p := by simp [hse, aeEnv, Env.lookup_cons]
    have harr := hJarr i s hJi
    refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
    · simp [rubym, var_run, hli, hlx, dispatch_array, arr_size_run rfl harr, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_lt, n]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < n := by exact_mod_cast hc
      obtain ⟨v, s', hcall, hse', hJ'⟩ := hstep i hlt s hJi
      refine ⟨.int ((i : Int) + 1), { s' with env := aeEnv p b (i + 1) }, ?_, ⟨i + 1, hlt, rfl, hJ _ _ _ hJ' rfl rfl⟩, ?_⟩
      · simp only [RubyM.bind_run, var_run, hlf, hlx, hli, bindO_ok, dispatch_array, arr_index_run rfl harr,
          arrIndex_of_lt xs hlt, dispatch_proc, hcall, lit_run hc1, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, hse', evalBinOp_add (hfit i hlt), liftE_ok,
          assign_run]
        simp [hse, aeEnv, Env.set]
      · simp [μ, hse, aeEnv, Env.lookup_cons]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      have hi' : i = n := by omega
      subst hi'
      exact ⟨hse, hJi⟩
  obtain ⟨_, sW, hw, rfl, hQe, hQJ⟩ := hW
  have hb : denote (table ccMs k) ClosureCounter.«apply_each».body c
      { st with env := ("f", .ref "Proc" p) :: ["xs"].zip [.ref "Array" b] } = (.ok (.int n), sW) := by
    rw [ClosureCounter.Code.«apply_each_eq»]
    have he0 : Env.set (("f", Value.ref "Proc" p) :: ["xs"].zip [Value.ref "Array" b]) "i" (.int 0) = aeEnv p b 0 := by
      simp [aeEnv, Env.set]
    simp only [ClosureCounter.Code.«apply_each», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0]
    rw [hw]
    simp [rubym, var_run, hQe, aeEnv, Env.lookup_cons, dispatch_array, arr_size_run rfl (hJarr n sW hQJ), n]
  exact ⟨_, table_procArg_call rfl rfl rfl rfl rfl rfl rfl hb, rfl, hJ _ _ _ hQJ rfl rfl⟩

/-- **`apply_each(xs, &inc)`**: `make_counter` の `inc` を渡すと、カウンタに `xs` の和を足す。 -/
theorem apply_each_inc (k : Nat) (c : Ctx) (st : St) {p a b : Nat} {v : Int} (xs : List Int)
    (hp : st.heap[p]? = some (.proc false ["d"] incBody (cellEnv a))) (ha : st.heap[a]? = some (.cell (.int v)))
    (hb : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (v + (xs.take i).sum)) :
    ∃ s', table ccMs (k + 2) (procArgName "apply_each") [.ref "Proc" p, .ref "Array" b] c st =
      (.ok (.int xs.length), s') ∧ s'.env = st.env ∧ s'.heap[a]? = some (.cell (.int (v + xs.sum))) ∧
      s'.heap[p]? = some (.proc false ["d"] incBody (cellEnv a)) ∧ s'.out = st.out := by
  let J : Nat → St → Prop := fun i s =>
    arrGet s.heap b = some (ints xs) ∧ s.heap[p]? = some (.proc false ["d"] incBody (cellEnv a)) ∧
      s.heap[a]? = some (.cell (.int (v + (xs.take i).sum))) ∧ s.out = st.out
  have hJ : ∀ i s s', J i s → s'.heap = s.heap → s'.out = s.out → J i s' := by
    rintro i s s' ⟨h1, h2, h3, h4⟩ hh ho
    exact ⟨hh ▸ h1, hh ▸ h2, hh ▸ h3, ho ▸ h4⟩
  obtain ⟨s', h1, h2, ⟨_, h3, h4, h5⟩⟩ := apply_each_run (k + 1) c st p b (ints xs) (by simpa using hfuel)
    (by simpa using hm) J hJ (fun _ _ h => h.1) ⟨hb, hp, by simpa using ha, rfl⟩ (by
      rintro i hi s ⟨hs1, hs2, hs3, hs4⟩
      have hi' : i < xs.length := by simpa using hi
      have hxi : (ints xs)[i] = .int xs[i] := by simp [ints]
      have hsum : (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
        rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi']; simp
      have hf : Fits c.mode (v + (xs.take i).sum + xs[i]) := by
        have := hfit (i + 1) (by omega); rwa [hsum, ← Int.add_assoc] at this
      have hpa : p ≠ a := heap_ne_of hs2 hs3 (by simp)
      have hab : a ≠ b := by
        intro hab; subst hab
        simp [arrGet, hs3] at hs1
      have hal : a < s.heap.length := by
        rcases Nat.lt_or_ge a s.heap.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hs3; cases hs3
      refine ⟨_, s.setHeap a (.cell (.int (v + (xs.take i).sum + xs[i]))), by rw [hxi]; exact inc_call k c s hs2 hs3 hf,
        ?_, ?_, ?_, ?_, hs4⟩
      · rfl
      · simp only [St.setHeap_heap]; rw [arrGet_set_ne hab]; exact hs1
      · simp [List.getElem?_set, Ne.symm hpa, hs2]
      · simp [List.getElem?_set, hal, hsum, Int.add_assoc])
  refine ⟨s', by simpa using h1, h2, by simpa using h4, h3, h5⟩

end SpinelSem.Specs.ClosureCounter
