import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MapMutating
import SpinelSem.MapMutLemmas

/-!
# tests/programs/map_mutating.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MapMutating.Code.<メソッド名>`）と、
それが評価器と一致すること（`MapMutating.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MapMutating.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MapMutating

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/map_mutating.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MapMutating.program =
      { stdout := "[10, 20, 30]\n[1, 2]\n[]\n[3, 2, 1, 0]\n[0]\n[0, 5]\n[4, 5]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階107: 元の配列を書き換えるブロックを渡す `map`

`map_pop_half(xs)` のブロック `{ |x| xs.pop; x * 10 }` は、`map` が読んでいる配列そのものの末尾を取り除く。`map` は毎回いまの長さを
読み直すので、`i` 番目を読む前の配列は前から `n - i` 個（`n` ははじめの長さ）で、`i < n - i` のあいだだけ続く。
一般の仕様 `map_arr_valsD` に、不変条件「値の列は前から `i` 個の 10 倍で、配列は前から `n - i` 個」を渡す。
-/

/-- map_mutating.rb のメソッド表。 -/
def mmMs : Methods := [MapMutating.«map_pop_half», MapMutating.«countdown», MapMutating.«scaled_pop_half»]

/-- `map_pop_half` のブロックの本体。 -/
def popTenBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "xs") "pop" []
  binop .mul (← var "x") (← lit 10)

/-- `map_pop_half` のブロック `{ |x| xs.pop; x * 10 }` の1回: 変数 `xs` の配列（空でない）の末尾を取り除き、受けた整数の 10 倍を返す。
ブロックの中の変数 `x` は戻す（ブロックは呼び出し元の変数をそのまま使う）。 -/
theorem pop_ten_step (call : Callee) (c : Ctx) {s : St} {pa : Nat} {ys : List Value} {v : Value} {n : Int}
    (hE : s.env = [("xs", .ref "Array" pa)]) (ha : arrGet s.heap pa = some (ys ++ [v])) (hfit : Fits c.mode (n * 10)) :
    (blockM ["x"] ["x"] (popTenBody call)).run [.int n] c s =
      (.ok (.int (n * 10)), { s with heap := s.heap.set pa (.arr ys) }) := by
  have hc : Fits c.mode 10 := fits_of_le (by decide) (by decide)
  simp [popTenBody, blockM, Block.run, blockO, bindParams, hE, Env.set, List.lookup, RubyM.bind_run, var_run, bindO_ok,
    Env.lookup, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, handleO, excO,
    lit_run hc, binop_run, evalBinOp_mul hfit, liftE, restoreVars, St.setHeap]

/-- **`map_pop_half` の仕様**: 整数の配列 `xs`（長さ `n`、番地 `pa`）について、`map_pop_half(xs)`（`xs.map { |x| xs.pop; x * 10 }`）は、
前から `(n + 1) / 2` 個（半分の切り上げ）を 10 倍にした列の新しい配列を返し、元の配列には前から `n / 2` 個（半分の切り捨て）が残る。
出力は変えない。前提は、10 倍が整数のモードに収まることと、要素の数が繰り返しの上限より小さいこと。 -/
theorem map_pop_half_call (k pa : Nat) (ns : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (ns.map .int)) (hfit : ∀ x ∈ ns, Fits c.mode (x * 10))
    (hfuel : ns.length < c.fuel) :
    ∃ st', table mmMs (k + 1) "map_pop_half" [.ref "Array" pa] c st =
      (.ok (.ref "Array" st.heap.length), st') ∧ st'.out = st.out ∧
      arrGet st'.heap st.heap.length = some ((ns.take ((ns.length + 1) / 2)).map (fun x => .int (x * 10))) ∧
      arrGet st'.heap pa = some ((ns.take (ns.length / 2)).map .int) := by
  have hpa : pa < st.heap.length := arrGet_lt ha
  let n := ns.length
  have hb : ∃ S2, denote (table mmMs k) MapMutating.«map_pop_half».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" st.heap.length), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap st.heap.length = some ((ns.take ((n + 1) / 2)).map (fun x => .int (x * 10))) ∧
      arrGet S2.heap pa = some ((ns.take (n / 2)).map .int) := by
    rw [MapMutating.Code.«map_pop_half_eq»]
    simp only [MapMutating.Code.«map_pop_half», RubyM.bind_run, var_run, bindO_ok]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, show ("xs" == "xs") = true from rfl]
    rw [sendBlock_array]
    let I : List Value → St → Prop := fun vs s => s.env = [("xs", .ref "Array" pa)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ s.heap.length = st.heap.length ∧
      vs = (ns.take vs.length).map (fun x => .int (x * 10)) ∧ arrGet s.heap pa = some ((ns.take (n - vs.length)).map .int)
    obtain ⟨vs, s', hrun, hlen, hd, hE, ho, hfr, hhl, hvs, ha'⟩ := map_arr_valsD (mode := c.mode)
      (blk := fun ws s => (blockM ["x"] ["x"] (popTenBody (table mmMs k))).run ws c s) (b := pa) (N := (n + 1) / 2)
      (bound := c.fuel) (st := { st with env := [("xs", .ref "Array" pa)] }) I
      (by
        intro vs s ⟨hE, ho, hfr, hhl, hvs, has⟩
        rw [arrAt_of_arrGet has]
        by_cases hlt : vs.length < n - vs.length
        · refine .inr ⟨by omega, fun v hv => ?_⟩
          have hl1 : vs.length < ns.length := by simp only [n] at hlt; omega
          simp [hlt, List.getElem?_map, List.getElem?_eq_getElem hl1] at hv
          subst hv
          obtain ⟨m, hm⟩ : ∃ m, n - vs.length = m + 1 := ⟨n - vs.length - 1, by omega⟩
          have hml : m < ns.length := by simp only [n] at hm; omega
          have hsplit : (ns.take (n - vs.length)).map Value.int = (ns.take m).map Value.int ++ [.int ns[m]] := by
            rw [hm, List.take_add_one, List.getElem?_eq_getElem hml, List.map_append]; rfl
          rw [hsplit] at has
          refine ⟨_, _, pop_ten_step (table mmMs k) c hE has (hfit _ (List.getElem_mem hl1)), ?_⟩
          refine ⟨hE, ho, hfr, by simp [hhl], ?_, ?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil]
            rw [List.take_add_one, List.getElem?_eq_getElem hl1]
            simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
            rw [← hvs]
          · simp only [List.length_append, List.length_cons, List.length_nil]
            rw [arrGet_set_self (arrGet_lt has), show n - (vs.length + 1) = m by omega]
        · refine .inl ?_
          simp [List.getElem?_take]; omega)
      (by simp only [n]; omega)
      ⟨rfl, rfl, rfl, rfl, by simp, by simpa [n] using ha⟩
    rw [arrAt_of_arrGet ha'] at hd
    have hlv : vs.length = (n + 1) / 2 := by
      simp [List.getElem?_take] at hd
      simp only [n] at hlen hd ⊢; omega
    rw [hhl] at hrun
    refine ⟨_, hrun, ho, ?_, ?_⟩
    · show arrGet (s'.heap ++ [.arr vs]) st.heap.length = _
      rw [← hhl, arrGet_append_self, hvs, hlv]
    · show arrGet (s'.heap ++ [.arr vs]) pa = _
      rw [arrGet_append_list ha', hlv]
      congr 3; simp only [n]; omega
  obtain ⟨S2, hb, ho, hag, hpa'⟩ := hb
  exact ⟨_, table_call (m := MapMutating.«map_pop_half») rfl rfl hb, ho, hag, hpa'⟩

/-!
`countdown(k)` のブロック `{ |x| xs << x - 1 if x > 0; x }` は、読んでいる配列の末尾に足していく。`[k]` から始めると、`i` 番目を読む前の
配列は `k, k - 1, ..., k - i`（`i ≤ k` のとき）で、`k + 1` 個読んだところで次がなくなる。
-/

/-- `countdown` のブロックの本体。 -/
def countBody (call : Callee) : RubyM Value := do
  let _ ← if (← binop .gt (← var "x") (← lit 0)).truthy then (do
      dispatch call (← var "xs") "<<" [← binop .sub (← var "x") (← lit 1)]
    ) else (do
      pure .nil
    )
  var "x"

/-- `countdown` のブロックの1回: 受けた整数 `n` が正なら、変数 `xs` の配列の末尾に `n - 1` を足す。`n` を返す。 -/
theorem count_step (call : Callee) (c : Ctx) {s : St} {pa : Nat} {ys : List Value} {n K : Int}
    (hE : s.env = [("xs", .ref "Array" pa), ("k", .int K)]) (ha : arrGet s.heap pa = some ys) (hfit : Fits c.mode (n - 1)) :
    (blockM ["x"] ["x"] (countBody call)).run [.int n] c s =
      (.ok (.int n), if 0 < n then { s with heap := s.heap.set pa (.arr (ys ++ [.int (n - 1)])) } else s) := by
  have h0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have h1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  by_cases hn : 0 < n
  · simp [countBody, blockM, Block.run, blockO, bindParams, hE, Env.set, List.lookup, RubyM.bind_run, var_run, bindO_ok,
      Env.lookup, dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, handleO, excO,
      lit_run h0, lit_run h1, binop_run, evalBinOp_gt, evalBinOp_sub hfit, liftE, restoreVars, St.setHeap, Value.truthy, hn]
  · simp [countBody, blockM, Block.run, blockO, bindParams, hE, Env.set, List.lookup, RubyM.bind_run, var_run, bindO_ok,
      Env.lookup, handleO, excO, lit_run h0, binop_run, evalBinOp_gt, liftE, restoreVars, Value.truthy, hn]
    cases s; simp only at hE; rw [hE]

/-- `countdown(k)` の値の列 `k, k - 1, ..., k - (i - 1)`。 -/
def downFrom (K : Nat) (i : Nat) : List Value := (List.range i).map (fun j : Nat => .int ((K : Int) - (j : Int)))

theorem downFrom_getElem? (K m i : Nat) : (downFrom K m)[i]? = if i < m then some (.int ((K : Int) - (i : Int))) else none := by
  by_cases h : i < m <;> simp [downFrom, h]

theorem downFrom_succ (K m : Nat) : downFrom K (m + 1) = downFrom K m ++ [.int ((K : Int) - (m : Int))] := by
  simp [downFrom, List.range_succ]

/-- **`countdown` の仕様**: `k ≥ 0` について、`countdown(k)`（`xs = [k]; xs.map { |x| xs << x - 1 if x > 0; x }`）は
`[k, k - 1, ..., 0]` の新しい配列を返し、`xs` の配列も同じ中身になる（`map` は伸びた配列を最後まで読む）。出力は変えない。
前提は、`k` が整数のモードに収まることと、`k + 1` が繰り返しの上限より小さいこと。 -/
theorem countdown_call (k : Nat) (K : Nat) (c : Ctx) (st : St) (hK : Fits c.mode K) (hfuel : K + 1 < c.fuel) :
    ∃ st', table mmMs (k + 1) "countdown" [.int K] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (downFrom K (K + 1)) ∧
      arrGet st'.heap st.heap.length = some (downFrom K (K + 1)) := by
  have hb : ∃ S2, denote (table mmMs k) MapMutating.«countdown».body c { st with env := ["k"].zip [Value.int K] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (downFrom K (K + 1)) ∧
      arrGet S2.heap st.heap.length = some (downFrom K (K + 1)) := by
    rw [MapMutating.Code.«countdown_eq»]
    simp only [MapMutating.Code.«countdown», RubyM.bind_run, var_run, bindO_ok, assign_run, arrLit, allocO]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup, Env.set, List.filter, show ("k" == "k") = true from rfl,
      show ("k" != "xs") = true from rfl, show ("xs" == "xs") = true from rfl]
    rw [sendBlock_array]
    let L := st.heap.length
    let E1 : Env := [("xs", .ref "Array" L), ("k", .int K)]
    let I : List Value → St → Prop := fun vs s => s.env = E1 ∧ s.out = st.out ∧ s.frames = st.frames ∧
      s.heap.length = L + 1 ∧ vs = downFrom K vs.length ∧ arrGet s.heap L = some (downFrom K (min (vs.length + 1) (K + 1)))
    obtain ⟨vs, s', hrun, hlen, hd, hE, ho, hfr, hhl, hvs, ha'⟩ := map_arr_valsD (mode := c.mode)
      (blk := fun ws s => (blockM ["x"] ["x"] (countBody (table mmMs k))).run ws c s) (b := L) (N := K + 1)
      (bound := c.fuel) (st := ⟨E1, st.out, st.heap ++ [.arr [.int K]], st.frames⟩) I
      (by
        intro vs s ⟨hE, ho, hfr, hhl, hvs, has⟩
        rw [arrAt_of_arrGet has, downFrom_getElem?]
        by_cases hle : vs.length ≤ K
        · have hlt : vs.length < min (vs.length + 1) (K + 1) := by omega
          refine .inr ⟨by omega, fun v hv => ?_⟩
          simp only [hlt, ↓reduceIte] at hv
          obtain rfl := Option.some.inj hv
          have hfit : Fits c.mode ((K : Int) - (vs.length : Int) - 1) := by
            rcases hK with h | ⟨_, h2⟩
            · exact .inl h
            · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
          refine ⟨_, _, count_step (table mmMs k) c hE has hfit, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · split <;> simp [hE]
          · split <;> simp [ho]
          · split <;> simp [hfr]
          · split <;> simp [hhl]
          · rw [List.length_append, List.length_singleton, downFrom_succ, ← hvs]
          · simp only [List.length_append, List.length_singleton]
            by_cases hp : (0 : Int) < (K : Int) - (vs.length : Int)
            · simp only [hp, ↓reduceIte]
              rw [arrGet_set_self (arrGet_lt has), show min (vs.length + 1) (K + 1) = vs.length + 1 by omega,
                show min (vs.length + 1 + 1) (K + 1) = vs.length + 1 + 1 by omega, downFrom_succ K (vs.length + 1)]
              congr 4; omega
            · simp only [hp, ↓reduceIte]
              rw [has]; congr 2; omega
        · refine .inl ?_
          have : ¬ vs.length < min (vs.length + 1) (K + 1) := by omega
          simp only [this, ↓reduceIte])
      (by omega)
      ⟨rfl, rfl, rfl, by simp [L], rfl, by simp [L, downFrom, arrGet]⟩
    rw [arrAt_of_arrGet ha', downFrom_getElem?] at hd
    have hlv : vs.length = K + 1 := by
      by_cases h : vs.length < min (vs.length + 1) (K + 1)
      · simp only [h, ↓reduceIte] at hd; cases hd
      · omega
    rw [hhl] at hrun
    refine ⟨_, hrun, ho, ?_, ?_⟩
    · show arrGet (s'.heap ++ [.arr vs]) (L + 1) = _
      rw [← hhl, arrGet_append_self, hvs, hlv]
    · show arrGet (s'.heap ++ [.arr vs]) L = _
      rw [arrGet_append_list ha', hlv]
      congr 2; omega
  obtain ⟨S2, hb, ho, h1, h2⟩ := hb
  exact ⟨_, table_call (m := MapMutating.«countdown») rfl rfl hb, ho, h1, h2⟩

/-!
`scaled_pop_half(xs)` は `xs.map.with_index { |x, i| xs.pop; x * i }`。ブロックなしの `map` が作る Enumerator の `with_index` も、
毎回いまの配列を読み直す（`arr_map_with_index0D`）。
-/

theorem mmMs_free : EnumrFree mmMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem mmMs_nodef (f : String) (hf : f ∈ ["Array#map", "Enumerator#with_index&"]) : NoDef mmMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `scaled_pop_half` のブロックの本体。 -/
def popScaleBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "xs") "pop" []
  binop .mul (← var "x") (← var "i")

/-- `scaled_pop_half` のブロック `{ |x, i| xs.pop; x * i }` の1回: 呼び出し元の変数 `xs` の配列（空でない）の末尾を取り除き、
`n * i` を返す。呼び出し元の変数は変えない。 -/
theorem pop_scale_step (call : Callee) (c : Ctx) {s : St} {F : List Env} {pa : Nat} {ys : List Value} {v : Value} {n : Int}
    {i : Nat} (hF : s.frames = [("xs", .ref "Array" pa)] :: F) (ha : arrGet s.heap pa = some (ys ++ [v]))
    (hfit : Fits c.mode (n * i)) :
    yieldBlkO ["x", "i"] ["x", "i"] (popScaleBody call c) [.int n, .int i] s =
      (.ok (.int (n * i)), { s with heap := s.heap.set pa (.arr ys) }) := by
  rw [yieldBlkO_cons hF]
  simp [popScaleBody, bindParams, yieldArgs, Env.set, List.lookup, RubyM.bind_run, var_run, bindO_ok, Env.lookup,
    dispatch, dispatchO, enumFallback, builtinEnumPlainNames, arraySendO, ha, handleO, excO, retToO, binop_run,
    evalBinOp_mul hfit, liftE, restoreVars, St.setHeap, List.filter]
  cases s; simp only at hF; rw [hF]

/-- **`scaled_pop_half` の仕様**: 整数の配列 `xs`（長さ `n`、番地 `pa`）について、`scaled_pop_half(xs)` は、前から
`(n + 1) / 2` 個（半分の切り上げ）の `xs[i] * i` を並べた新しい配列を返し、元の配列には前から `n / 2` 個が残る。出力は変えない。
前提は、`xs[i] * i` が整数のモードに収まること、要素の数が繰り返しの上限より小さく、Spinel のモードでは `2^63 - 1` より小さいこと。 -/
theorem scaled_pop_half_call (k pa : Nat) (ns : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (ns.map .int)) (hfit : ∀ i (hi : i < ns.length), Fits c.mode (ns[i] * i))
    (hfuel : ns.length < c.fuel) (hmode : c.mode = .cruby ∨ ns.length < 9223372036854775807) :
    ∃ q st', table mmMs (k + 7) "scaled_pop_half" [.ref "Array" pa] c st = (.ok (.ref "Array" q), st') ∧
      st'.out = st.out ∧
      arrGet st'.heap q = some ((List.range ((ns.length + 1) / 2)).map (fun i => .int (ns.getD i 0 * i))) ∧
      arrGet st'.heap pa = some ((ns.take (ns.length / 2)).map .int) := by
  let n := ns.length
  let g : Nat → Value := fun i => .int (ns.getD i 0 * i)
  let T := table mmMs (k + 6)
  let E1 : Env := [("xs", Value.ref "Array" pa)]
  have hpa : pa < st.heap.length := arrGet_lt ha
  obtain ⟨fs1, hmap, hE1⟩ := arr_map_enumr (ms := mmMs) (k := k + 4) (b := pa) (c := c)
    (st := { env := E1, out := st.out, heap := st.heap, frames := st.frames }) mmMs_free (mmMs_nodef _ (by simp))
  let H1 : Heap := st.heap ++ [.fields fs1]
  obtain ⟨g1, hg1, hr1, hm1, -⟩ := hE1
  have ha1 : arrGet H1 pa = some (ns.map .int) := arrGet_append_list ha _
  let S1 : St := { env := E1, out := st.out, heap := H1, frames := st.frames }
  let Y : Blk := yieldBlkO ["x", "i"] ["x", "i"] (popScaleBody T c)
  let J : List Value → St → Prop := fun vs s => s.frames = E1 :: st.frames ∧ s.out = st.out ∧
    vs = (List.range vs.length).map g ∧ arrGet s.heap pa = some ((ns.take (n - vs.length)).map .int)
  obtain ⟨vs, sF, hrun, hlen, hd, -, -, hJF, hoF, hvs, haF⟩ := arr_map_with_index0D (k := k + 1)
    (c := c) (W := fun j => j = pa) (h := H1) (N := (n + 1) / 2)
    mmMs_free (mmMs_nodef _ (by simp)) (by simp; omega) hg1 hr1 hm1 (by simp only [n]; omega)
    (by rcases hmode with h | h; exact .inl h; exact .inr (by simp only [n]; omega))
    Y { S1 with frames := E1 :: st.frames } J (HeapUpd.refl _ _) (fun _ _ _ h => h)
    (fun _ _ t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, arrGet_append_list h4 t⟩) ⟨rfl, rfl, rfl, by simpa [n] using ha1⟩ (by
      intro vs s ⟨hF, ho, hvs, has⟩ _
      rw [arrAt_of_arrGet has]
      by_cases hlt : vs.length < n - vs.length
      · refine .inr ⟨by omega, fun v hv => ?_⟩
        have hl1 : vs.length < ns.length := by simp only [n] at hlt; omega
        simp [hlt, List.getElem?_map, List.getElem?_eq_getElem hl1] at hv
        subst hv
        obtain ⟨m, hm⟩ : ∃ m, n - vs.length = m + 1 := ⟨n - vs.length - 1, by omega⟩
        have hml : m < ns.length := by simp only [n] at hm; omega
        have hsplit : (ns.take (n - vs.length)).map Value.int = (ns.take m).map Value.int ++ [.int ns[m]] := by
          rw [hm, List.take_add_one, List.getElem?_eq_getElem hml, List.map_append]; rfl
        rw [hsplit] at has
        refine ⟨_, _, pop_scale_step T c hF has (hfit _ hl1), rfl, HeapUpd.set (W := fun j => j = pa) (q := pa) rfl _,
          hF, ho, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_cons,
            List.map_nil]
          rw [← hvs]; simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1]
        · simp only [List.length_append, List.length_singleton]
          rw [arrGet_set_self (arrGet_lt has), show n - (vs.length + 1) = m by omega]
      · refine .inl ?_
        simp [List.getElem?_take]; omega)
  have hcb := callBlockO_ok (st := S1) hrun hJF
  rw [arrAt_of_arrGet haF] at hd
  have hlv : vs.length = (n + 1) / 2 := by
    simp [List.getElem?_take] at hd
    simp only [n] at hlen hd ⊢; omega
  have hb : denote T MapMutating.«scaled_pop_half».body c { st with env := ["xs"].zip [Value.ref "Array" pa] } =
      (.ok (.ref "Array" sF.heap.length),
        { env := E1, out := sF.out, heap := sF.heap ++ [.arr vs], frames := st.frames }) := by
    rw [MapMutating.Code.«scaled_pop_half_eq»]
    have hz : (["xs"].zip [Value.ref "Array" pa]) = E1 := rfl
    have hx1 : Env.lookup E1 "xs" = Value.ref "Array" pa := rfl
    simp only [MapMutating.Code.«scaled_pop_half», RubyM.bind_run, var_run, bindO_ok]
    rw [hz, hx1]
    erw [hmap]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    exact hcb
  refine ⟨sF.heap.length, _, table_call (m := MapMutating.«scaled_pop_half») rfl rfl hb, by simpa using hoF, ?_, ?_⟩
  · show arrGet (sF.heap ++ [.arr vs]) sF.heap.length = _
    rw [arrGet_append_self, hvs, hlv]
  · show arrGet (sF.heap ++ [.arr vs]) pa = _
    rw [arrGet_append_list haF, hlv]
    congr 3; simp only [n]; omega

end SpinelSem.Specs.MapMutating
