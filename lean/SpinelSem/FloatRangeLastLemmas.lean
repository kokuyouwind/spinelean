import SpinelSem.RangeLastLemmas
import SpinelSem.ArrayFirstLastLemmas

/-!
# 始まりが Integer で終わりが Float の Range の `to_a` と `last(n)`

docs/decisions/2026-12-05-frange-last-endless-index.md。`(1..2.5).last(n)` は、終わりが Integer でないので `rangeLastM` の
`rb_int_range_last` の枝に入らず、`to_a` の `last(n)`（CRuby の `rb_ary_last(argc, argv, rb_Array(range))`）になる。

- `frange_to_a_call`: `(a..f).to_a`（`a` は Integer）は、`each` が渡す `N` 個の値 `a, a + 1, ..., a + N - 1` の新しい配列
  （`N` は `frangeIn` で決まる。`each_frange_inv` の当てはめ）
- `frange_last_call`: `(a..f).last(n)`（`0 <= n`、終わり `f` は Integer でも nil でもない）は、上の配列の末尾の `n` 個
  （`lastN`）の新しい配列。途中の `to_a` の配列もヒープに残る
- `frange_last_neg_call`: 負の `n` は `to_a` を作ったあとで ArgumentError
-/

namespace SpinelSem

theorem builtinEnumTarget_rangeToA : builtinEnumTarget? "Range#to_a" = some (enumMethod "Range" "to_a" [] [] enumToAE, false) := by
  kernel_rfl

/-- Float の Range の Enumerable の本体に渡すメソッド（`frangeFallback`）は、メソッド表の `Range#f` を呼ぶ。String の
Range のブロックなしの `step` は本体に渡さないので、その形でない前提 `hs` をつけた（`f` が `step` でなければ既定値の `by simp` で省ける）。 -/
theorem dispatch_frange_fallback (call : Callee) (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value)
    (hb : frangeFallback hi f = true := by first | decide | rfl) (hs : (lo.isStr && decide (f = "step")) = false := by simp) :
    dispatch call (.frange lo hi x) f vs c st = call (methodKey "Range" f) (.frange lo hi x :: vs) c st := by
  simp only [dispatch, dispatchO, hb, hs, Bool.not_false, Bool.and_self, Bool.true_or, ite_true]

/-- **`(a..hi).to_a`**（`a` は Integer）: `each` が `a + i` を渡すのが `i < N` のときで（`hlt`）、`N` 回目は渡さない（`hge`）なら、
`to_a` は `a, a + 1, ..., a + N - 1` の新しい配列（番地はいまのヒープの長さ）。状態はヒープの末尾が伸びるだけ。`N` が繰り返しの
上限より小さいこと。 -/
theorem frange_to_a_call {ms : Methods} {k : Nat} {a : Int} {hi : RangeEnd} {x : Bool} {N : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#to_a")
    (hlt : ∀ i, i < N → frangeIn a hi x i = true) (hge : frangeIn a hi x N = false) (hfuel : N < c.fuel) :
    table ms (k + 1) (methodKey "Range" "to_a") [.frange (.int a) hi x] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (intsFrom a N)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeToA, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumToAE, enumMethod, withHomeO, catchRetO, enumEachE, Expr.hasProcRet, Expr.hasProcRetList, enumPushE]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, arrLit, allocO, enumR]
  rw [sendBlock_frange (lo := .int a) (f := "each") (hb := rfl)]
  generalize hBK : (fun ws s => (blockM [enumX] [enumX, enumY, cmpVar] (do
      let r ← var "%r"
      let xs ← denoteArgs (table ms k) [Expr.var enumX]
      dispatch (table ms k) r "<<" xs)).run ws c s) = BK
  let L := st.heap.length
  let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr (intsFrom a i)] ∧ s.out = st.out ∧
    s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" L) ∧
    List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none
  have hstep : ∀ i, i < N → ∀ s, I i s → ∃ v s', BK [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i _ s ⟨hsh, hso, hsf, hr, hx, hy, hc⟩
    subst hBK
    have hrx : List.lookup "%r" (s.env.set "%x" (.int (a + i))) = some (.ref "Array" L) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hr
    have hag : arrGet s.heap L = some (intsFrom a i) := by rw [hsh]; exact arrGet_append_self _ _
    simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote, var,
      env_lookup_eq, lookup_set_self, hrx, dispatch, dispatchO, arraySendO, hag, handleO, excO, St.setHeap]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_, hso, hsf, ?_, ?_, ?_, ?_⟩
    · rw [hsh, intsFrom_succ]; exact heap_set_last
    all_goals simp only [lookup_restore_xyc hx hy hc]
    all_goals simp [hrx]
  let E0 : Env := [("%r", Value.ref "Array" L), ("self", Value.frange (.int a) hi x)]
  have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
    ⟨by simp [intsFrom], rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s', h, hsh, hso, hsf, hr, -⟩ := each_frange_inv (mode := c.mode) hlt hge I hstep hfuel h0
  simp only [E0, L] at h
  rw [h]
  simp [bindO, hr, hsh, hso, L]

/-- **`(a..f).last(n)`**（`a` は Integer、`f` は Float、`0 <= n` は long に収まる）: 終わりが Integer でないので `to_a` の `last(n)`。
`to_a` の配列 `a, a + 1, ..., a + N - 1`（番地 `st.heap.length`）と、その末尾の `n` 個（`lastN`）の新しい配列（番地
`st.heap.length + 1`）がヒープの末尾に伸び、後者を返す。`N` は `frange_to_a_call` と同じく `each` が渡す数。 -/
theorem frange_last_call {ms : Methods} {k : Nat} {a : Int} {f : Float.Model} {x : Bool} {N n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#last") (hms' : NoDef ms "Range#to_a")
    (hlt : ∀ i, i < N → frangeIn a (.float f) x i = true) (hge : frangeIn a (.float f) x N = false) (hfuel : N < c.fuel)
    (hn : n ≤ 9223372036854775807) :
    table ms (k + 2) (methodKey "Range" "last") [.frange (.int a) (.float f) x, .int n] c st =
      (.ok (.ref "Array" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr (intsFrom a N), .arr (lastN (intsFrom a N) n)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeLast, invokeBuiltinO, invokeDefO, Methods.find?]
  have hpr : rangeIntLastE.hasProcRet = false := by decide
  simp [rangeLastM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList, hpr]
  have hend : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "end" [] c s = (.ok (.float f), s) :=
    fun s => by rw [dispatch_frange (f := "end") (vs := [])]; rfl
  have hbeg : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "begin" [] c s = (.ok (.int a), s) :=
    fun s => by rw [dispatch_frange (f := "begin") (vs := [])]; rfl
  have hto : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "to_a" [] c s =
      (.ok (.ref "Array" s.heap.length), { s with heap := s.heap ++ [.arr (intsFrom a N)] }) :=
    fun s => by rw [dispatch_frange_fallback (hi := .float f) (f := "to_a") (hb := rfl)]; exact frange_to_a_call hms' hlt hge hfuel
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumU, cmpA, enumL, enumS,
    denoteArgs_nil, denoteArgs_cons, hbeg, hend, hto, var]
  have hnil : isAVH st.heap (Value.float f) "NilClass" = false := rfl
  simp only [hnil, Bool.false_eq_true, ite_false]
  rw [dispatch_last_n (arrGet_append_self _ _) hn]
  simp

/-- **負の `n` の `(a..f).last(n)`**（long に収まる）: `to_a` の配列を作ったあとで ArgumentError「negative array size」（CRuby の
`rb_ary_last` も `rb_Array(range)` を先に作る）。ヒープは `to_a` の配列のぶんだけ伸びる。 -/
theorem frange_last_neg_call {ms : Methods} {k : Nat} {a : Int} {f : Float.Model} {x : Bool} {N : Nat} {n : Int} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#last") (hms' : NoDef ms "Range#to_a")
    (hlt : ∀ i, i < N → frangeIn a (.float f) x i = true) (hge : frangeIn a (.float f) x N = false) (hfuel : N < c.fuel)
    (hneg : n < 0) (hlo : -9223372036854775808 ≤ n) :
    table ms (k + 2) (methodKey "Range" "last") [.frange (.int a) (.float f) x, .int n] c st =
      (.error (.exc "ArgumentError" "negative array size"), { st with heap := st.heap ++ [.arr (intsFrom a N)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeLast, invokeBuiltinO, invokeDefO, Methods.find?]
  have hpr : rangeIntLastE.hasProcRet = false := by decide
  simp [rangeLastM, enumMethod, withHomeO, catchRetO, Expr.hasProcRet, Expr.hasProcRetList, hpr]
  have hend : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "end" [] c s = (.ok (.float f), s) :=
    fun s => by rw [dispatch_frange (f := "end") (vs := [])]; rfl
  have hbeg : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "begin" [] c s = (.ok (.int a), s) :=
    fun s => by rw [dispatch_frange (f := "begin") (vs := [])]; rfl
  have hto : ∀ s, dispatch (table ms (k + 1)) (.frange (.int a) (.float f) x) "to_a" [] c s =
      (.ok (.ref "Array" s.heap.length), { s with heap := s.heap ++ [.arr (intsFrom a N)] }) :=
    fun s => by rw [dispatch_frange_fallback (hi := .float f) (f := "to_a") (hb := rfl)]; exact frange_to_a_call hms' hlt hge hfuel
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumU, cmpA, enumL, enumS,
    denoteArgs_nil, denoteArgs_cons, hbeg, hend, hto, var]
  have hnil : isAVH st.heap (Value.float f) "NilClass" = false := rfl
  simp only [hnil, Bool.false_eq_true, ite_false]
  rw [dispatch_last_neg (arrGet_append_self _ _) hneg hlo]
  simp


/-- 連続した Integer の列の末尾の `n` 個は、`a + (N - n)` から始まる `min n N` 個の連続した Integer。 -/
theorem lastN_intsFrom (a : Int) (N n : Nat) : lastN (intsFrom a N) n = intsFrom (a + (N - n : Nat)) (min n N) := by
  have e : N - (N - n) = min n N := by omega
  simp [lastN, intsFrom_drop, e]

end SpinelSem
