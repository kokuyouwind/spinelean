import SpinelSem.FloatRangeMoreLemmas
import SpinelSem.RangeHashWhileLemmas
import SpinelSem.EndlessStepLemmas

/-!
# `1..2.5` のブロックなしの `sum`・`count`・`size` と端のない Range

docs/decisions/2026-12-05-endless-range.md。

- `frange_sum_floor`・`frange_sum_ceil`: `(a..f).sum`（`a` は Integer、`f` は有限の Float）は、`f` 以下（`a...f` なら `f` 未満）の
  最大の Integer までの Integer の Range の和（`rangeSumE`）
- `frange_size_endless`・`frange_count_endless`・`frange_count_beginless`: 端のない Range の `size`・`count` は Infinity
- `frangeCover_endless`・`frangeCover_beginless`: `(a..).cover?(n)` は `a <= n`、`(..b).cover?(n)` は `n <= b`（`...b` なら `n < b`）
- `each_endless_stops`: `(a..).each { ... }` は止まらないので、ブロックが `N` 回目までに例外（`break` を含む）で抜けるときだけ終わる
- `endless_first_call`: `(a..).first(n)` は `a`, `a + 1`, ..., `a + n - 1` の新しい配列（`Range#first` の本体 `rangeFirstM`）
-/

namespace SpinelSem

/-! ## ブロックなしの `sum`・`count`・`size` -/

/-- **`(a..f).sum(s)`**（`f` は有限の Float）: `f` の床 `k` までの Integer の Range の和。 -/
theorem frange_sum_floor (mode : IntMode) (a s k : Int) (f : Float.Model) (hk : floatToIntWith .floor f = some k) :
    frangeSumE mode (.int a) (.float f) false s = rangeSumE mode a k false s := by
  simp [frangeSumE, hk]

/-- **`(a...f).sum(s)`**（`f` は有限の Float）: `f` の天井 `k` の1つ手前までの Integer の Range の和。 -/
theorem frange_sum_ceil (mode : IntMode) (a s k : Int) (f : Float.Model) (hk : floatToIntWith .ceil f = some k) :
    frangeSumE mode (.int a) (.float f) true s = rangeSumE mode a (k - 1) false s := by
  simp [frangeSumE, hk]

/-- ブロックなしの `sum` は `frangeSumE`（初期値 0）。 -/
theorem frangeSend_sum (mode : IntMode) (lo hi : RangeEnd) (x : Bool) :
    frangeSend mode lo hi x "sum" [] = frangeSumE mode lo hi x 0 := by
  -- String の Range（`srangeSend`）も `frangeSumE` と同じ例外
  cases lo <;> cases hi <;> simp [frangeSend, srangeSend, frangeSumE]

/-- **終わりのない Range の `size`** は Infinity（始まりが Integer のとき）。 -/
theorem frange_size_endless (mode : IntMode) (a : Int) (x : Bool) :
    frangeSend mode (.int a) .nil x "size" [] = .ok (.float Float.Model.inf) := by
  simp [frangeSend, frangeSizeE]

/-- **終わりのない Range の `count`** は Infinity。 -/
theorem frange_count_endless (mode : IntMode) (lo : RangeEnd) (x : Bool) :
    frangeSend mode lo .nil x "count" [] = .ok (.float Float.Model.inf) := by
  cases lo <;> simp [frangeSend, frangeCountE, srangeSend]

/-- **始まりのない Range の `count`** も Infinity。 -/
theorem frange_count_beginless (mode : IntMode) (hi : RangeEnd) (x : Bool) :
    frangeSend mode .nil hi x "count" [] = .ok (.float Float.Model.inf) := by
  cases hi <;> simp [frangeSend, frangeCountE, srangeSend]

/-! ## `cover?`・`include?`・`===` -/

/-- **`(a..).cover?(n)`** は `a <= n`（端を含むかによらない）。 -/
theorem frangeCover_endless (a n : Int) (x : Bool) : frangeCover (.int a) .nil x (.int n) = .ok (decide (a ≤ n)) := by
  simp [frangeCover, frangeCover.frangeCoverN, RangeEnd.isNil, numOrd, RangeEnd.toValue, ordLe_some_compare]

/-- **`(..b).cover?(n)`** は `n <= b`（`...b` なら `n < b`）。 -/
theorem frangeCover_beginless (b n : Int) (x : Bool) :
    frangeCover .nil (.int b) x (.int n) = .ok (if x then decide (n < b) else decide (n ≤ b)) := by
  cases x <;> simp [frangeCover, frangeCover.frangeCoverN, RangeEnd.isNil, numOrd, RangeEnd.toValue, ordLe_some_compare, ordLt_some_compare]

/-- 終わりのない Range を作る（`a..`。始まりは何でも Integer なら作れる）。 -/
theorem rangeM_endless {c : Ctx} {st : St} (x : Bool) (a : Int) :
    rangeM x (.int a) .nil c st = (.ok (.frange (.int a) .nil x), st) := rfl

/-- 始まりのない Range を作る（`..b`）。 -/
theorem rangeM_beginless {c : Ctx} {st : St} (x : Bool) (b : Int) :
    rangeM x .nil (.int b) c st = (.ok (.frange .nil (.int b) x), st) := rfl

/-! ## 終わりのない Range の `each` -/

/-- 終わりのない Range の繰り返しは `a + i` を渡し続ける。 -/
theorem frangeNext_endless (a : Int) (x : Bool) (i : Nat) (s : St) : frangeNext a .nil x i s = some (.int (a + i)) := by
  simp [frangeNext]

/-- **`(a..).each { ... }`**: ブロックが `N` 回目までに例外（`break` を含む）で抜けるなら、`each` はそこで終わる（`break v` なら
値 `v`。`brkResult`）。繰り返しの上限は `N` より大きいこと。 -/
theorem each_endless_stops {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Int} {x : Bool} {bound : Nat} {st : St}
    (N : Nat) (I : Nat → St → Prop) (Q : Error → St → Prop)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.int (a + i)] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blk [.int (a + i)] s = (.error e, s') ∧ Q e s'))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ e s', blockSendO mode blk bound (.frange (.int a) .nil x) "each" [] st = (brkResult e, s') ∧ Q e s' := by
  obtain ⟨e, s', h, hQ⟩ := blockLoop_endless_stops (nxt := frangeNext a .nil x) (f := fun i => .int (a + i))
    (frangeNext_endless a x) I Q N hstep bound 0 st (by omega) (by omega) h0
  refine ⟨e, s', ?_, hQ⟩
  show stepMoreO mode blk bound (.frange (.int a) .nil x) "each" [] st = _
  simp only [stepMoreO, h]
  cases e <;> rfl

/-! ## `Range#first(n)` -/

theorem builtinEnumTarget_rangeFirst : builtinEnumTarget? "Range#first" = some (rangeFirstM, false) := by
  kernel_rfl

/-- `a` から `i` 個の Integer の値の列 `[a, a + 1, ..., a + i - 1]`。 -/
def intsFrom (a : Int) (i : Nat) : List Value := (List.range i).map (fun j : Nat => .int (a + j))

@[simp] theorem intsFrom_length (a : Int) (i : Nat) : (intsFrom a i).length = i := by simp [intsFrom]

theorem intsFrom_succ (a : Int) (i : Nat) : intsFrom a (i + 1) = intsFrom a i ++ [.int (a + i)] := by
  simp [intsFrom, List.range_succ]

/-- **`(a..).first(n)`**（`0 <= n < 2^24`）: `a`, `a + 1`, ..., `a + n - 1` の新しい配列（番地はいまのヒープの長さ）。状態はヒープの
末尾が伸びるだけ。`n` は繰り返しの上限より小さいこと。 -/
theorem endless_first_call {ms : Methods} {k : Nat} {a : Int} {x : Bool} {n : Nat} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#first") (hn : n < 16777216) (hfuel : n < c.fuel) :
    table ms (k + 1) (methodKey "Range" "first") [.frange (.int a) .nil x, .int n] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (intsFrom a n)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeFirst, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [rangeFirstM, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumPushE]
  have hbeg : ∀ s, dispatch (table ms k) (.frange (.int a) .nil x) "begin" [] c s = (.ok (.int a), s) :=
    fun s => by rw [dispatch_frange (f := "begin")]; rfl
  generalize hB : Expr.seq (Expr.assign enumR (Expr.arr [])) _ = B
  let a0 := st.heap.length
  have key : ∃ S, denote (table ms k) B c { env := [("%r", .int a), ("self", .frange (.int a) .nil x), ("%a", .int n)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.ref "Array" a0), S) ∧ S.out = st.out ∧ S.heap = st.heap ++ [.arr (intsFrom a n)] ∧ S.frames = st.frames := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, denoteArgs_nil,
      arrLit, allocO]
    rw [sendBlock_frange (lo := .int a) (f := "each") (hb := rfl)]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => s.heap = st.heap ++ [.arr (intsFrom a i)] ∧ s.out = st.out ∧ s.frames = st.frames ∧
      List.lookup "%r" s.env = some (.ref "Array" a0) ∧ List.lookup "%a" s.env = some (.int n) ∧
      List.lookup "%x" s.env = none ∧ List.lookup "%y" s.env = none ∧ List.lookup "%c" s.env = none ∧ i ≤ n
    let Q : Error → St → Prop := fun e s => e = .brk .nil ∧ s.heap = st.heap ++ [.arr (intsFrom a n)] ∧ s.out = st.out ∧
      s.frames = st.frames ∧ List.lookup "%r" s.env = some (.ref "Array" a0)
    have hstep : ∀ i s, i ≤ n → I i s →
        (i < n ∧ ∃ v s', BK.run [.int (a + i)] c s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [.int (a + i)] c s = (.error e, s') ∧ Q e s') := by
      intro i s hi ⟨hsh, hso, hsf, hr, ha, hx, hy, hc', _⟩
      subst hBK
      have hr1 : (s.env.set "%x" (.int (a + i))).lookup "%r" = .ref "Array" a0 := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact hr)]
      have ha1 : (s.env.set "%x" (.int (a + i))).lookup "%a" = .int n := by
        rw [Env.lookup_of_lookup (by rw [lookup_set_ne _ _ (by decide)]; exact ha)]
      have hag : arrGet s.heap a0 = some (intsFrom a i) := by rw [hsh]; exact arrGet_append_self _ _
      have hlen : ∀ e, arraySendO c.mode a0 "length" [] { s with env := e } = (.ok (.int i), { s with env := e }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a0 = some (intsFrom a i) := hag
        simp [arraySendO, hag1]
      have hpush : ∀ e, arraySendO c.mode a0 "<<" [.int (a + i)] { s with env := e } =
          (.ok (.ref "Array" a0), { s with env := e, heap := st.heap ++ [.arr (intsFrom a (i + 1))] }) := by
        intro e
        have hag1 : arrGet ({ s with env := e } : St).heap a0 = some (intsFrom a i) := hag
        have e1 : arraySendO c.mode a0 "<<" [.int (a + i)] { s with env := e } = (.ok (.ref "Array" a0), { s with env := e, heap := s.heap.set a0 (.arr (intsFrom a i ++ [.int (a + i)])) }) := by
          simp [arraySendO, hag1, St.setHeap]
        rw [e1, hsh, intsFrom_succ, heap_set_last]
      simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, cmpA, denoteArgs_cons, denoteArgs_nil, denote,
        Env.lookup_set_self, var, hr1, ha1, dispatch_array, hlen]
      by_cases hin : i = n
      · subst hin
        right
        simp only [ite_true, breakM, RubyM.throw]
        simp [handleO, excO]
        refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hsh, hso, hsf, ?_⟩
        simp only [restoreVars, hx, hy, hc']
        simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
      · have hin' : ¬ (i : Int) = n := by omega
        have hlen2 : ∀ e, arraySendO c.mode a0 "length" [] { s with env := e, heap := st.heap ++ [.arr (intsFrom a (i + 1))] } =
            (.ok (.int (i + 1 : Nat)), { s with env := e, heap := st.heap ++ [.arr (intsFrom a (i + 1))] }) := by
          intro e
          simp [arraySendO, a0]
        simp [hin', hpush, bindO, hr1, ha1, dispatch_array, hlen2, binop, binopO, evalBinOp, intBinOp, liftE]
        by_cases hin2 : i + 1 = n
        · right
          have h2 : ((i : Int) + 1 = n) := by omega
          simp only [h2]
          simp [breakM, RubyM.throw, handleO, excO]
          refine ⟨_, _, ⟨rfl, rfl⟩, rfl, ?_, hso, hsf, ?_⟩
          · simp only [hin2]
          · simp only [restoreVars, hx, hy, hc']
            simp only [lookup_filter_ite, lookup_set_ite]; simp [hr]
        · left
          have h2 : ¬ ((i : Int) + 1 = n) := by omega
          simp only [h2]
          simp [handleO, excO]
          refine ⟨by omega, _, _, ⟨rfl, rfl⟩, rfl, hso, hsf, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;>
            simp only [restoreVars, hx, hy, hc'] <;>
            simp only [lookup_filter_ite, lookup_set_ite] <;> simp [hr, ha]
    let E0 : Env := [("%r", Value.ref "Array" a0), ("self", Value.frange (.int a) .nil x), ("%a", Value.int n)]
    have h0 : I 0 { env := E0, out := st.out, heap := st.heap ++ [.arr []], frames := st.frames } :=
      ⟨by simp [intsFrom], rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩
    obtain ⟨e, s', h, rfl, hsh, hso, hsf, hr⟩ := each_endless_stops (mode := c.mode) n I Q hstep hfuel h0
    simp only [Block.run] at h ⊢
    simp only [E0] at h
    rw [h]
    simp [bindO, brkResult, hr, hsh, hso, hsf]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, enumR, enumU, cmpA,
    denoteArgs_nil, hbeg, var, evalBinOp]
  simp [show isAVH st.heap (Value.int a) "NilClass" = false from rfl, evalBinOp, liftE, intBinOp, bindO,
    Int.not_lt.mpr (Int.natCast_nonneg n)]
  have hn' : ¬ (16777216 : Int) ≤ n := by omega
  simp [List.lookup, liftE, evalBinOp, intBinOp, hn']
  obtain ⟨S, h1, h2, h3, h4⟩ := key
  rw [h1]; cases st; cases S; simp_all [a0]

end SpinelSem
