import SpinelSem.FloatModLemmas
import SpinelSem.FloatStepLemmas
import SpinelSem.UniqPlainLemmas

/-!
# Float の Range

docs/decisions/2026-12-05-float-range.md。端の少なくとも一方が Float の Range（`Value.frange`）の仕様の証明に使う補題。

- `evalSend_frange`・`dispatch_frange`・`sendBlock_frange`: Float の Range の組み込みのメソッドは `frangeSend`（ブロックつきは `blockSendO`）
- `frange_include_float`: Float の端の `(a..b).include?(v)` は IEEE の比較で `a <= v && v <= b`（`a...b` は `v < b`）
- `frange_caseEq`: `when` の Float の範囲のパターンは同じ `cover?`
- `frange_step_inv`: `(lo..hi).step(s) { ... }` は、`ruby_float_step` の値の列 `ys`（`floatStepAt` の `i` 番目）を順にブロックに渡し、
  受け手を返す（Integer の `step_inv` と同じ形）
- `frange_step_le_end`: その値は終わりを越えない（`fstepNext_not_past_end`）
- `frange_each_typeError`: 始まりが Float の Range の `each { ... }` は TypeError「can't iterate from Float」
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St} {mode : IntMode}

/-- 端を倍精度にしたもの（Integer は round-to-nearest-even。`Value.toFloat?` と同じ）。端のない側（`nil`）は
倍精度にならないので、仮に `+0.0` にする（使うのは端が数のときだけ）。 -/
def RangeEnd.toF : RangeEnd → Float.Model
  | .int n => intToFloat n
  | .float f => f
  | .nil => posZero
  | .str _ => posZero

/-- 端のない側（`nil`）を足したので、端が数（`nil` でない）という前提をつけた。String の端を足したので、
String でない（`hs`）という前提をつけた（既定値の `by simp` で、端が具体的な数なら今までどおり省ける）。 -/
@[simp] theorem RangeEnd.toValue_toFloat (e : RangeEnd) (hn : e ≠ .nil := by simp) (hs : e.isStr = false := by simp) :
    e.toValue.toFloat? = some e.toF := by
  cases e <;> first | rfl | exact absurd rfl hn | exact absurd hs (by simp)

/-- Float の Range の組み込みのメソッド（ブロックなし）は `frangeSend`。 -/
theorem evalSend_frange (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value) :
    evalSend mode (.frange lo hi x) f vs = frangeSend mode lo hi x f vs := by
  rfl

/-- Float の Range へのレシーバつきの呼び出し（Enumerable の本体に渡さないメソッド）は `frangeSend`。 -/
theorem dispatch_frange (call : Callee) (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value)
    (hf : (f = "<=>") = False := by simp) (hb : frangeFallback hi f = false := by first | decide | rfl)
    (hn : rangeNArg f vs = false := by simp [rangeNArg]) (hq : rangeStrArg f vs = false := by simp [rangeStrArg])
    (hr : runtimeName f = false := by decide) :
    dispatch call (.frange lo hi x) f vs c st = liftE st (frangeSend c.mode lo hi x f vs) := by
  -- `step` は `frangeFallback` なので、始まりが String の `step`（`strStepEnumrM`）には当たらない
  have hs : (lo.isStr && decide (f = "step")) = false := by
    cases hfs : decide (f = "step")
    · simp
    · have hfs' : f = "step" := by simpa using hfs
      subst hfs'
      have : frangeFallback hi "step" = true := by unfold frangeFallback; simp
      simp [this] at hb
  simp only [dispatch, dispatchO, primSendO, hf, hb, hs, hn, hq, hr, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

/-- Float の Range へのブロックつきの呼び出し（Enumerable の本体に渡さないメソッド）は組み込みのメソッド。 -/
theorem sendBlock_frange (call : Callee) (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value) (blk : Block)
    (hb : frangeBlockFallback lo hi f = false := by first | decide | rfl) :
    sendBlock call (.frange lo hi x) f vs blk c st =
      blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.frange lo hi x) f vs st := by
  simp only [sendBlock, blockDispatchO, pairBlockName_frange, hb, Bool.false_eq_true, ite_false]

/-- 両端が NaN でなければ Float の Range ができる。 -/
theorem rangeM_frange (x : Bool) (lo hi : RangeEnd) (a b : Value) (ha : a = lo.toValue) (hb : b = hi.toValue)
    (hn : (numOrd lo.toValue hi.toValue).isSome = true) (hf : ∃ f, lo = .float f ∨ hi = .float f) :
    rangeM x a b c st = (.ok (.frange lo hi x), st) := by
  subst ha hb
  obtain ⟨f, hf | hf⟩ := hf <;> subst hf
  · cases hi <;> first | (exfalso; simp [RangeEnd.toValue, numOrd] at hn; done) |
      (simp only [RangeEnd.toValue] at hn; simp [rangeM, evalRange, RangeEnd.toValue, mkFRange, hn, liftE])
  · cases lo <;> first | (exfalso; simp [RangeEnd.toValue, numOrd] at hn; done) |
      (simp only [RangeEnd.toValue] at hn; simp [rangeM, evalRange, RangeEnd.toValue, mkFRange, hn, liftE])

/-- 両端が Float のリテラルなどで NaN でなければ Float の Range ができる（`rangeM_frange` の両端が Float の形）。 -/
theorem rangeM_ff (x : Bool) (a b : Float.Model) (hn : (cmpFloat a b).isSome = true) :
    rangeM x (.float a) (.float b) c st = (.ok (.frange (.float a) (.float b) x), st) :=
  rangeM_frange x (.float a) (.float b) _ _ rfl rfl hn ⟨a, .inl rfl⟩

theorem rangeM_if (x : Bool) (a : Int) (b : Float.Model) (hn : (cmpIntFloat a b).isSome = true) :
    rangeM x (.int a) (.float b) c st = (.ok (.frange (.int a) (.float b) x), st) :=
  rangeM_frange x (.int a) (.float b) _ _ rfl rfl hn ⟨b, .inr rfl⟩

theorem rangeM_fi (x : Bool) (a : Float.Model) (b : Int) (hn : (cmpIntFloat b a).isSome = true) :
    rangeM x (.float a) (.int b) c st = (.ok (.frange (.float a) (.int b) x), st) :=
  rangeM_frange x (.float a) (.int b) _ _ rfl rfl (by simpa [RangeEnd.toValue, numOrd] using hn) ⟨a, .inl rfl⟩

theorem mkFRange_ff (x : Bool) (a b : Float.Model) (hn : (cmpFloat a b).isSome = true) :
    mkFRange (.float a) (.float b) x = .ok (.frange (.float a) (.float b) x) := by
  simp [mkFRange, RangeEnd.toValue, numOrd, hn]

/-- **`(a..b).include?(v)`（Float の端と Float の値）**: IEEE の比較で `a <= v` かつ `v <= b`（`a...b` なら `v < b`）。
NaN の値は false。 -/
theorem frange_include_float (a b v : Float.Model) (x : Bool) :
    frangeSend mode (.float a) (.float b) x "include?" [.float v] =
      .ok (.bool (ordLe (cmpFloat a v) && (if x then ordLt (cmpFloat v b) else ordLe (cmpFloat v b)))) := rfl

/-- **`(a..b).include?(n)`（Float の端と Integer の値）**: Integer を倍精度にせずに正確に比べる。 -/
theorem frange_include_int (a b : Float.Model) (n : Int) (x : Bool) :
    frangeSend mode (.float a) (.float b) x "include?" [.int n] =
      .ok (.bool (ordLe ((cmpIntFloat n a).map Ordering.swap) &&
        (if x then ordLt (cmpIntFloat n b) else ordLe (cmpIntFloat n b)))) := rfl

/-- `when` の Float の範囲のパターンの照合は `cover?`（`include?` と同じ）。 -/
theorem caseEq_frange (lo hi : RangeEnd) (x : Bool) (v : Value) :
    caseEq mode (.frange lo hi x) v = (frangeCover lo hi x v).map .bool := rfl

/-- Float のリテラルを両端にした `when` の範囲のパターンの値。 -/
theorem casePat_frange_float (m m' : Nat) (e e' : Int) (x : Bool) :
    CasePat.eval mode (.frange (.float false m e) (.float false m' e') x) =
      mkFRange (.float (floatLit m e)) (.float (floatLit m' e')) x := rfl

/-- `(lo..hi).step(s) { ... }` は `fstepO`（`ruby_float_step`）。終わりのない Range（`hi = nil`）の Integer の幅の `step` は
`infStepO` にしたので、終わりが数という前提をつけた。始まりのない Range の `step` は ArgumentError、String の Range の
`step` は `strStepO`・`strPlusNext` にしたので、始まりが nil でも String でもないという前提をつけた。 -/
theorem blockSendO_frange_step (blk : List Value → St → Outcome Value) (bound : Nat) (lo hi : RangeEnd) (x : Bool) (s : Value)
    (hn : hi ≠ .nil := by simp) (hl : lo ≠ .nil := by simp) (hs : lo.isStr = false := by simp) :
    blockSendO mode blk bound (.frange lo hi x) "step" [s] st = fstepO blk bound (.frange lo hi x) lo.toValue hi.toValue s x st := by
  cases hi <;> first | exact absurd rfl hn | (cases lo <;> first
    | exact absurd rfl hl
    | rfl
    | (rename_i a b
       show (match (if RangeEnd.int b = RangeEnd.int a then RangeEnd.int b else .nil) with
         | .str _ => _
         | _ => fstepO blk bound _ (RangeEnd.int b).toValue (RangeEnd.int a).toValue s x st) = _
       by_cases h : RangeEnd.int b = RangeEnd.int a
       · rw [ite_eq_left h]
       · rw [ite_eq_right h])
    | (rename_i a b
       show (match (if RangeEnd.float b = RangeEnd.float a then RangeEnd.float b else .nil) with
         | .str _ => _
         | _ => fstepO blk bound _ (RangeEnd.float b).toValue (RangeEnd.float a).toValue s x st) = _
       by_cases h : RangeEnd.float b = RangeEnd.float a
       · rw [ite_eq_left h]
       · rw [ite_eq_right h])
    | simp [RangeEnd.isStr] at hs)

/-- **始まりが Float の Range の `each { ... }`** は、ブロックを呼ばずに TypeError「can't iterate from Float」。 -/
theorem blockSendO_frange_each (blk : List Value → St → Outcome Value) (bound : Nat) (a : Float.Model) (hi : RangeEnd) (x : Bool) :
    blockSendO mode blk bound (.frange (.float a) hi x) "each" [] st =
      (.error (.exc "TypeError" "can't iterate from Float"), st) := rfl

/-- **`(lo..hi).step(s) { ... }` の不変条件**: 幅 `s`（倍精度で `u`、0 でない）のとき、`ruby_float_step` の値の列を `ys` とする
（`i` 番目が `floatStepAt` の `i` 回目の値）。各回のブロックが `ys[i]` を受け取って成功し `I (i + 1)` を保つなら、`I ys.length` で
終わって受け手を返す（値の数が上限より少ないこと）。 -/
theorem frange_step_inv {blk : List Value → St → Outcome Value} {lo hi : RangeEnd} {x : Bool} {s : Value} {u : Float.Model}
    {bound : Nat} (hs : s.toFloat? = some u) (hz : isZero u = false) (ys : List Float.Model)
    (hys : ∀ i, floatStepAt lo.toF hi.toF u (floatStepSize lo.toF hi.toF u x) i = ys[i]?)
    (I : Nat → St → Prop)
    (hstep : ∀ i (hi : i < ys.length) s', I i s' → ∃ v s'', blk [.float ys[i]] s' = (.ok v, s'') ∧ I (i + 1) s'')
    (hbound : ys.length < bound) (h0 : I 0 st) (hlo : lo ≠ .nil := by simp) (hn : hi ≠ .nil := by simp)
    (hls : lo.isStr = false := by simp) (hhs : hi.isStr = false := by simp) :
    ∃ s', blockSendO mode blk bound (.frange lo hi x) "step" [s] st = (.ok (.frange lo hi x), s') ∧ I ys.length s' := by
  have hstep' : ∀ i (hi : i < (ys.map Value.float).length) s', I i s' →
      (∃ v s'', blk [(ys.map Value.float)[i]] s' = (.ok v, s'') ∧ I (i + 1) s'') ∨
      (∃ e s'', blk [(ys.map Value.float)[i]] s' = (.error e, s'') ∧ False) := by
    intro i hi s' hI
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact .inl (hstep i hi s' hI)
  have hnx : ∀ i s', fstepNext lo.toF hi.toF u (floatStepSize lo.toF hi.toF u x) i s' = (ys.map Value.float)[i]? := by
    intro i s'
    simp [fstepNext, hys i, List.getElem?_map]
  rcases blockLoop_seq_stops hnx I (fun _ _ => False) hstep' bound 0 st (by simp; omega) (by omega) h0 with
    ⟨ws, s', hl, hI⟩ | ⟨e, s', -, hF⟩
  · refine ⟨s', ?_, by simpa using hI⟩
    rw [blockSendO_frange_step (hn := hn) (hl := hlo) (hs := hls)]
    simp [fstepO, hs, hz, hl, catchBrkO, RangeEnd.toValue_toFloat lo hlo hls, RangeEnd.toValue_toFloat hi hn hhs]
  · exact hF.elim

/-- **`step` の値は終わりを越えない**: 幅が有限で 0 以上なら、上の値の列 `ys` のどの値も終わり `hi` を越えない（IEEE の比較で
`hi < ys[i]` でない）。 -/
theorem frange_step_le_end {lo hi : RangeEnd} {x : Bool} {u : Float.Model} (hinf : u.isInf = false) (hz : isZero u = false)
    (hu : Float.Model.le posZero u = true) (ys : List Float.Model)
    (hys : ∀ i, floatStepAt lo.toF hi.toF u (floatStepSize lo.toF hi.toF u x) i = ys[i]?) (i : Nat) (hlt : i < ys.length) :
    Float.Model.lt hi.toF ys[i] = false := by
  refine fstepNext_not_past_end (beg := lo.toF) (n := floatStepSize lo.toF hi.toF u x) (st := default) (i := i) hinf hz hu ?_
  simp [fstepNext, hys i, List.getElem?_eq_getElem hlt]

end Run

/-- **始まりが Float の Range の `uniq`（ブロックなし）**: Enumerable の本体は作業用の Hash を作ってから `each` を呼ぶので、
TypeError「can't iterate from Float」で止まる（ヒープには作業用の Hash と結果の配列が足されうるが、出力は変えない）。 -/
theorem frange_uniq_call {ms : Methods} {k : Nat} {a : Float.Model} {hi : RangeEnd} {x : Bool} {c : Ctx} {st : St}
    (hms : NoDef ms "Range#uniq") :
    ∃ st', table ms (k + 1) (methodKey "Range" "uniq") [.frange (.float a) hi x] c st =
      (.error (.exc "TypeError" "can't iterate from Float"), st') ∧ st'.out = st.out := by
  obtain ⟨h1, h2, h3⟩ := hms
  rw [table_succ]
  simp only [methodKey, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_rangeUniqNB, invokeBuiltinO, invokeDefO, Methods.find?]
  simp [enumUniqE_eq, enumMethod, withHomeO, catchRetO, enumFoldE, enumEachE, Expr.hasProcRet, Expr.hasProcRetList]
  simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, denoteArgs_nil, denoteArgs_cons,
    hashLit, hashLitO, hashLitKeysOk, hashPairs, arrLit, allocO, enumS, enumR, hashKeyLike, hashKeyOk, isNaNKey]
  rw [sendBlock_frange (lo := .float a) (f := "each") (hb := rfl), blockSendO_frange_each]
  simp [uniqBodyE_hasProcRet]

end SpinelSem
