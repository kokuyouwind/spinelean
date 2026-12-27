import SpinelSem.Correct
import SpinelSem.DenoteProof
import SpinelSem.BoundaryLemmas
import SpinelSem.StrLitSimp

namespace SpinelSem

/-!
# 読める Lean のコードについて仕様を証明するための補題

人が `FromRuby/*.lean` の `Code.«m»`（翻訳した Lean のコード）について仕様を証明するときの部品。

- `Fits m n`: モード `m` で整数 `n` が範囲に収まる（CRuby はいつでも、Spinel は int64）
- 基本の操作を状態に当てた形（`lit_run` など）。`simp` で Lean のコードを1歩ずつ計算できる
- `whileLoop_of_inv`: while の不変条件と、減っていく量（停止の根拠）からの推論
- `table_call`: メソッド表からの呼び出しを、本体の実行に書き換える
- `callsProgram_correct`: 「メソッド定義の列と、その呼び出しの `puts` の列」というプログラムの実行結果を、
  一般の定理（`runDenote_correct`）を通して評価器の言葉にする
-/

/-! ## 翻訳の定理（`Correct.lean` の主張）の証明 -/

theorem denote_correct_thm : DenoteCorrect := fun mode ms e st r hr => denote_correct mode ms e st r hr

theorem runDenote_correct_thm : RunDenoteCorrect := fun mode p r hr => runDenote_correct mode p r hr

/-- モード `m` で整数 `n` が範囲に収まる。 -/
def Fits (m : IntMode) (n : Int) : Prop := m = .cruby ∨ (int64Min ≤ n ∧ n ≤ int64Max)

theorem fits_cruby (n : Int) : Fits .cruby n := .inl rfl

theorem fits_of_le {m : IntMode} {n : Int} (h0 : int64Min ≤ n) (h1 : n ≤ int64Max) : Fits m n := by
  cases m
  · exact .inl rfl
  · exact .inr ⟨h0, h1⟩

/-- 0 以上 int64 の最大値以下なら、どのモードでも収まる。 -/
theorem fits_of_nonneg {m : IntMode} {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 9223372036854775807) : Fits m n :=
  fits_of_le (by simp [int64Min]; omega) h1

/-- CRuby モードか、0 以上 int64 の最大値以下なら収まる。 -/
theorem fits_of_or {m : IntMode} {n : Int} (h : m = .cruby ∨ (0 ≤ n ∧ n ≤ 9223372036854775807)) : Fits m n := by
  rcases h with h | ⟨h0, h1⟩
  · subst h; exact fits_cruby n
  · exact fits_of_nonneg h0 h1

theorem check_of_fits {m : IntMode} {n : Int} (h : Fits m n) (op : String) : m.check op n = .ok (.int n) := by
  rcases h with h | ⟨h0, h1⟩
  · subst h; exact check_cruby op n
  · cases m
    · exact check_cruby op n
    · simp [IntMode.check, inInt64, h0, h1]

theorem checkArgs_of_fits {m : IntMode} {n : Int} (h : Fits m n) (op : String) (args : List Int) :
    m.checkArgs op args n = .ok (.int n) := by
  cases m
  · exact checkArgs_cruby op args n
  · rw [checkArgs_spinel]
    split
    · exact check_of_fits h op
    · rfl

theorem evalLit_eq (m : IntMode) (n : Int) : evalLit m n = .ok (.int n) := by cases m <;> rfl
theorem evalLit_of_fits {m : IntMode} {n : Int} (_h : Fits m n) : evalLit m n = .ok (.int n) := evalLit_eq m n

/-- Spinel モードで範囲外なら RangeError。 -/
theorem check_spinel_overflow {n : Int} (h : int64Max < n) (op : String) :
    IntMode.spinel.check op n = .error (.exc "RangeError" s!"integer overflow in {op}") := by
  have : ¬ (inInt64 n = true) := by simp [inInt64]; intro _; omega
  simp [IntMode.check, this]

/-! ## 基本の操作を状態に当てた形 -/

section Run
variable {c : Ctx} {st : St}

theorem lit_run {n : Int} (h : Fits c.mode n) : lit n c st = (.ok (.int n), st) := by
  simp [lit, evalLit_of_fits h, liftE]

theorem var_run (x : String) : var x c st = (.ok (st.env.lookup x), st) := rfl

theorem assign_run (x : String) (v : Value) :
    assign x v c st = (.ok v, { st with env := st.env.set x v }) := rfl

theorem puts_run {vs : List Value} (h : vs.any Value.isObj = false) :
    puts vs c st = (.ok .nil, { st with out := ((if vs.isEmpty then [""] else vs.map Value.putsLine).map (· ++ "\n")).reverse ++ st.out }) :=
  putsO_of_noObj h st

/-- 組み込みのメソッドの呼び出しになる名前か（Integer・Float・String は、開いたクラスに足したメソッドでない名前）。 -/
def Value.builtinSend (v : Value) (f : String) : Bool :=
  match v with
  | .int _ => isBuiltinMethod "Integer" f
  | .float _ => isBuiltinMethod "Float" f
  | .str _ => isBuiltinMethod "String" f
  -- Range の Enumerable のメソッド（`enumFallback`）は組み込みでない
  | .range _ _ _ => f != "<=>" && !runtimeName f && !enumFallback "Range" f false
  -- Float の Range（`frangeFallback`）
  | .frange _ hi _ => f != "<=>" && !runtimeName f && !frangeFallback hi f
  -- nil の `to_a`・`to_h`・`%conv`（`nilConvO`）は配列などを作る
  | .nil => f != "<=>" && f != "to_a" && f != "to_h" && f != "%conv" && !runtimeName f
  -- Symbol の `%fresh`（内部の名前）は String をヒープに作る
  | .sym _ => f != "<=>" && f != "%fresh" && !runtimeName f
  -- `<=>` は組み込みの `spaceship`。`send` などは `runtimePlan?`
  | _ => f != "<=>" && !runtimeName f

/-- レシーバが値オブジェクトでなければ、組み込みのメソッドの呼び出し（開いたクラスに足したメソッドの名前でないとき）。 -/
theorem dispatch_of_noObj (call : Callee) {v : Value} (h : v.isObj = false) (f : String) (vs : List Value)
    (hb : v.builtinSend f = true)
    (h1 : (f = "split") = False := by simp) (h2 : (f = "chars") = False := by simp)
    (h3 : (f = "dup") = False := by simp) (h4 : (f = "%str_new") = False := by simp)
    (h5 : strArrNames.contains f = false := by decide) (hn : rangeNArg f vs = false := by simp [rangeNArg])
    (h6 : reHashArgs f vs = false := by simp) (h7 : (f = "gsub") = False := by simp)
    (hr : strArgRefs f vs = false := by simp [strArgRefs]) (hq : rangeStrArg f vs = false := by simp [rangeStrArg]) :
    dispatch call v f vs c st = liftE st (evalSend c.mode v f vs) := by
  cases v with
  | int n => exact dispatchO_int _ _ _ _ _ _ hb
  | float x => exact dispatchO_float _ _ _ _ _ _ hb
  | str s => exact dispatchO_str _ _ _ _ _ _ h1 h2 hb h3 h4 h5 h6 h7 hr
  | obj _ _ => simp at h
  | ref _ _ => simp at h
  | range x y z =>
    simp only [Value.builtinSend, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    have hf : (f = "<=>") = False := by simp [hb.1.1]
    simp only [dispatch, dispatchO, primSendO, hf, hb.1.2, hb.2, hn, Bool.or_self, Bool.false_eq_true, ite_false]
  | frange x y z =>
    simp only [Value.builtinSend, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    have hf : (f = "<=>") = False := by simp [hb.1.1]
    -- `step` は `frangeFallback` なので、始まりが String の `step`（`strStepEnumrM`）には当たらない
    have hs : (x.isStr && decide (f = "step")) = false := by
      cases hfs : decide (f = "step")
      · simp
      · have hfs' : f = "step" := by simpa using hfs
        subst hfs'
        have : frangeFallback y "step" = true := by unfold frangeFallback; simp
        simp [this] at hb
    simp only [dispatch, dispatchO, primSendO, hf, hb.1.2, hb.2, hs, hn, hq, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false]
  | nil =>
    simp only [Value.builtinSend, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    simp only [dispatch, dispatchO, primSendO, hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2, or_self, Bool.false_eq_true, ite_false]
  | sym s =>
    simp only [Value.builtinSend, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    simp only [dispatch, dispatchO, primSendO, hb.1.1, hb.1.2, hb.2, Bool.false_eq_true, ite_false]
  | _ =>
    simp only [Value.builtinSend, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    simp only [dispatch, dispatchO, primSendO, hb.1, hb.2, Bool.false_eq_true, ite_false]

theorem dispatch_int (call : Callee) (n : Int) (f : String) (vs : List Value)
    (hb : isBuiltinMethod "Integer" f = true := by decide) :
    dispatch call (.int n) f vs c st = liftE st (evalSend c.mode (.int n) f vs) := dispatchO_int _ _ _ _ _ _ hb
/-- Integer を開いて足したメソッドは、表のメソッド `Integer#f` をレシーバを1つ目の引数にして呼ぶ。 -/
theorem dispatch_int_open (call : Callee) (n : Int) (f : String) (vs : List Value)
    (hb : isBuiltinMethod "Integer" f = false := by decide) (hf : (f = "<=>") = False := by simp)
    (hfr : (f = "%fresh") = False := by simp) :
    dispatch call (.int n) f vs c st = call (methodKey "Integer" f) (.int n :: vs) c st :=
  dispatchO_int_open _ _ _ _ _ _ hb hf hfr
theorem dispatch_bool (call : Callee) (b : Bool) (f : String) (vs : List Value) (hf : (f = "<=>") = False := by simp)
    (hr : runtimeName f = false := by decide) :
    dispatch call (.bool b) f vs c st = liftE st (evalSend c.mode (.bool b) f vs) := dispatchO_bool _ _ _ _ _ _ hf hr
theorem dispatch_nil (call : Callee) (f : String) (vs : List Value) (hf : (f = "<=>") = False := by simp)
    (ha : (f = "to_a") = False := by simp) (hh : (f = "to_h") = False := by simp) (hc : (f = "%conv") = False := by simp)
    (hr : runtimeName f = false := by decide) :
    dispatch call .nil f vs c st = liftE st (evalSend c.mode .nil f vs) := dispatchO_nil _ _ _ _ _ hf ha hh hc hr
/-- 組み込みの値の `<=>`（Integer・Float・String・Symbol・nil・true・false）。文字列とユーザーのクラスのオブジェクト w は、w の `to_str` か
`<=>` を呼ぶ（`strCmpO`。docs/decisions/2026-12-26-object-order.md）。 -/
theorem dispatch_cmp (call : Callee) (v : Value) (w : Value) (hv : v.isObj = false)
    (hr : strArgRefs "<=>" [w] = false := by simp [strArgRefs]) :
    dispatch call v "<=>" [w] c st =
      match (generalizing := false) v, convUserObj w with
      | .str s, some _ => strCmpO c.mode (fun g ws s => call g ws c s) s [w] st
      | v, _ => liftE st (spaceship c.mode v w) := by
  cases hw : convUserObj w <;> cases v <;> simp_all [strCmpO, dispatch, dispatchO, primSendO, Value.isObj, isBuiltinMethod, builtinMethodNames, spaceshipL, Value.className,
    enumFallback, frangeFallback, builtinEnumPlainNames, strArrNames, rangeNArg]
  all_goals intro h; split at h <;> cases h
/-- `dispatch_cmp` の、どちらもユーザーのクラスのオブジェクトでない場合。 -/
theorem dispatch_cmp_prim (call : Callee) (v : Value) (w : Value) (hv : v.isObj = false)
    (hw : convUserObj w = none := by simp [convUserObj]) (hr : strArgRefs "<=>" [w] = false := by simp [strArgRefs]) :
    dispatch call v "<=>" [w] c st = liftE st (spaceship c.mode v w) := by
  rw [dispatch_cmp call v w hv hr, hw]
  cases v <;> rfl
theorem dispatch_str (call : Callee) (s : String) (f : String) (vs : List Value)
    (h1 : (f = "split") = False := by simp) (h2 : (f = "chars") = False := by simp)
    (hb : isBuiltinMethod "String" f = true := by decide) (h3 : (f = "dup") = False := by simp)
    (h4 : (f = "%str_new") = False := by simp) (h5 : strArrNames.contains f = false := by decide)
    (h6 : reHashArgs f vs = false := by simp) (h7 : (f = "gsub") = False := by simp)
    (hr : strArgRefs f vs = false := by simp [strArgRefs]) :
    dispatch call (.str s) f vs c st = liftE st (evalSend c.mode (.str s) f vs) :=
  dispatchO_str _ _ _ _ _ _ h1 h2 hb h3 h4 h5 h6 h7 hr
/-- 引数が1つでない `gsub`（置き換える文字列つきなど）は、ほかの組み込みのメソッドと同じ。 -/
theorem dispatch_str_gsub (call : Callee) (s : String) (vs : List Value) (hv : vs.length ≠ 1)
    (h6 : reHashArgs "gsub" vs = false := by simp)
    (hr : strArgRefs "gsub" vs = false := by simp [strArgRefs]) :
    dispatch call (.str s) "gsub" vs c st = liftE st (evalSend c.mode (.str s) "gsub" vs) := by
  simp only [dispatch, dispatchO, primSendO, Value.className, hr, h6, hv, and_false, or_self,
    Bool.false_eq_true, ite_false, ite_true, show isBuiltinMethod "String" "gsub" = true by decide,
    show strArrNames.contains "gsub" = false by decide]
  simp
/-- 配列を作る String のメソッド（`split`・`chars`）。 -/
theorem dispatch_str_alloc (call : Callee) (s : String) (f : String) (vs : List Value)
    (hf : f = "split" ∨ f = "chars" := by simp) (hr : strArgRefs f vs = false := by simp [strArgRefs]) :
    dispatch call (.str s) f vs c st = strAllocO s f vs st c.mode := dispatchO_str_alloc _ _ _ _ _ _ hf hr

/-- レシーバが値オブジェクトなら、クラスのメソッド `C#f` をレシーバを1つ目の引数にして呼ぶ。 -/
theorem dispatch_obj (call : Callee) (cls : String) (fs : List (String × Value)) {f : String}
    (hf : (f = "initialize") = False) (vs : List Value) (ha : (f = "%alloc") = False := by decide) :
    dispatch call (.obj cls fs) f vs c st = call (methodKey cls f) (.obj cls fs :: vs) c st := by
  simp [dispatch, dispatchO, hf, allocName, ha]

/-- 二項演算（左辺がヒープのオブジェクトでも文字列の値でもないとき。左辺が `.int` などの形なら `ha`・`hs` は自動で示す）。 -/
theorem binop_run (op : BinOp) (a b : Value) (ha : ∀ cls x, a ≠ .ref cls x)
    (hs : ∀ x, a ≠ .str x := by intro _ h; cases h) :
    binop op a b c st = liftE st (evalBinOp c.mode op a b) := by
  cases a <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hs _)

/-! 左辺の形ごとの二項演算（`rubym` に入れる。左辺がヒープのオブジェクトでなければ `evalBinOp` そのもの） -/
theorem binop_int (op : BinOp) (n : Int) (b : Value) : binop op (.int n) b c st = liftE st (evalBinOp c.mode op (.int n) b) := rfl
theorem binop_bool (op : BinOp) (x : Bool) (b : Value) :
    binop op (.bool x) b c st = liftE st (evalBinOp c.mode op (.bool x) b) := rfl
theorem binop_nil (op : BinOp) (b : Value) : binop op .nil b c st = liftE st (evalBinOp c.mode op .nil b) := rfl
/-- 値 `a` が String の参照でない。`binop_str`・`binop_r_int`・`binop_r_str` を simp で使うとき、値の形からインスタンスで決まる。
String の参照は、バイト列の String かもしれないので `strBinO` で計算する（`binop_str_sref`・`binop_sref_int`・`binop_sref_str`。
docs/decisions/2026-12-24-byte-literals.md）。 -/
class NoStrRef (a : Value) : Prop where
  h : ∀ y, a ≠ .ref "String" y

instance (n : Int) : NoStrRef (.int n) := ⟨by simp⟩
instance (x : Float.Model) : NoStrRef (.float x) := ⟨by simp⟩
instance (x : String) : NoStrRef (.str x) := ⟨by simp⟩
instance (x : String) : NoStrRef (.sym x) := ⟨by simp⟩
instance (x : Bool) : NoStrRef (.bool x) := ⟨by simp⟩
instance : NoStrRef .nil := ⟨by simp⟩
instance (c : String) (fs : List (String × Value)) : NoStrRef (.obj c fs) := ⟨by simp⟩
instance (x y : Int) (e : Bool) : NoStrRef (.range x y e) := ⟨by simp⟩
instance (x y : RangeEnd) (e : Bool) : NoStrRef (.frange x y e) := ⟨by simp⟩
instance (x m : String) (r : Value) : NoStrRef (.exc x m r) := ⟨by simp⟩
instance (b : Nat) : NoStrRef (.ref "Array" b) := ⟨by simp⟩
instance (b : Nat) : NoStrRef (.ref "Hash" b) := ⟨by simp⟩
instance (s : String) (i : Int) : NoStrRef (strIndex s i) := ⟨by unfold strIndex; intro y; dsimp only; repeat' split; all_goals simp⟩

theorem binop_str (op : BinOp) (x : String) (b : Value) [hb : NoStrRef b] :
    binop op (.str x) b c st = liftE st (evalBinOp c.mode op (.str x) (strDeref st.heap b)) := by
  cases b <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; exact absurd rfl (hb.h y)
  · simp [binop, binopO, hd, strDeref, Value.isStrRef]
/-- 右辺が書き換えできる String なら、中身の文字列にしてから計算する（`"a" == s`）。バイト列の String なら `byteBinO`。 -/
theorem binop_str_sref (op : BinOp) (x : String) (y : Nat) :
    binop op (.str x) (.ref "String" y) c st = strBinO c.mode op (.str x) (strDeref st.heap (.ref "String" y)) st := rfl
theorem binop_sref_int (op : BinOp) (y : Nat) (n : Int) :
    binop op (.ref "String" y) (.int n) c st = strBinO c.mode op (strDeref st.heap (.ref "String" y)) (.int n) st := rfl
theorem binop_sref_str (op : BinOp) (y : Nat) (x : String) :
    binop op (.ref "String" y) (.str x) c st = strBinO c.mode op (strDeref st.heap (.ref "String" y)) (.str x) st := rfl
theorem binop_float (op : BinOp) (x : Float.Model) (b : Value) :
    binop op (.float x) b c st = liftE st (evalBinOp c.mode op (.float x) b) := rfl
theorem binop_obj (op : BinOp) (cls : String) (fs : List (String × Value)) (b : Value) :
    binop op (.obj cls fs) b c st = liftE st (evalBinOp c.mode op (.obj cls fs) b) := rfl
theorem binop_range (op : BinOp) (x y : Int) (e : Bool) (b : Value) :
    binop op (.range x y e) b c st = liftE st (evalBinOp c.mode op (.range x y e) b) := rfl
theorem binop_sym (op : BinOp) (x : String) (b : Value) :
    binop op (.sym x) b c st = liftE st (evalBinOp c.mode op (.sym x) b) := rfl
theorem binop_exc (op : BinOp) (x m : String) (r b : Value) :
    binop op (.exc x m r) b c st = liftE st (evalBinOp c.mode op (.exc x m r) b) := rfl
/-- 二項演算 `a op b` が配列の `*`（`arrTimesO`・`arrTimesStrO`。docs/decisions/2026-12-12-array-methods.md）でない:
`op` が `*` でないか、`a` が配列の参照でない。`binop_r_int`・`binop_r_str` を simp で使うとき、具体的な `op` か `a` から
インスタンスで決まる。 -/
class NoArrMul (op : BinOp) (a : Value) : Prop where
  h : ∀ y, a = .ref "Array" y → op ≠ .mul

instance (a : Value) : NoArrMul .add a := ⟨by simp⟩
instance (a : Value) : NoArrMul .sub a := ⟨by simp⟩
instance (a : Value) : NoArrMul .div a := ⟨by simp⟩
instance (a : Value) : NoArrMul .mod a := ⟨by simp⟩
instance (a : Value) : NoArrMul .lt a := ⟨by simp⟩
instance (a : Value) : NoArrMul .le a := ⟨by simp⟩
instance (a : Value) : NoArrMul .gt a := ⟨by simp⟩
instance (a : Value) : NoArrMul .ge a := ⟨by simp⟩
instance (a : Value) : NoArrMul .eq a := ⟨by simp⟩
instance (a : Value) : NoArrMul .ne a := ⟨by simp⟩
instance (op : BinOp) (n : Int) : NoArrMul op (.int n) := ⟨by simp⟩
instance (op : BinOp) (x : Float.Model) : NoArrMul op (.float x) := ⟨by simp⟩
instance (op : BinOp) (x : String) : NoArrMul op (.str x) := ⟨by simp⟩
instance (op : BinOp) (x : String) : NoArrMul op (.sym x) := ⟨by simp⟩
instance (op : BinOp) (x : Bool) : NoArrMul op (.bool x) := ⟨by simp⟩
instance (op : BinOp) : NoArrMul op .nil := ⟨by simp⟩
instance (op : BinOp) (c : String) (fs : List (String × Value)) : NoArrMul op (.obj c fs) := ⟨by simp⟩
instance (op : BinOp) (x y : Int) (e : Bool) : NoArrMul op (.range x y e) := ⟨by simp⟩
instance (op : BinOp) (x y : RangeEnd) (e : Bool) : NoArrMul op (.frange x y e) := ⟨by simp⟩
instance (op : BinOp) (x m : String) (r : Value) : NoArrMul op (.exc x m r) := ⟨by simp⟩
instance (op : BinOp) (b : Nat) : NoArrMul op (.ref "String" b) := ⟨by simp⟩

/-- 左辺がヒープのオブジェクトで、右辺がそうでなければ `evalBinOp`（`x == nil` など）。 -/
theorem binop_ref_nonref (op : BinOp) (cls : String) (a : Nat) (b : Value) (hb : ∀ d y, b ≠ .ref d y)
    (hs : (cls = "String") = False := by simp) (hm : cls = "Array" → op ≠ .mul := by simp) :
    binop op (.ref cls a) b c st = liftE st (evalBinOp c.mode op (.ref cls a) b) := by
  have hm' : ¬ (op = .mul ∧ cls = "Array") := fun ⟨h1, h2⟩ => hm h2 h1
  cases b <;> first | exact absurd rfl (hb _ _) | (simp [binop, binopO, hs, hm']; done) |
    (simp [binop, binopO, hs]; exact fun h1 _ h2 => absurd ⟨h1, h2⟩ hm')
theorem binop_ref_nil (op : BinOp) (cls : String) (a : Nat) :
    binop op (.ref cls a) .nil c st = liftE st (evalBinOp c.mode op (.ref cls a) .nil) := rfl
/-- 右辺の形ごと（左辺は何でもよい。右辺が文字列なら、左辺の書き換えできる String は中身の文字列にする） -/
theorem binop_r_nil (op : BinOp) (a : Value) : binop op a .nil c st = liftE st (evalBinOp c.mode op a .nil) := by
  cases a <;> rfl
theorem binop_r_int (op : BinOp) (a : Value) (n : Int) [hm : NoArrMul op a] [ha : NoStrRef a] :
    binop op a (.int n) c st = liftE st (evalBinOp c.mode op (strDeref st.heap a) (.int n)) := by
  cases a <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; exact absurd rfl (ha.h y)
  · have hm' : ¬ (op = .mul ∧ d = "Array") := fun ⟨h1, h2⟩ => hm.h y (by rw [h2]) h1
    simp [binop, binopO, hd, strDeref, Value.isStrRef, hm']
theorem binop_r_str (op : BinOp) (a : Value) (x : String) [hm : NoArrMul op a] [ha : NoStrRef a] :
    binop op a (.str x) c st = liftE st (evalBinOp c.mode op (strDeref st.heap a) (.str x)) := by
  cases a <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; exact absurd rfl (ha.h y)
  · have hm' : ¬ (op = .mul ∧ d = "Array") := fun ⟨h1, h2⟩ => hm.h y (by rw [h2]) h1
    simp [binop, binopO, hd, strDeref, Value.isStrRef, hm']
/-! 値の形がまだ決まらないとき（`binop_r_int` などのインスタンスが見つからないとき）は `strBinO` のままにし、形が決まったら
`evalBinOp` にする。 -/

theorem binop_r_int_any (op : BinOp) (a : Value) (n : Int) [hm : NoArrMul op a] :
    binop op a (.int n) c st = strBinO c.mode op (strDeref st.heap a) (.int n) st := by
  cases a <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; rfl
  · have hm' : ¬ (op = .mul ∧ d = "Array") := fun ⟨h1, h2⟩ => hm.h y (by rw [h2]) h1
    simp [binop, binopO, hd, strDeref, Value.isStrRef, hm', strBinO, byteBinO, isByteRef]
theorem binop_r_str_any (op : BinOp) (a : Value) (x : String) [hm : NoArrMul op a] :
    binop op a (.str x) c st = strBinO c.mode op (strDeref st.heap a) (.str x) st := by
  cases a <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; rfl
  · have hm' : ¬ (op = .mul ∧ d = "Array") := fun ⟨h1, h2⟩ => hm.h y (by rw [h2]) h1
    simp [binop, binopO, hd, strDeref, Value.isStrRef, hm', strBinO, byteBinO, isByteRef]
theorem binop_str_any (op : BinOp) (x : String) (b : Value) :
    binop op (.str x) b c st = strBinO c.mode op (.str x) (strDeref st.heap b) st := by
  cases b <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; rfl
  · simp [binop, binopO, hd, strDeref, Value.isStrRef, strBinO, byteBinO, isByteRef]

theorem isByteRef_of_noStrRef (h : Heap) (a : Value) [ha : NoStrRef a] : isByteRef h a = false := by
  unfold isByteRef
  split
  · exact absurd rfl (ha.h _)
  · rfl
theorem strDeref_of_noStrRef (h : Heap) (a : Value) [ha : NoStrRef a] : strDeref h a = a := by
  refine strDeref_of_isStrRef ?_
  cases a <;> try rfl
  rename_i d y
  by_cases hd : d = "String"
  · subst hd; exact absurd rfl (ha.h y)
  · simp [Value.isStrRef, hd]

theorem strBinO_of_noStrRef (mode : IntMode) (op : BinOp) (a b : Value) [NoStrRef a] [NoStrRef b] :
    strBinO mode op a b st = liftE st (evalBinOp mode op a b) := by
  unfold strBinO
  split
  · rfl
  · simp [byteBinO, isByteRef_of_noStrRef]
@[simp] theorem strBinO_deref_int (mode : IntMode) (op : BinOp) (a : Value) (n : Int) [NoStrRef a] :
    strBinO mode op (strDeref st.heap a) (.int n) st = liftE st (evalBinOp mode op a (.int n)) := by
  rw [strDeref_of_noStrRef, strBinO_of_noStrRef]
@[simp] theorem strBinO_int (mode : IntMode) (op : BinOp) (a : Value) (n : Int) [NoStrRef a] :
    strBinO mode op a (.int n) st = liftE st (evalBinOp mode op a (.int n)) := strBinO_of_noStrRef mode op a _
@[simp] theorem strBinO_deref_str (mode : IntMode) (op : BinOp) (a : Value) (x : String) [NoStrRef a] :
    strBinO mode op (strDeref st.heap a) (.str x) st = liftE st (evalBinOp mode op a (.str x)) := by
  rw [strDeref_of_noStrRef, strBinO_of_noStrRef]
@[simp] theorem strBinO_r_str (mode : IntMode) (op : BinOp) (a : Value) (x : String) [NoStrRef a] :
    strBinO mode op a (.str x) st = liftE st (evalBinOp mode op a (.str x)) := strBinO_of_noStrRef mode op a _
@[simp] theorem strBinO_l_str_deref (mode : IntMode) (op : BinOp) (x : String) (b : Value) [NoStrRef b] :
    strBinO mode op (.str x) (strDeref st.heap b) st = liftE st (evalBinOp mode op (.str x) b) := by
  rw [strDeref_of_noStrRef, strBinO_of_noStrRef]
theorem binop_r_bool (op : BinOp) (a : Value) (x : Bool) :
    binop op a (.bool x) c st = liftE st (evalBinOp c.mode op a (.bool x)) := by
  cases a <;> rfl

/-! 二項演算の呼び出し `binopM`。Comparable を include したクラスのオブジェクトがかかわらなければ `binop` と同じ -/
theorem binopM_eq_binop (call : Callee) (op : BinOp) (a b : Value)
    (h : binopD c.mode (fun g ws s => call g ws c s) op a b st = binopO c.mode op a b st) :
    binopM call op a b c st = binop op a b c st := h
/-- 左辺が数でもヒープのオブジェクトでもなければ `binop`。 -/
theorem binopM_run (call : Callee) (op : BinOp) (a b : Value) (ha : ∀ cls x, a ≠ .ref cls x)
    (hi : ∀ n, a ≠ .int n) (hf : ∀ x, a ≠ .float x) (ho : ∀ cls fs, a ≠ .obj cls fs := by intro _ _ h; cases h) :
    binopM call op a b c st = binop op a b c st := by
  cases a <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hi _) | exact absurd rfl (hf _) | exact absurd rfl (ho _ _)
/-- 左辺が数で、右辺がヒープのオブジェクトでも値オブジェクト（Rational・Complex は右辺のメソッドを呼ぶ）でもなければ `binop`。 -/
theorem binopM_int (call : Callee) (op : BinOp) (n : Int) (b : Value) (hb : ∀ d y, b ≠ .ref d y)
    (ho : ∀ d fs, b ≠ .obj d fs := by intro _ _ h; cases h) :
    binopM call op (.int n) b c st = binop op (.int n) b c st := by
  cases b <;> first | (cases op <;> rfl) | exact absurd rfl (hb _ _) | exact absurd rfl (ho _ _)
theorem binopM_float (call : Callee) (op : BinOp) (x : Float.Model) (b : Value) (hb : ∀ d y, b ≠ .ref d y)
    (ho : ∀ d fs, b ≠ .obj d fs := by intro _ _ h; cases h) :
    binopM call op (.float x) b c st = binop op (.float x) b c st := by
  cases b <;> first | (cases op <;> rfl) | exact absurd rfl (hb _ _) | exact absurd rfl (ho _ _)
/-- 左辺が数で、演算子が `==`・`!=` でなく、右辺が値オブジェクトでなければ `binop`。 -/
theorem binopM_int_noeq (call : Callee) (op : BinOp) (n : Int) (b : Value) (h1 : (op = .eq) = False) (h2 : (op = .ne) = False)
    (ho : ∀ d fs, b ≠ .obj d fs := by intro _ _ h; cases h) :
    binopM call op (.int n) b c st = binop op (.int n) b c st := by
  cases b <;> first | exact absurd rfl (ho _ _) | (cases op <;> simp at h1 h2 <;> rfl)
theorem binopM_bool (call : Callee) (op : BinOp) (x : Bool) (b : Value) : binopM call op (.bool x) b c st = binop op (.bool x) b c st := rfl
theorem binopM_nil (call : Callee) (op : BinOp) (b : Value) : binopM call op .nil b c st = binop op .nil b c st := rfl
theorem binopM_str (call : Callee) (op : BinOp) (x : String) (b : Value) : binopM call op (.str x) b c st = binop op (.str x) b c st := rfl
/-- 左辺が Rational・Complex でない値オブジェクトなら `binop`（docs/decisions/2026-12-15-rational-complex.md）。 -/
theorem binopM_obj (call : Callee) (op : BinOp) (cls : String) (fs : List (String × Value)) (b : Value)
    (hc : (cls = "Rational" ∨ cls = "Complex" ∨ cls = "Time") = False := by simp) :
    binopM call op (.obj cls fs) b c st = binop op (.obj cls fs) b c st := by
  simp only [binopM, binopD, hc, ite_false]; rfl
theorem binopM_range (call : Callee) (op : BinOp) (x y : Int) (e : Bool) (b : Value) :
    binopM call op (.range x y e) b c st = binop op (.range x y e) b c st := rfl
theorem binopM_sym (call : Callee) (op : BinOp) (x : String) (b : Value) : binopM call op (.sym x) b c st = binop op (.sym x) b c st := rfl
theorem binopM_exc (call : Callee) (op : BinOp) (x m : String) (r b : Value) :
    binopM call op (.exc x m r) b c st = binop op (.exc x m r) b c st := rfl
/-- 左辺が Set でないヒープのオブジェクトの `binopD`（Set は `Set#+` などを呼ぶ。docs/decisions/2026-12-14-set.md）。 -/
theorem binopD_ref_ne (mode : IntMode) (inv : String → List Value → St → Outcome Value) (op : BinOp) (cls : String)
    (a : Nat) (w : Value) (st : St) (hs : cls ≠ "Set") :
    binopD mode inv op (.ref cls a) w st =
    (match op.cmpName? with
    | some f =>
      if cmpClassH st.heap cls then
        match op, w with
        | .eq, .ref _ b => 
          if a = b then (if definesH st.heap cls "==" then ownSelfEqO inv cls (.ref cls a) st else (.ok (.bool true), st))
          else inv (methodKey cls f) [.ref cls a, w] st
        | _, _ => inv (methodKey cls f) [.ref cls a, w] st
      else binopO mode op (.ref cls a) w st
    | none => binopO mode op (.ref cls a) w st) := by
  unfold binopD
  split
  · rename_i heq; cases heq; exact absurd rfl hs
  · rename_i heq; cases heq
  · rename_i c' a' hne heq
    cases heq
    rfl
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · simp_all

/-- 左辺が Comparable を include していないクラスのオブジェクトなら `binop`。 -/
theorem binopM_ref (call : Callee) (op : BinOp) (cls : String) (a : Nat) (b : Value) (h : cmpClassH st.heap cls = false)
    (hs : cls ≠ "Set") :
    binopM call op (.ref cls a) b c st = binop op (.ref cls a) b c st := by
  simp only [binopM, binopD_ref_ne _ _ _ _ _ _ _ hs, h, Bool.false_eq_true, ite_false]
  split <;> rfl
/-- 左辺がヒープのオブジェクトで、演算子が比較でなければ `binop`。 -/
theorem binopM_ref_arith (call : Callee) (op : BinOp) (cls : String) (a : Nat) (b : Value) (h : op.cmpName? = none)
    (hs : cls ≠ "Set") :
    binopM call op (.ref cls a) b c st = binop op (.ref cls a) b c st := by
  simp only [binopM, binopD_ref_ne _ _ _ _ _ _ _ hs, h]; rfl
/-- 右辺の形ごと（左辺が数でも、右辺がオブジェクトでなければ `binop`）。 -/
theorem binopM_r_int (call : Callee) (op : BinOp) (a : Value) (n : Int) (ha : ∀ cls x, a ≠ .ref cls x)
    (ho : ∀ cls fs, a ≠ .obj cls fs := by intro _ _ h; cases h) :
    binopM call op a (.int n) c st = binop op a (.int n) c st := by
  cases a <;> first | (cases op <;> rfl) | exact absurd rfl (ha _ _) | exact absurd rfl (ho _ _)
/-- Comparable を include したクラスのオブジェクトの比較は、クラスのメソッドを呼ぶ。 -/
theorem binopM_cmp (call : Callee) (op : BinOp) (cls : String) (a : Nat) (b : Value) (f : String)
    (hf : op.cmpName? = some f) (h : cmpClassH st.heap cls = true) (hne : op = .eq → ∀ d, b ≠ .ref d a)
    (hs : cls ≠ "Set") :
    binopM call op (.ref cls a) b c st = call (methodKey cls f) [.ref cls a, b] c st := by
  simp only [binopM, binopD_ref_ne _ _ _ _ _ _ _ hs, hf, h, ite_true]
  cases op <;> try rfl
  cases b <;> try rfl
  rename_i d y
  have : a ≠ y := fun hy => hne rfl d (by rw [hy])
  simp only [this, ite_false]

theorem liftE_ok (a : α) : liftE st (.ok a) = (.ok a, st) := rfl
theorem liftE_error (e : Error) : liftE st (.error e : Except Error α) = (.error e, st) := rfl

/-- 整数同士の二項演算を、結果が収まるときに計算する。 -/
theorem evalBinOp_add {m : IntMode} {a b : Int} (h : Fits m (a + b)) :
    evalBinOp m .add (.int a) (.int b) = .ok (.int (a + b)) := checkArgs_of_fits h _ _
theorem evalBinOp_sub {m : IntMode} {a b : Int} (h : Fits m (a - b)) :
    evalBinOp m .sub (.int a) (.int b) = .ok (.int (a - b)) := checkArgs_of_fits h _ _
theorem evalBinOp_mul {m : IntMode} {a b : Int} (h : Fits m (a * b)) :
    evalBinOp m .mul (.int a) (.int b) = .ok (.int (a * b)) := checkArgs_of_fits h _ _
theorem evalBinOp_div {m : IntMode} {a b : Int} (hb : b ≠ 0) (h : Fits m (a.fdiv b)) :
    evalBinOp m .div (.int a) (.int b) = .ok (.int (a.fdiv b)) := by
  simp [evalBinOp, intBinOp, hb, checkArgs_of_fits h]
theorem evalBinOp_mod {m : IntMode} {a b : Int} (hb : b ≠ 0) (h : Fits m (a.fmod b)) :
    evalBinOp m .mod (.int a) (.int b) = .ok (.int (a.fmod b)) := by
  simp [evalBinOp, intBinOp, hb, checkArgs_of_fits h]
theorem evalBinOp_lt {m : IntMode} {a b : Int} : evalBinOp m .lt (.int a) (.int b) = .ok (.bool (decide (a < b))) := rfl
theorem evalBinOp_le {m : IntMode} {a b : Int} : evalBinOp m .le (.int a) (.int b) = .ok (.bool (decide (a ≤ b))) := rfl
theorem evalBinOp_eq {m : IntMode} {a b : Int} : evalBinOp m .eq (.int a) (.int b) = .ok (.bool (decide (a = b))) := rfl
theorem evalBinOp_ne {m : IntMode} {a b : Int} : evalBinOp m .ne (.int a) (.int b) = .ok (.bool (decide (a ≠ b))) := rfl

@[simp] theorem truthy_bool (b : Bool) : (Value.bool b).truthy = b := by cases b <;> rfl
@[simp] theorem truthy_int (n : Int) : (Value.int n).truthy = true := rfl
@[simp] theorem truthy_nil : Value.nil.truthy = false := rfl

end Run

/-! ## ローカル変数 -/

theorem Env.lookup_set_self (env : Env) (x : String) (v : Value) : (env.set x v).lookup x = v := by
  simp [Env.set, Env.lookup]

theorem Env.lookup_set_of_ne (env : Env) {x y : String} (v : Value) (h : y ≠ x) :
    (env.set x v).lookup y = env.lookup y := by
  have hy : (y == x) = false := by simp [h]
  simp only [Env.set, Env.lookup, List.lookup, hy]
  congr 1
  induction env with
  | nil => rfl
  | cons p env ih =>
    obtain ⟨z, w⟩ := p
    by_cases hz : z = x
    · subst hz
      have hyz : (y == z) = false := by simp [h]
      simp [List.filter, List.lookup, hyz, ih]
    · have hz' : (z != x) = true := by simp [hz]
      simp only [List.filter, hz', List.lookup]
      split <;> simp_all

theorem lookup_map_put (env : Env) (x y : String) (v : Value) :
    List.lookup y (env.map (fun p => if (p.1 == x) = true then (x, v) else p)) =
      if y = x then (if env.any (·.1 == x) then some v else none) else List.lookup y env := by
  induction env with
  | nil => simp [List.lookup]
  | cons p env ih =>
    obtain ⟨z, w⟩ := p
    by_cases hz : z = x
    · subst hz
      by_cases hy : y = z
      · simp [List.lookup, hy]
      · have hy' : (y == z) = false := by simp [hy]
        simp only [List.map_cons, beq_self_eq_true, if_true, List.lookup, hy', ih, hy, if_false]
    · have hz' : (z == x) = false := by simp [hz]
      simp only [List.map_cons, hz', Bool.false_eq_true, if_false, List.lookup, List.any_cons, Bool.false_or, ih]
      by_cases hy : y = z
      · subst hy; simp [hz]
      · have hy' : (y == z) = false := by simp [hy]
        simp [hy']

/-- インスタンス変数の表の更新（`Env.put`。docs/decisions/2026-12-19-user-inspect.md）: 名前ごとの値は `Env.set` と同じ。 -/
theorem Env.lookup_put (env : Env) (x y : String) (v : Value) :
    (env.put x v).lookup y = if y = x then v else env.lookup y := by
  by_cases hx : env.any (·.1 == x) = true
  · simp only [Env.put, Env.lookup, hx, if_true, lookup_map_put]
    by_cases hy : y = x <;> simp [hy]
  · simp only [Env.put, Env.lookup, hx, Bool.false_eq_true, if_false]
    by_cases hy : y = x
    · simp [List.lookup, hy]
    · have hy' : (y == x) = false := by simp [hy]
      simp [List.lookup, hy, hy']

theorem Env.lookup_put_self (env : Env) (x : String) (v : Value) : (env.put x v).lookup x = v := by
  simp [Env.lookup_put]

theorem Env.lookup_put_of_ne (env : Env) {x y : String} (v : Value) (h : y ≠ x) :
    (env.put x v).lookup y = env.lookup y := by
  simp [Env.lookup_put, h]

/-- 表にない名前を足すときは `Env.set` と同じ（先頭に足す）。 -/
theorem Env.put_of_not_mem (env : Env) {x : String} (v : Value) (h : env.any (·.1 == x) = false) :
    env.put x v = env.set x v := by
  simp only [Env.put, h, Bool.false_eq_true, if_false, Env.set]
  congr 1
  symm
  rw [List.filter_eq_self]
  intro p hp
  have := List.any_eq_false.1 h p hp
  simpa using this

/-! ## while -/

/-- **while の不変条件**: 不変条件 `P` のもとで、条件の計算が成功し、真なら本体が成功して `P` を保ち、
減っていく量 `μ` が減り、偽なら `Q` が成り立つ。このとき、上限 `i` が `μ` より大きければ、
while は nil を返して `Q` が成り立つ状態で終わる。 -/
theorem whileLoop_of_inv {cond body : RubyM Value} {c : Ctx} (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true → ∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∧
      (vc.truthy = false → Q s1)) :
    ∀ i s, P s → μ s < i → ∃ s', whileLoop cond body c i s = (.ok .nil, s') ∧ Q s'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, s, hp, hμ => by
    obtain ⟨vc, s1, hc, ht, hf⟩ := hstep s hp
    rw [whileLoop_succ, hc, bindO_ok]
    cases hv : vc.truthy
    · exact ⟨s1, by simp, hf hv⟩
    · obtain ⟨v, s2, hb, hp2, hμ2⟩ := ht hv
      simp only [ite_true, hb]
      exact whileLoop_of_inv P Q μ hstep i s2 hp2 (by omega)

/-- `whileM` 版（上限は文脈の fuel）。 -/
theorem whileM_of_inv {cond body : RubyM Value} {c : Ctx} (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true → ∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∧
      (vc.truthy = false → Q s1))
    {s : St} (hp : P s) (hμ : μ s < c.fuel) :
    ∃ v s', whileM cond body c s = (.ok v, s') ∧ v = .nil ∧ Q s' := by
  obtain ⟨s', h, hq⟩ := whileLoop_of_inv P Q μ hstep c.fuel s hp hμ
  exact ⟨.nil, s', h, rfl, hq⟩

/-- `generalize hW : whileM _ _ c _ = W` で取り出した while に、不変条件を当てる。 -/
theorem whileM_inv_eq {cond body : RubyM Value} {c : Ctx} {s : St} {W : Outcome Value}
    (hW : whileM cond body c s = W) (P Q : St → Prop) (μ : St → Nat)
    (hstep : ∀ s, P s → ∃ vc s1, cond c s = (.ok vc, s1) ∧
      (vc.truthy = true → ∃ v s2, body c s1 = (.ok v, s2) ∧ P s2 ∧ μ s2 < μ s) ∧
      (vc.truthy = false → Q s1))
    (hp : P s) (hμ : μ s < c.fuel) : ∃ s', W = (.ok .nil, s') ∧ Q s' := by
  obtain ⟨_, s', h, rfl, hq⟩ := whileM_of_inv P Q μ hstep hp hμ
  exact ⟨s', hW ▸ h, hq⟩

/-- 前半が成功して性質 `P` を満たし、`P` を満たす結果からは後半が `R` になるなら、全体は `R`。
`refine bindO_of_ok ?_ ?_` で、前半（たとえば while）を別に示すときに使う。 -/
theorem bindO_of_ok {x : Outcome α} {K : α → St → Outcome β} {R : Outcome β} (P : α → St → Prop)
    (hx : ∃ a s', x = (.ok a, s') ∧ P a s') (hk : ∀ a s', P a s' → K a s' = R) : bindO x K = R := by
  obtain ⟨a, s', hx, hp⟩ := hx
  rw [hx, bindO_ok]
  exact hk a s' hp

/-! ## ブロックつきの呼び出し -/

/-! ## 組み込みのメソッドの呼び出しか

Array・Range・Hash の Enumerable のメソッド（`enumFallback`）は Enumerable の本体を呼ぶ。
`dispatch_array`・`sendBlock_array` などの補題は、呼ぶのが組み込みのメソッドであること（`EnumBuiltin`）を前提にする。
前提は型クラスにして、意味論が組み込みとして扱う名前ごとにインスタンスを置く（`rw`・`simp` がメソッド名を決めた後に探す）。 -/

/-- クラス `c` のメソッド `f`（`b` はブロックつきか）の呼び出しが、Enumerable の本体でなく組み込みのメソッドになる。 -/
class EnumBuiltin (c f : String) (b : Bool) : Prop where
  ok : enumFallback c f b = false
  /-- 配列のブロックなしの呼び出しなら、要素の種類で道を選ぶ `min`・`max`・`sort` など（`aryObjSendO`）でも、要素の `==` を呼びうる
  `include?` など（`arrSearchO`。`dispatch_array_search` を使う）でもない -/
  plain : c = "Array" → b = false → ¬(f = "min" ∨ f = "max" ∨ f = "sort" ∨ f = "sort!" ∨ f = "%sort_by" ∨ f = "%obj_cmp") ∧
    isArrSearch f = false

/-- Hash へのブロックつきの呼び出しで、ブロック `b` と名前 `f` から、呼ぶ名前が替わらない（`pairBlockName`）。
引数が1つでないブロックと、組の配列を渡すかどうかで違いが出ない名前（docs/decisions/2026-12-12-hash-one-param-block.md）。 -/
class PairKeep (b : Block) (f : String) : Prop where
  ok : ∀ v, pairBlockName b.ps v f = f

theorem pairKeep_of_ne {b : Block} {f : String} (h : ∀ p, b.ps ≠ [p]) : PairKeep b f := ⟨fun v => pairBlockName_of_ne v f h⟩

instance : PairKeep (blockM [] ls body) f := pairKeep_of_ne (by simp [blockM])
instance : PairKeep (blockM (p :: q :: r) ls body) f := pairKeep_of_ne (by simp [blockM])
instance : PairKeep (blockM [p] ls body) "%each_assoc" := ⟨fun v => by unfold pairBlockName pairRename; split <;> simp_all [blockM]⟩
instance : PairKeep (blockM [p] ls body) enumAssocEach :=
  ⟨fun v => by unfold pairBlockName pairRename; split <;> simp_all [blockM, enumAssocEach]⟩

instance : EnumBuiltin "Array" "<<" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "[]" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "[]=" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "empty?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "first" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "inspect" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "join" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "last" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "length" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "pop" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "push" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "reverse" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "size" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "sum" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "to_s" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "count" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "each" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "each_slice" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "each_with_index" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "each_with_object" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "filter" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "inject" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "map" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "reduce" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "reject" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "select" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Array" "sum" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "[]" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "[]=" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "count" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "delete" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "empty?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "fetch" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "has_key?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "include?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "inspect" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "key?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "keys" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "length" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "member?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "size" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "to_s" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "values" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "count" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "each" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "each_pair" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "filter" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "map" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "reject" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "select" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Hash" "sum" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "===" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "count" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "cover?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "include?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "inspect" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "max" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "member?" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "min" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "sum" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "to_s" false := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "count" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "each" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "each_with_index" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "each_with_object" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "filter" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "inject" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "map" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "reduce" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "reject" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "select" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "step" true := ⟨by decide, by decide⟩
instance : EnumBuiltin "Range" "sum" true := ⟨by decide, by decide⟩

/-- 配列へのブロックつきの呼び出しは、組み込みのメソッド（`each` など）。 -/
theorem sendBlock_array (call : Callee) (a : Nat) (f : String) (vs : List Value) (blk : Block) (c : Ctx) (st : St)
    [hf : EnumBuiltin "Array" f true] :
    sendBlock call (.ref "Array" a) f vs blk c st = blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.ref "Array" a) f vs st := by
  simp [sendBlock, blockDispatchO, hf.ok, pairBlockName_ref (c := "Array") a f (by decide)]

/-- 整数へのブロックつきの呼び出しは、組み込みのメソッド（`times`）。 -/
theorem sendBlock_int (call : Callee) (n : Int) (f : String) (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.int n) f vs blk c st = blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.int n) f vs st := by
  simp only [sendBlock, pairBlockName_int]; rfl

/-! ## メソッド呼び出し -/

/-- メソッドの本体が、`return` を含む proc を書いていない（呼び出しの印を置かない）ことを示す。
具体的な本体なら `decide`、クラスのメソッドに直したものなら展開して示す。 -/
macro "no_proc_ret" : tactic =>
  `(tactic| first
    | decide
    | simp [ClassMember.toMethod, Expr.hasProcRet, Expr.hasProcRetList, *])

/-- メソッドに可変長引数 `*r` がないことを示す（docs/decisions/2026-12-16-rest-setter.md）。 -/
macro "no_rest" : tactic =>
  `(tactic| first
    | rfl
    | simp [ClassMember.toMethod, *])

/-- Proc の引数が `*r` の形でないこと。引数の名前が書いてあれば計算で確かめる。 -/
macro "no_proc_rest" : tactic => `(tactic| first | assumption | rfl | decide | simp [procRest?, charsAfter])

/-- `&` の後ろが Proc か nil なら、`Symbol#to_proc` を通らない。 -/
theorem invokeProcArgO_of_ok {mode : IntMode} {ms : Methods} {run : MethodDef → St → Outcome Value} {g : String} {pv : Value}
    {ws : List Value} {st : St} (hok : procArgOk pv = true) :
    invokeProcArgO mode ms run g (pv :: ws) st = invokeProcArgRefO mode ms run g (pv :: ws) st := by
  cases pv <;> first | rfl | simp [procArgOk] at hok

/-- 呼び出しを本体の実行に書き換える: 本体が値 `v` を返すなら、呼び出しも `v` を返し、ローカル変数は元に戻る。 -/
theorem table_call {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2))
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, invokeDefO, hf, hl, hb, hp, hr]

/-- 本体が出力をせずに値 `v` を返すなら、呼び出しは状態を変えずに `v` を返す。 -/
theorem table_call_pure {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} (st2 : St) {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2))
    (hout : st2.out = st.out) (hheap : st2.heap = st.heap := by rfl)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, st) := by
  rw [table_call hf hl hb hp hr]
  cases st; cases st2; simp_all

/-- 本体が例外で止まるなら、呼び出しも同じ例外で止まる（Ruby の例外 `.exc` で止まったときはローカル変数を戻す）。`return` でないこと（`he`。具体的な例外なら自動で示す）を
前提に足した（`return v` で止まった本体は、呼び出しとしては値 v を返す。`table_call_ret`）。 -/
theorem table_call_error {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {e : Error} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (.error e, st2))
    (he : ∀ v, e ≠ .ret v := by intro _ h; cases h)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2) := by
  rw [table_succ]
  cases e <;> simp_all [invokeO, invokeDefO, catchRetO]

/-- 本体が `return v` で止まるなら、呼び出しは値 v を返し、ローカル変数は元に戻る。 -/
theorem table_call_ret {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := m.params.zip vs } = (.error (.ret v), st2))
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, { st2 with env := st.env, frames := st.frames }) := by
  rw [table_succ]
  simp [invokeO, invokeDefO, hf, hl, hb, hp, hr]

/-! ## simp の集合 `rubym`（整理。`SimpAttr.lean`）

仕様の証明で毎回 `simp only [...]` に並べていた補題をまとめる。 -/

/-- 範囲の条件を、数字そのものなら `simp` が決められる形にする。 -/
theorem fits_iff {m : IntMode} {n : Int} :
    Fits m n ↔ m = .cruby ∨ (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) := Iff.rfl

theorem Env.lookup_nil (x : String) : Env.lookup [] x = .nil := rfl

theorem Env.lookup_cons (x y : String) (v : Value) (env : Env) :
    Env.lookup ((y, v) :: env) x = if x = y then v else env.lookup x := by
  by_cases h : x = y
  · subst h; simp [Env.lookup, List.lookup]
  · have : (x == y) = false := by simp [h]
    simp [Env.lookup, List.lookup, this, h]

theorem evalBinOp_gt {m : IntMode} {a b : Int} : evalBinOp m .gt (.int a) (.int b) = .ok (.bool (decide (a > b))) := rfl
theorem evalBinOp_ge {m : IntMode} {a b : Int} : evalBinOp m .ge (.int a) (.int b) = .ok (.bool (decide (a ≥ b))) := rfl

/-- `if` を、状態を渡した後の形にする（Lean のコードの `if` の枝を計算するため）。 -/
theorem RubyM.ite_run {p : Prop} [Decidable p] (a b : RubyM α) (c : Ctx) (st : St) :
    (if p then a else b) c st = if p then a c st else b c st := by
  split <;> rfl

theorem whileM_run (cond body : RubyM Value) (c : Ctx) (st : St) :
    whileM cond body c st = whileLoop cond body c c.fuel st := rfl

attribute [rubym low] binop_r_int_any binop_r_str_any binop_str_any
attribute [rubym] RubyM.bind_run RubyM.pure_run RubyM.ite_run bindO_ok bindO_error liftE_ok liftE_error
  lit_run var_run assign_run puts_run dispatch_int dispatch_bool dispatch_nil dispatch_str dispatch_obj binop_int binop_bool binop_nil binop_str binop_float binop_obj binop_range
  binop_sym binop_exc binop_ref_nil binop_r_nil binop_r_int binop_r_str binop_r_bool binop_str_sref binop_sref_int binop_sref_str strBinO_str strBinO_int strBinO_r_str strDeref_str strDeref_int strDeref_nil strDeref_bool
  strDeref_float strDeref_sym fits_iff
  binopM_bool binopM_nil binopM_str binopM_obj binopM_range binopM_sym binopM_exc binopM_int binopM_float binopM_r_int
  binopM_int_noeq
  evalBinOp_add evalBinOp_sub evalBinOp_mul evalBinOp_div evalBinOp_mod
  evalBinOp_lt evalBinOp_le evalBinOp_gt evalBinOp_ge evalBinOp_eq evalBinOp_ne
  truthy_bool truthy_int truthy_nil
  Env.lookup_nil Env.lookup_cons Env.lookup_set_self Env.lookup_set_of_ne
  List.zip_cons_cons List.zip_nil_left List.zip_nil_right
  Value.putsLine_int Value.putsLine_bool Value.putsLine_nil

/-! ## プログラム全体: メソッド定義の列と、呼び出しの `puts` の列 -/

/-- `def` を並べた後に、`puts f(n1, ..., nk)`（引数は整数リテラル）を並べたプログラム。 -/
def callsProgram (ds : List MethodDef) (calls : List (String × List Int)) : Program :=
  ds.map .defn ++ calls.map fun fx => .expr (.puts [.call fx.1 (fx.2.map Expr.int)])

/-- 引数は整数リテラルなので、`rescue`・`ensure` を持つかは `def` だけで決まる。 -/
theorem callsProgram_hasHandler (ds : List MethodDef) (calls : List (String × List Int)) :
    (callsProgram ds calls).hasHandler = ds.any MethodDef.hasHandler := by
  simp [callsProgram, Program.hasHandler, List.any_map, Function.comp_def, TopStmt.hasHandler, Expr.hasHandler,
    Expr.hasHandlerList, hasHandlerList_map_int]

/-- 値を順に1行ずつ出力して正常終了。 -/
def expectedLines (vs : List Value) : RunResult :=
  { stdout := String.join (vs.map fun v => v.putsLine ++ "\n"), error := none }

/-- 2つのリストの要素ごとの関係。 -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a b as bs} : R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- 名前がどれもトップレベルに定義できる（`topDefOk`）`def` の列は、順にメソッド表の先頭に入る。 -/
theorem denoteTop_defs (k : Nat) (ds : List MethodDef) (ms : Methods) (rest : Program) (hd : ds.all topDefOk = true) :
    denoteTop k ms (ds.map .defn ++ rest) = denoteTop k (ds.reverse ++ ms) rest := by
  induction ds generalizing ms with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd
    funext c st
    simp [denoteTop, hd.1, ih _ hd.2]

theorem denoteArgs_ints {call : Callee} {c : Ctx} {st : St} :
    ∀ (xs : List Int), (∀ x ∈ xs, Fits c.mode x) →
      denoteArgs call (xs.map Expr.int) c st = (.ok (xs.map Value.int), st)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, denoteArgs_cons, denote_int, evalLit_of_fits (h x (by simp)), liftE_ok,
      bindO_ok, denoteArgs_ints xs (fun y hy => h y (by simp [hy]))]

/-- 呼び出しが値を返し状態を変えないなら、`puts` の列は値を順に出力する。 -/
theorem denoteTop_calls (mode : IntMode) (ms : Methods) (k : Nat) :
    ∀ (calls : List (String × List Int)) (vs : List Value) (st : St),
      (∀ fx ∈ calls, ∀ x ∈ fx.2, Fits mode x) → (∀ v ∈ vs, v.isObj = false) →
      Forall₂ (fun (fx : String × List Int) v => ∀ st, table ms k fx.1 (fx.2.map Value.int) { mode := mode, fuel := k } st = (.ok v, st))
        calls vs →
      denoteTop k ms (calls.map fun fx => .expr (.puts [.call fx.1 (fx.2.map Expr.int)])) { mode := mode, fuel := k } st =
        (.ok (), { st with out := (vs.map (Value.putsLine · ++ "\n")).reverse ++ st.out })
  | [], [], st, _, _, .nil => by simp [denoteTop]
  | fx :: calls, v :: vs, st, hl, ho, .cons hv hr => by
    simp only [List.map_cons, denoteTop_expr, denote_puts, denoteArgs_cons, denote_call,
      denoteArgs_ints (c := { mode := mode, fuel := k }) fx.2 (hl fx (by simp)), bindO_ok, hv, denoteArgs_nil,
      puts_run (show [v].any Value.isObj = false by simp [ho v (by simp)])]
    rw [denoteTop_calls mode ms k calls vs _ (fun gx hg => hl gx (by simp [hg])) (fun w hw => ho w (by simp [hw])) hr]
    simp

/-- **呼び出しの列のプログラムの実行結果**: 各呼び出し `f(xs)` が（十分大きな深さで）値 `v` を返し状態を変えないなら、
`callsProgram ds calls` を意味論で実行すると、値を順に1行ずつ出力して正常終了する。
中身は一般の定理（`runDenote_correct`）で、Lean のコードについての事実を評価器の言葉にする。 -/
theorem callsProgram_correct (mode : IntMode) (ds : List MethodDef) (calls : List (String × List Int))
    (vs : List Value) (hl : ∀ fx ∈ calls, ∀ x ∈ fx.2, Fits mode x)
    (hv : ∃ N, ∀ k, N ≤ k →
      Forall₂ (fun (fx : String × List Int) v =>
        ∀ st, table ds.reverse k fx.1 (fx.2.map Value.int) { mode := mode, fuel := k } st = (.ok v, st)) calls vs)
    (ho : ∀ v ∈ vs, v.isObj = false := by simp) (hd : ds.all topDefOk = true := by decide +kernel)
    (hh : mode = .cruby ∨ ds.any MethodDef.hasHandler = false ∨ (callsProgram ds calls).hasBigLit = false := by
      first | exact .inr (.inl (by decide +kernel)) | exact .inr (.inr (by decide +kernel)) | exact .inl rfl) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel (callsProgram ds calls) = expectedLines vs := by
  refine (runDenote_correct mode _ _ (by simp [expectedLines])).2 ?_
  obtain ⟨N, hN⟩ := hv
  refine ⟨N, fun k hk => ?_⟩
  rw [← callsProgram_hasHandler ds calls, callsProgram] at hh
  rw [runDenote_eq, callsProgram, denoteTop_defs _ _ _ _ hd, List.append_nil,
    denoteTop_calls mode _ k calls vs _ hl ho (hN k hk)]
  simp only [toRunResult, RunResult.adjust_of_ok hh, expectedLines, St.stdout, List.reverse_reverse, Option.bind_none, ite_self,
    List.append_nil, Option.map_none]

end SpinelSem
