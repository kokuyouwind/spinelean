import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Frac
import SpinelSem.ObjectLemmas

/-!
# tests/programs/fraction.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Frac.Code.<メソッド名>`）と、
それが評価器と一致すること（`Frac.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Frac.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Frac

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fraction.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Frac.program =
      { stdout := "-3/2\n5/6\n3/2\n0/1\n7381/2520\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階3: 値オブジェクトを使う Ruby のプログラムの定理

`tests/programs/linked_list.rb`（不変な連結リスト）と `tests/programs/fraction.rb`（約分つきの分数）を Ruby のまま書き、
仕様をここで証明する。流れは段階1・2と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
-/

/-! ## 約分つきの分数（fraction.rb） -/

/-- 約分の仕様。 -/
def fracNorm (n d : Int) : Int × Int :=
  let n' := if d < 0 then -n else n
  let d' := if d < 0 then -d else d
  let g : Int := (Nat.gcd n'.natAbs d'.natAbs : Nat)
  (n'.fdiv g, d'.fdiv g)

/-- 既約で分母が正。 -/
def Reduced (p : Int × Int) : Prop := 0 < p.2 ∧ Nat.gcd p.1.natAbs p.2.natAbs = 1

theorem fracNorm_spec (n d : Int) (hd : d ≠ 0) :
    Reduced (fracNorm n d) ∧ (fracNorm n d).1 * d = n * (fracNorm n d).2 := by
  -- 符号をそろえた分子と分母
  obtain ⟨n', d', hn', hd', hpos, hcross⟩ : ∃ n' d' : Int, (if d < 0 then -n else n) = n' ∧
      (if d < 0 then -d else d) = d' ∧ 0 < d' ∧ n' * d = n * d' := by
    by_cases h : d < 0
    · refine ⟨-n, -d, by simp [h], by simp [h], by omega, ?_⟩
      rw [Int.neg_mul, Int.mul_neg]
    · refine ⟨n, d, by simp [h], by simp [h], by omega, rfl⟩
  unfold fracNorm Reduced
  simp only [hn', hd']
  have hgpos : 0 < Nat.gcd n'.natAbs d'.natAbs := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg0 : (0 : Int) ≤ (Nat.gcd n'.natAbs d'.natAbs : Nat) := by omega
  have hgn : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) ∣ n' := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hgd : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) ∣ d' := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
  rw [Int.fdiv_eq_ediv_of_nonneg _ hg0, Int.fdiv_eq_ediv_of_nonneg _ hg0]
  refine ⟨⟨Int.ediv_pos_of_pos_of_dvd hpos hg0 hgd, ?_⟩, ?_⟩
  · rw [Int.natAbs_ediv_of_dvd hgn, Int.natAbs_ediv_of_dvd hgd, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  · generalize hG : ((Nat.gcd n'.natAbs d'.natAbs : Nat) : Int) = G at hgn hgd hg0
    have hG0 : G ≠ 0 := by rw [← hG]; omega
    apply Int.eq_of_mul_eq_mul_right hG0
    have e1 : n' / G * G = n' := Int.ediv_mul_cancel hgn
    have e2 : d' / G * G = d' := Int.ediv_mul_cancel hgd
    calc n' / G * d * G = n' / G * G * d := by rw [Int.mul_right_comm]
      _ = n' * d := by rw [e1]
      _ = n * d' := hcross
      _ = n * (d' / G * G) := by rw [e2]
      _ = n * (d' / G) * G := by rw [Int.mul_assoc]

/-- `Fraction` の値（`@num` と `@den`）。 -/
def fracVal (p : Int × Int) : Value := .obj "Fraction" [("@den", .int p.2), ("@num", .int p.1)]

/-- fraction.rb のメソッド表。 -/
def frMs : Methods := [Frac.«harmonic»] ++ Frac.«Fraction».toMethods ++ [Frac.«abs», Frac.«gcd»]

theorem neg_run {c : Ctx} {st : St} {a : Int} (h : Fits c.mode (-a)) : neg (.int a) c st = (.ok (.int (-a)), st) := by
  simp [neg, evalNeg, check_of_fits h, liftE]

/-- gcd(a, b) の呼び出しは `Nat.gcd a b` を返し、状態を変えない（`gcd_call` と同じ。メソッド表が fraction.rb のもの）。 -/
theorem gcd_call_fr (m : IntMode) (b : Nat) : ∀ (a : Nat),
    (m = .cruby ∨ ((a : Int) ≤ int64Max ∧ (b : Int) ≤ int64Max)) → ∀ k, b + 1 ≤ k →
    ∀ (c : Ctx), c.mode = m → ∀ st,
      table frMs k "gcd" [.int a, .int b] c st = (.ok (.int (Nat.gcd a b)), st) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
  intro a hab k hk c hc st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hp : Frac.gcd.params = ["a", "b"] := rfl
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } (m := Frac.gcd) rfl rfl ?_ rfl
  rw [Frac.Code.gcd_eq]
  have hab' : ("b" == "a") = false := by decide
  simp only [Frac.Code.gcd, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, hab', bindO_ok, lit_run (hfs 0 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, liftE_ok,
    truthy_bool]
  cases b with
  | zero => simp [var_run, Env.lookup, List.lookup]
  | succ b =>
    have hmod : Int.fmod ((a : Nat) : Int) ((b + 1 : Nat) : Int) = ((a % (b + 1) : Nat) : Int) :=
      (Int.ofNat_fmod a (b + 1)).symm
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
    have hfit : Fits c.mode ((a % (b + 1) : Nat) : Int) := by
      rw [hc]; exact fits_of_or (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by simp [int64Max] at h2; omega⟩)
    have ih' := ih (a % (b + 1)) hlt (b + 1)
      (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩) k (by omega) c hc
    have hg : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    simp only [show ¬ (((b + 1 : Nat) : Int) = 0) by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, hab', bindO_ok, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int,
      evalBinOp_mod (show ((b + 1 : Nat) : Int) ≠ 0 by omega) (hmod ▸ hfit), hmod, liftE_ok, ih', hg]

/-- `abs(x)` は |x| を返し、状態を変えない（Spinel モードでは x ≠ int64Min）。 -/
theorem abs_call (k : Nat) (x : Int) (c : Ctx) (hx : Fits c.mode (-x)) (st : St) :
    table frMs (k + 1) "abs" [.int x] c st = (.ok (.int (x.natAbs : Int)), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } (m := Frac.«abs») rfl rfl ?_ rfl
  rw [Frac.Code.«abs_eq»]
  by_cases h : x < 0
  · have e : -x = (x.natAbs : Int) := by omega
    simp [Frac.Code.«abs», Frac.«abs», rubym, h, neg_run hx, e]
  · have e : x = (x.natAbs : Int) := by omega
    simp [Frac.Code.«abs», Frac.«abs», rubym, h]
    exact e

/-- 範囲の条件: CRuby モードは何でもよく、Spinel モードは |x| ≤ int64Max（int64Min を除く int64）。 -/
def AbsFits (m : IntMode) (x : Int) : Prop := m = .cruby ∨ x.natAbs ≤ 9223372036854775807

theorem AbsFits.fits {m : IntMode} {x : Int} (h : AbsFits m x) : Fits m x := by
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨by simp [int64Min]; omega, by simp [int64Max]; omega⟩

theorem AbsFits.neg {m : IntMode} {x : Int} (h : AbsFits m x) : AbsFits m (-x) := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem AbsFits.of_le {m : IntMode} {x y : Int} (h : AbsFits m x) (hle : y.natAbs ≤ x.natAbs) : AbsFits m y := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem fr_find_init :
    frMs.find? (ctorName "Fraction") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«initialize»)) := rfl

/-- **`Fraction.new(n, d)`（d ≠ 0）は、約分して分母を正にした分数 `fracNorm n d` を返し、状態を変えない**
（Spinel モードでは |n|, |d| ≤ int64Max）。 -/
theorem fraction_new (n d : Int) (hd : d ≠ 0) (c : Ctx) (hn : AbsFits c.mode n) (hdf : AbsFits c.mode d) :
    ∀ k, d.natAbs + 3 ≤ k → ∀ st,
      newObj (table frMs k) "Fraction" [.int n, .int d] c st = (.ok (fracVal (fracNorm n d)), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  refine newObj_of_body' (m := Frac.Fraction.«initialize») fr_find_init rfl rfl ?_
  rw [Frac.Code.Fraction.«initialize_eq»]
  -- 符号をそろえた分子と分母
  obtain ⟨n', D, hn', hD, hpos, hfn, hfD⟩ : ∃ (n' : Int) (D : Nat), (if d < 0 then -n else n) = n' ∧
      (if d < 0 then -d else d) = (D : Int) ∧ 0 < D ∧ AbsFits c.mode n' ∧ AbsFits c.mode (D : Int) := by
    by_cases h : d < 0
    · exact ⟨-n, d.natAbs, by simp [h], by simp [h]; omega, by omega, hn.neg, hdf.of_le (by omega)⟩
    · exact ⟨n, d.natAbs, by simp [h], by simp [h]; omega, by omega, hn, hdf.of_le (by omega)⟩
  have hD0 : D ≤ d.natAbs := by
    by_cases h : d < 0 <;> simp [h] at hD <;> omega
  have hgcd := fun st => gcd_call_fr c.mode D n'.natAbs
    (by rcases hfn with h | h; exact .inl h; rcases hfD with h' | h'; exact .inl h'
        exact .inr ⟨by simp [int64Max]; omega, by simp [int64Max]; omega⟩) (k + 1) (by omega) c rfl st
  have habs := fun st => abs_call k n' c hfn.neg.fits st
  -- 約分に使う最大公約数と、割り算が範囲に収まること
  have hG0 : ((Nat.gcd n'.natAbs D : Nat) : Int) ≠ 0 := by
    have := Nat.gcd_pos_of_pos_right n'.natAbs hpos; omega
  have hdivfit : ∀ x : Int, AbsFits c.mode x → Fits c.mode (x.fdiv (Nat.gcd n'.natAbs D : Nat)) := fun x hx =>
    (hx.of_le (by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.natAbs_ediv_le_natAbs _ _)).fits
  have hnorm : fracNorm n d = (n'.fdiv (Nat.gcd n'.natAbs D : Nat), (D : Int).fdiv (Nat.gcd n'.natAbs D : Nat)) := by
    simp only [fracNorm, hn', hD, Int.natAbs_natCast]
  rw [hnorm]
  by_cases h : d < 0
  · simp only [h, ite_true] at hn' hD
    subst hn'
    simp only [Int.natAbs_neg] at hgcd hdivfit hG0 ⊢
    simp [Frac.Code.Fraction.«initialize», Frac.Fraction.«initialize», rubym, h, neg_run hn.neg.fits,
      neg_run hdf.neg.fits, hD, habs, hgcd, ctorKey, evalBinOp_div hG0 (hdivfit _ hn.neg),
      evalBinOp_div hG0 (hdivfit _ hfD), ivarSet, ivarSetO, curRef, setIvar, Env.set, List.lookup, fracVal]
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [Env.lookup, List.lookup], rfl, rfl⟩
  · simp only [h, ite_false] at hn' hD
    subst hn' hD
    simp [Frac.Code.Fraction.«initialize», Frac.Fraction.«initialize», rubym, h, habs, hgcd, ctorKey,
      evalBinOp_div hG0 (hdivfit _ hn), evalBinOp_div hG0 (hdivfit _ hfD), ivarSet, ivarSetO, curRef, setIvar, Env.set,
      List.lookup, fracVal]
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp [Env.lookup, List.lookup], rfl, rfl⟩

theorem fr_find_num : frMs.find? (methodKey "Fraction" "num") = some (ClassMember.toMethod "Fraction" (.reader "num")) :=
  rfl
theorem fr_find_den : frMs.find? (methodKey "Fraction" "den") = some (ClassMember.toMethod "Fraction" (.reader "den")) :=
  rfl
theorem fr_find_add :
    frMs.find? (methodKey "Fraction" "add") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«add»)) := rfl
theorem fr_find_mul :
    frMs.find? (methodKey "Fraction" "mul") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«mul»)) := rfl
theorem fr_find_show :
    frMs.find? (methodKey "Fraction" "show") = some (ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«show»)) :=
  rfl

theorem frac_num (k : Nat) (p : Int × Int) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 1)) (fracVal p) "num" [] c st = (.ok (.int p.1), st) := by
  have := dispatch_reader (k := k) (fs := [("@den", .int p.2), ("@num", .int p.1)]) (c := c) (st := st)
    (eq_false (by decide)) fr_find_num
  simpa [fracVal, Env.lookup, List.lookup] using this

theorem frac_den (k : Nat) (p : Int × Int) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 1)) (fracVal p) "den" [] c st = (.ok (.int p.2), st) := by
  have := dispatch_reader (k := k) (fs := [("@den", .int p.2), ("@num", .int p.1)]) (c := c) (st := st)
    (eq_false (by decide)) fr_find_den
  simpa [fracVal, Env.lookup, List.lookup] using this

theorem dispatch_frac (call : Callee) (p : Int × Int) {f : String} (hf : (f = "initialize") = False)
    (vs : List Value) (c : Ctx) (st : St) (ha : (f = "%alloc") = False := by decide) :
    dispatch call (fracVal p) f vs c st = call (methodKey "Fraction" f) (fracVal p :: vs) c st :=
  dispatch_obj call _ _ hf vs ha

theorem selfVal_frac (p : Int × Int) (env : Env) (out : List String) (c : Ctx) :
    selfVal c { env := (selfKey, fracVal p) :: env, out } = (.ok (fracVal p), { env := (selfKey, fracVal p) :: env, out }) :=
  selfVal_run_self _ _ _ (by simp [List.lookup])

/-- **`a.add(b)` は `Fraction.new(a.num * b.den + b.num * a.den, a.den * b.den)`、つまり約分した和を返し、状態を変えない**
（分母は 0 でない。Spinel モードでは途中の積と和の絶対値が int64Max 以下）。 -/
theorem frac_add (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (c : Ctx)
    (h1 : AbsFits c.mode (a.1 * b.2)) (h2 : AbsFits c.mode (b.1 * a.2))
    (h3 : AbsFits c.mode (a.1 * b.2 + b.1 * a.2)) (h4 : AbsFits c.mode (a.2 * b.2)) :
    ∀ k, (a.2 * b.2).natAbs + 4 ≤ k → ∀ st,
      dispatch (table frMs k) (fracVal a) "add" [fracVal b] c st =
        (.ok (fracVal (fracNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2))), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal a), ("other", fracVal b)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«add»)) fr_find_add rfl ?_ rfl
  have hnew := fraction_new (a.1 * b.2 + b.1 * a.2) (a.2 * b.2) (Int.mul_ne_zero ha hb) c h3 h4 (k + 1) (by omega)
  show denote _ Frac.Fraction.«add».body _ _ = _
  rw [Frac.Code.Fraction.«add_eq»]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Frac.Code.Fraction.«add», ClassMember.toMethod, Frac.Fraction.«add», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den,
    evalBinOp_mul h1.fits,
    evalBinOp_mul h2.fits, evalBinOp_add h3.fits, evalBinOp_mul h4.fits, hnew]

/-- **`a.mul(b)` は約分した積を返し、状態を変えない**。 -/
theorem frac_mul (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (c : Ctx)
    (h1 : AbsFits c.mode (a.1 * b.1)) (h4 : AbsFits c.mode (a.2 * b.2)) :
    ∀ k, (a.2 * b.2).natAbs + 4 ≤ k → ∀ st,
      dispatch (table frMs k) (fracVal a) "mul" [fracVal b] c st =
        (.ok (fracVal (fracNorm (a.1 * b.1) (a.2 * b.2))), st) := by
  intro k hk st
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal a), ("other", fracVal b)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«mul»)) fr_find_mul rfl ?_ rfl
  have hnew := fraction_new (a.1 * b.1) (a.2 * b.2) (Int.mul_ne_zero ha hb) c h1 h4 (k + 1) (by omega)
  show denote _ Frac.Fraction.«mul».body _ _ = _
  rw [Frac.Code.Fraction.«mul_eq»]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Frac.Code.Fraction.«mul», ClassMember.toMethod, Frac.Fraction.«mul», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den, evalBinOp_mul h1.fits, evalBinOp_mul h4.fits, hnew]

/-- 分数の表示（`show` の仕様）。 -/
def showFrac (p : Int × Int) : String := toString p.1 ++ "/" ++ toString p.2

/-- `a.show` は `"num/den"` を返し、状態を変えない。 -/
theorem frac_show (p : Int × Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table frMs (k + 2)) (fracVal p) "show" [] c st = (.ok (.str (showFrac p)), st) := by
  rw [dispatch_frac _ _ (eq_false (by decide))]
  refine table_call_pure { st with env := [(selfKey, fracVal p)] }
    (m := ClassMember.toMethod "Fraction" (.defn Frac.Fraction.«show»)) fr_find_show rfl ?_ rfl
  show denote _ Frac.Fraction.«show».body _ _ = _
  rw [Frac.Code.Fraction.«show_eq»]
  simp [Frac.Code.Fraction.«show», ClassMember.toMethod, Frac.Fraction.«show», rubym, selfVal, evalSelf, selfKey,
    frac_num, frac_den, interp_run, showFrac, String.append_assoc]

/-- 分数の和（仕様）: 約分した `a.1/a.2 + b.1/b.2`。 -/
def fracAdd (a b : Int × Int) : Int × Int := fracNorm (a.1 * b.2 + b.1 * a.2) (a.2 * b.2)

/-- 分数の積（仕様）。 -/
def fracMul (a b : Int × Int) : Int × Int := fracNorm (a.1 * b.1) (a.2 * b.2)

/-- **足し算の結果はいつも既約で、分母は正。値は和に等しい**（分母が 0 でなければ、既約でない入力でもよい）。 -/
theorem fracAdd_spec (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    Reduced (fracAdd a b) ∧ (fracAdd a b).1 * (a.2 * b.2) = (a.1 * b.2 + b.1 * a.2) * (fracAdd a b).2 :=
  fracNorm_spec _ _ (Int.mul_ne_zero ha hb)

/-- **掛け算の結果はいつも既約で、分母は正。値は積に等しい**。 -/
theorem fracMul_spec (a b : Int × Int) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    Reduced (fracMul a b) ∧ (fracMul a b).1 * (a.2 * b.2) = (a.1 * b.1) * (fracMul a b).2 :=
  fracNorm_spec _ _ (Int.mul_ne_zero ha hb)

/-- fraction.rb のクラスとメソッドの定義（トップレベルの文の前まで）。 -/
def frDefs : Program :=
  [.defn Frac.«gcd», .defn Frac.«abs», .classDef Frac.«Fraction», .defn Frac.«harmonic»]

theorem frDefs_prefix : Frac.program = frDefs ++ Frac.program.drop 4 := rfl

theorem fraction_ok : Frac.«Fraction».ok [Frac.«abs», Frac.«gcd»] = true := by decide

theorem denoteTop_frDefs (k : Nat) (rest : Program) : denoteTop k [] (frDefs ++ rest) = denoteTop k frMs rest := by
  simp only [frDefs, List.cons_append, List.nil_append, denoteTop, fraction_ok, ite_true]
  rfl

theorem fracNorm_le (n d : Int) :
    (fracNorm n d).1.natAbs ≤ n.natAbs ∧ (fracNorm n d).2.natAbs ≤ d.natAbs := by
  unfold fracNorm
  simp only
  have hg : (0 : Int) ≤ (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat) := by omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ hg, Int.fdiv_eq_ediv_of_nonneg _ hg]
  have h1 := Int.natAbs_ediv_le_natAbs (if d < 0 then -n else n)
    (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat)
  have h2 := Int.natAbs_ediv_le_natAbs (if d < 0 then -d else d)
    (Nat.gcd (if d < 0 then -n else n).natAbs (if d < 0 then -d else d).natAbs : Nat)
  by_cases h : d < 0 <;> simp only [h, ite_true, ite_false, Int.natAbs_neg] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

/-- 分母は正（d ≠ 0 のとき）。 -/
theorem fracNorm_den_ne (n d : Int) (hd : d ≠ 0) : (fracNorm n d).2 ≠ 0 := by
  have := (fracNorm_spec n d hd).1.1; omega

/-- **`puts Fraction.new(n1, d1).add(Fraction.new(n2, d2)).show` は、約分した和 `fracAdd` を「分子/分母」で出力する**
（分母は 0 でない。Spinel モードでは |n1|, |d1|, |n2|, |d2| ≤ 2^31 - 1。結果が既約なことは `fracAdd_spec`）。 -/
theorem fraction_add_rb (m : IntMode) (n1 d1 n2 d2 : Int) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hm : m = .cruby ∨ (n1.natAbs ≤ 2147483647 ∧ d1.natAbs ≤ 2147483647 ∧ n2.natAbs ≤ 2147483647 ∧
      d2.natAbs ≤ 2147483647)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (frDefs ++ [.expr (.puts [.send (.send (.new "Fraction" [.int n1, .int d1]) "add"
        [.new "Fraction" [.int n2, .int d2]]) "show" []])]) =
        expectedLines [.str (showFrac (fracAdd (fracNorm n1 d1) (fracNorm n2 d2)))] := by
  refine putsProgram_correct m frDefs frMs _ _ denoteTop_frDefs rfl ⟨d1.natAbs * d2.natAbs + d1.natAbs + d2.natAbs + 6,
    fun k hk st => ?_⟩
  have hn1 : AbsFits m n1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hn2 : AbsFits m n2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd1' : AbsFits m d1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd2' : AbsFits m d2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have e1 := fraction_new n1 d1 hd1 { mode := m, fuel := k } hn1 hd1' k (by omega)
  have e2 := fraction_new n2 d2 hd2 { mode := m, fuel := k } hn2 hd2' k (by omega)
  simp only [denote_send_dispatch, denote_new_newObj, denoteArgs_cons, denoteArgs_nil, denote_int,
    evalLit_of_fits hn1.fits, evalLit_of_fits hn2.fits, evalLit_of_fits hd1'.fits, evalLit_of_fits hd2'.fits,
    liftE_ok, bindO_ok, e1, e2]
  obtain ⟨ha1, ha2⟩ := fracNorm_le n1 d1
  obtain ⟨hb1, hb2⟩ := fracNorm_le n2 d2
  have ha0 := fracNorm_den_ne n1 d1 hd1
  have hb0 := fracNorm_den_ne n2 d2 hd2
  generalize fracNorm n1 d1 = a at ha1 ha2 ha0 e1 ⊢
  generalize fracNorm n2 d2 = b at hb1 hb2 hb0 e2 ⊢
  have hfit : ∀ x : Int, x.natAbs ≤ 2147483647 → AbsFits m x := fun x hx => by
    rcases hm with h | h; exact .inl h; exact .inr (by omega)
  -- 途中の積と和の範囲（Spinel モード）
  have hB : ∀ x y : Int, x.natAbs ≤ 2147483647 → y.natAbs ≤ 2147483647 → (x * y).natAbs ≤ 4611686014132420609 :=
    fun x y hx hy => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
  have hfits : AbsFits m (a.1 * b.2) ∧ AbsFits m (b.1 * a.2) ∧ AbsFits m (a.1 * b.2 + b.1 * a.2) ∧
      AbsFits m (a.2 * b.2) := by
    rcases hm with h | ⟨h1, h2, h3, h4⟩
    · exact ⟨.inl h, .inl h, .inl h, .inl h⟩
    · have e1 := hB a.1 b.2 (by omega) (by omega)
      have e2 := hB b.1 a.2 (by omega) (by omega)
      have e3 := hB a.2 b.2 (by omega) (by omega)
      have e4 : (a.1 * b.2 + b.1 * a.2).natAbs ≤ (a.1 * b.2).natAbs + (b.1 * a.2).natAbs := Int.natAbs_add_le _ _
      exact ⟨.inr (by omega), .inr (by omega), .inr (by omega), .inr (by omega)⟩
  have hab : (a.2 * b.2).natAbs ≤ d1.natAbs * d2.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha2 hb2
  have hn1 : AbsFits m n1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hn2 : AbsFits m n2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd1' : AbsFits m d1 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have hd2' : AbsFits m d2 := by rcases hm with h | h; exact .inl h; exact .inr (by omega)
  have e3 := frac_add a b ha0 hb0 { mode := m, fuel := k } hfits.1 hfits.2.1 hfits.2.2.1 hfits.2.2.2 k (by omega)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have e4 := frac_show (fracAdd a b) k' { mode := m, fuel := k' + 2 }
  simp only [fracAdd] at e4
  simp only [e3, bindO_ok, e4, fracAdd]

end SpinelSem.Specs.Frac
