import SpinelSem.StringLemmas

/-!
# `print` と `format`・`String#%` の仕様の証明に使う補題

docs/decisions/2026-12-03-format-print.md。状態の `out` は書き出した文字列の列（逆順）で、
`St.stdout` はそれをつなげたもの。`puts` は1行ごとに改行つきの文字列を、`print` は `to_s` をそのまま書く。

- `St.stdout_cons`・`St.stdout_append`: 書き出すと stdout の後ろに足される
- `printM_run`・`printM_stdout`: オブジェクトでない値の `print` は、`to_s` を改行なしでつなげて出し、nil を返す
- `puts_stdout`: オブジェクトでない値の `puts` は、1つ1行（改行つき）で出す
- `formatE_one`・`fmtOne_int`・`fmtOne_str`: 指示子1つの書式に値を1つ渡す形
- `fmtInt_nonneg`・`fmtInt_d_plain`: 0 以上の整数の指示子の結果と、フラグ・幅・精度のない `%d` が `to_s` と同じこと
- `padField_length`・`fmtStr_length`: 幅を指定した欄の長さ（幅と中身の長さの大きい方）
- `fixedDigits_frac_length`: `%.pf` の小数点以下はちょうど `p` 桁
-/

namespace SpinelSem

/-! ## stdout -/

theorem St.stdout_cons (st : St) (s : String) : ({ st with out := s :: st.out } : St).stdout = st.stdout ++ s := by
  simp [St.stdout, String.join, List.foldl_append]

theorem St.stdout_append (st : St) (ss : List String) :
    ({ st with out := ss.reverse ++ st.out } : St).stdout = st.stdout ++ String.join ss := by
  simp [St.stdout]

/-! ## `print` と `puts` -/

theorem mapM_toS_of_noObj (h : Heap) :
    ∀ vs : List Value, vs.any Value.isObj = false →
      vs.mapM (fun v => if v.isObj then objToS? h v else some v.toS) = some (vs.map Value.toS)
  | [], _ => rfl
  | v :: vs, hv => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hv
    simp [hv.1, mapM_toS_of_noObj h vs hv.2]

theorem mapM_printToS_of_noObj (h : Heap) :
    ∀ vs : List Value, vs.any Value.isObj = false →
      vs.mapM (fun v => if v.isObj then printToS? h v else some v.toS) = some (vs.map Value.toS)
  | [], _ => rfl
  | v :: vs, hv => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hv
    simp [hv.1, mapM_printToS_of_noObj h vs hv.2]

section Run
variable {st : St} {c : Ctx}

/-- オブジェクトでない値の `print` は、それぞれの `to_s` を改行なしで書き、nil を返す。 -/
theorem printM_run {vs : List Value} (h : vs.any Value.isObj = false) :
    printM vs c st = (.ok .nil, { st with out := (vs.map Value.toS).reverse ++ st.out }) := by
  simp [printM, printO, mapM_printToS_of_noObj st.heap vs h]

/-- `print` の後の stdout は、前の stdout に `to_s` をつなげたもの（改行は足さない）。 -/
theorem printM_stdout {vs : List Value} (h : vs.any Value.isObj = false) :
    (printM vs c st).2.stdout = st.stdout ++ String.join (vs.map Value.toS) := by
  rw [printM_run h, St.stdout_append]

/-- `puts` の後の stdout は、前の stdout に1つ1行（改行つき）を足したもの。 -/
theorem puts_stdout {vs : List Value} (h : vs.any Value.isObj = false) :
    (puts vs c st).2.stdout =
      st.stdout ++ String.join ((if vs.isEmpty then [""] else vs.map Value.putsLine).map (· ++ "\n")) := by
  rw [puts_run h, St.stdout_append]

end Run

/-! ## 書式 -/

/-- 指示子1つの書式に値を1つ渡すと、その指示子で出した文字列になる。 -/
theorem formatE_one {fmt : String} {sp : FmtSpec} {v : Value} {r : String}
    (hp : parseFmt fmt = .ok [.spec sp]) (h : fmtOne sp v = .ok r) : formatE fmt [v] = .ok (.str r) := by
  simp [formatE, hp, fmtPieces, h, Except.map]

/-- 整数の指示子（`s`・`f` でないもの）に Integer を渡す形。 -/
theorem fmtOne_int {sp : FmtSpec} {n : Int} {r : String} (hs : sp.conv ≠ 's') (hf : sp.conv ≠ 'f')
    (h : fmtInt sp n = some r) : fmtOne sp (.int n) = .ok r := by
  simp [fmtOne, hs, hf, fmtIntArg, h]

/-- `%s` にオブジェクトでない値を渡す形。 -/
theorem fmtOne_str {sp : FmtSpec} {v : Value} (hs : sp.conv = 's') (hv : v.isObj = false) :
    fmtOne sp v = .ok (fmtStr sp v.toS) := by
  simp [fmtOne, hs, hv]

/-- 0 以上の整数は、どの整数の指示子でも出せる（符号はフラグで決まる）。 -/
theorem fmtInt_nonneg (sp : FmtSpec) {n : Int} (h : 0 ≤ n) :
    fmtInt sp n = some (padField sp.minus (sp.zero && sp.prec.isNone) sp.width (signStr sp false) (fmtIntDigits sp n.natAbs)) := by
  have : ¬ n < 0 := by omega
  simp [fmtInt, this]

/-- 0 以上の整数の `toString` は 10 進の数字の並び。 -/
theorem toString_nat_eq_natDigits (a : Nat) : toString (a : Int) = natDigits 10 a := by
  simp [natDigits, toString, Int.repr, Nat.repr]

/-- フラグ・幅・精度のない `%d`（`%i`・`%u` も）は、`Integer#to_s` と同じ。 -/
theorem fmtInt_d_plain {c : Char} (hc : c = 'd' ∨ c = 'i' ∨ c = 'u') (n : Int) :
    fmtInt { conv := c } n = some (toString n) := by
  have hb : fmtBase { conv := c } = 10 := by rcases hc with h | h | h <;> subst h <;> rfl
  have hx : ¬ c = 'X' := by rcases hc with h | h | h <;> subst h <;> decide
  rcases Int.lt_or_le n 0 with hn | hn
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, n = -((a : Int) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have hneg : -((a : Int) + 1) < 0 := by omega
    have hab : (-((a : Int) + 1)).natAbs = a + 1 := by omega
    simp only [fmtInt, hb, fmtIntDigits, hx, padField, signStr, hneg, hab, ite_false, ite_true, decide_true]
    simp [natDigits, toString, Int.repr, Nat.repr]
    rfl
  · obtain ⟨a, rfl⟩ : ∃ a : Nat, n = a := ⟨n.toNat, by omega⟩
    have hpos : ¬ ((a : Int) < 0) := by omega
    simp only [fmtInt, hb, fmtIntDigits, hx, padField, signStr, hpos, ite_false, Int.natAbs_natCast]
    exact congrArg some (toString_nat_eq_natDigits a).symm

/-- 幅を指定した欄の長さは、幅と（符号と中身の）長さの大きい方。 -/
theorem padField_length (minus zp : Bool) (w : Nat) (sign body : String) :
    (padField minus zp (some w) sign body).length = max w (sign.length + body.length) := by
  unfold padField
  by_cases h : w ≤ sign.length + body.length
  · simp [h]
  · simp only [h, ite_false]
    cases minus <;> cases zp <;> simp [spaces, zeros] <;> try omega

/-- 幅を指定しない欄は、符号と中身をつないだもの。 -/
theorem padField_none (minus zp : Bool) (sign body : String) : padField minus zp none sign body = sign ++ body := rfl

/-- 精度のない `%Ws` の長さは、幅と文字列の長さの大きい方。 -/
theorem fmtStr_length {sp : FmtSpec} {w : Nat} (hw : sp.width = some w) (hp : sp.prec = none) (s : String) :
    (fmtStr sp s).length = max w s.length := by
  simp [fmtStr, hp, hw, padField_length]

/-- `%.pf` の数字の並び（`p > 0`）は、小数点の後ろがちょうど `p` 桁。 -/
theorem fixedDigits_frac_length (q p : Nat) (hp : 0 < p) :
    ∃ a b : String, fixedDigits q p = a ++ "." ++ b ∧ b.length = p := by
  have hp' : ¬ p = 0 := by omega
  let t := zeros (p + 1 - (toString q).length) ++ toString q
  have ht : fixedDigits q p = String.ofList (t.toList.take (t.length - p)) ++ "." ++
      String.ofList (t.toList.drop (t.length - p)) := by
    simp only [fixedDigits, hp', ite_false]; rfl
  refine ⟨_, _, ht, ?_⟩
  have hl : t.length = (p + 1 - (toString q).length) + (toString q).length := by simp [t, zeros]
  simp only [String.length_ofList, List.length_drop, String.length_toList]
  omega

end SpinelSem
