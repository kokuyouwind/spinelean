import SpinelSem.RubyMLemmas

namespace SpinelSem

/-!
# String を使う仕様の証明のための補題

- 基本の操作（文字列リテラル・式展開・組み込みメソッド）を状態に当てた形。`simp` の集合 `rubym` に入れる
- 自然数どうしの `%` と `/`（結果が範囲に収まることを毎回示さなくてよい形）
- `Integer#to_s` の文字列は数字だけでできていて、改行で終わらない（`puts` の出力の計算に使う）
- `"#{n}".to_i == n`: `Integer#to_s` と `String#to_i` は互いに逆
- `callProgram_correct`: 「メソッド定義の列と、出力をするメソッドの呼び出し1つ」というプログラムの実行結果
-/

section Run
variable {c : Ctx} {st : St} {m : IntMode}

theorem evalStr_of_ascii {s : String} (h : isAscii s = true) : evalStr s = .ok (.str s) := by
  simp [evalStr, h]

theorem strLit_run {s : String} (h : isAscii s = true) : strLit s c st = (.ok (.str s), st) := by
  simp [strLit, evalStr_of_ascii h, liftE]

theorem interp_run {vs : List Value} (h : vs.any Value.isObj = false) :
    interp vs c st = (.ok (.str (interpStr vs)), st) := interpO_of_noObj h st

theorem send_run (v : Value) (f : String) (vs : List Value) :
    send v f vs c st = liftE st (evalSend c.mode v f vs) := rfl

theorem evalSend_to_s (n : Int) : evalSend m (.int n) "to_s" [] = .ok (.str (toString n)) := rfl
theorem evalSend_length (s : String) : evalSend m (.str s) "length" [] = .ok (.int s.length) := rfl
/-- `s[i]`: `long` に収まらない添字は RangeError（`strIndexE_cases`）。 -/
theorem evalSend_index (s : String) (i : Int) : evalSend m (.str s) "[]" [.int i] = strIndexE s i := rfl
theorem evalSend_to_i (s : String) : evalSend m (.str s) "to_i" [] = strToI m s := rfl

theorem evalBinOp_concat (a b : String) : evalBinOp m .add (.str a) (.str b) = .ok (.str (a ++ b)) := rfl

theorem evalBinOp_eq_str (a b : String) : evalBinOp m .eq (.str a) (.str b) = .ok (.bool (decide (a = b))) := by
  simp [evalBinOp]

theorem evalBinOp_ne_str (a b : String) : evalBinOp m .ne (.str a) (.str b) = .ok (.bool (decide (a ≠ b))) := by
  simp [evalBinOp]

@[simp] theorem truthy_str (s : String) : (Value.str s).truthy = true := rfl

theorem toS_str (s : String) : (Value.str s).toS = s := rfl
theorem toS_int (n : Int) : (Value.int n).toS = toString n := rfl

theorem interpStr_nil : interpStr [] = "" := rfl
theorem interpStr_cons (v : Value) (vs : List Value) : interpStr (v :: vs) = v.toS ++ interpStr vs := by
  simp [interpStr]

/-- 改行で終わらない文字列は、`puts` でそのまま1行になる。 -/
theorem putsLine_str {s : String} (h : s.toList.getLast? ≠ some '\n') : (Value.str s).putsLine = s := by
  simp [Value.putsLine, h]

/-- 0 以上の整数を正の数で割った余り（割る数が int64 に収まれば、結果も収まる）。割る数はリテラルでもよいように `Int` で受ける。 -/
theorem evalBinOp_mod_nat (a : Nat) (b : Int) (hb : 0 < b) (hb' : b ≤ 9223372036854775807) :
    evalBinOp m .mod (.int a) (.int b) = .ok (.int ((a % b.toNat : Nat) : Int)) := by
  obtain ⟨b, rfl⟩ : ∃ b' : Nat, b = b' := ⟨b.toNat, by omega⟩
  have hmod : Int.fmod (a : Int) (b : Int) = ((a % b : Nat) : Int) := (Int.ofNat_fmod a b).symm
  have hlt := Nat.mod_lt a (by omega : 0 < b)
  have hfit : Fits m (Int.fmod (a : Int) (b : Int)) := by
    rw [hmod]; exact fits_of_nonneg (Int.natCast_nonneg _) (by omega)
  rw [evalBinOp_mod (by omega) hfit, hmod, Int.toNat_natCast]

/-- 0 以上の整数を正の数で割った商（割られる数がモードの範囲に収まれば、結果も収まる）。 -/
theorem evalBinOp_div_nat (a : Nat) (b : Int) (hb : 0 < b) (ha : Fits m (a : Int)) :
    evalBinOp m .div (.int a) (.int b) = .ok (.int ((a / b.toNat : Nat) : Int)) := by
  obtain ⟨b, rfl⟩ : ∃ b' : Nat, b = b' := ⟨b.toNat, by omega⟩
  have hdiv : Int.fdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := (Int.ofNat_fdiv a b).symm
  have hfit : Fits m (Int.fdiv (a : Int) (b : Int)) := by
    rw [hdiv]
    rcases ha with h | ⟨_, h⟩
    · exact .inl h
    · have := Nat.div_le_self a b
      exact fits_of_nonneg (Int.natCast_nonneg _) (Int.le_trans (Int.ofNat_le.mpr this) h)
  rw [evalBinOp_div (by omega) hfit, hdiv, Int.toNat_natCast]

/-- 0 以上の整数の10進表記は、自然数の10進表記（`simp` は `toString` を `repr` にする）。 -/
theorem repr_natCast (n : Nat) : (n : Int).repr = n.repr := rfl

end Run

attribute [rubym] repr_natCast strLit_run interp_run send_run evalSend_to_s evalSend_length evalSend_index evalSend_to_i
  evalBinOp_concat evalBinOp_eq_str evalBinOp_ne_str truthy_str toS_str toS_int interpStr_nil interpStr_cons
  evalBinOp_mod_nat evalBinOp_div_nat isAscii

/-! ## String#[] -/

/-- 範囲内の添字（0 以上）は、その位置の1文字の文字列。 -/
theorem strIndex_of_lt (s : String) (i : Nat) (h : i < s.toList.length) :
    strIndex s i = .str (String.singleton s.toList[i]) := by
  have h0 : ¬ ((i : Int) < 0) := by omega
  have h' : 0 ≤ (i : Int) ∧ (i : Int) < (s.toList.length : Int) := ⟨by omega, by omega⟩
  simp only [strIndex, h0, ite_false, h', and_self, ite_true, Int.toNat_natCast, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

/-! ## Integer#to_s の文字列 -/

theorem isDigit_toNat {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at h
  obtain ⟨h1, h2⟩ := h
  rw [UInt32.le_iff_toNat_le] at h1 h2
  exact ⟨h1, h2⟩

/-- 0 以上の整数の `to_s` は、自然数の10進表記。 -/
theorem toString_natCast (n : Nat) : toString (n : Int) = toString n := rfl

theorem toList_toString_nat (n : Nat) : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr

/-- 自然数の10進表記は改行で終わらない（`puts` でそのまま1行になる）。 -/
theorem putsLine_toString_nat (n : Nat) : (Value.str (toString (n : Int))).putsLine = toString (n : Int) := by
  apply putsLine_str
  intro h
  rw [toString_natCast, toList_toString_nat] at h
  have hmem := List.mem_of_getLast? h
  have := isDigit_toNat (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem)
  simp at this

theorem isAscii_toString_nat (n : Nat) : isAscii (toString (n : Int)) = true := by
  simp only [isAscii, toString_natCast, toList_toString_nat, List.all_eq_true, decide_eq_true_eq]
  intro c hc
  have := isDigit_toNat (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  omega

/-! ## Integer#to_s と String#to_i は互いに逆 -/

theorem readDec_digits (acc : Nat) : ∀ (cs : List Char), (∀ c ∈ cs, c.isDigit = true) →
    readDec acc cs = Nat.ofDigitChars 10 cs acc
  | [], _ => by simp [readDec]
  | c :: cs, h => by
    have hc : c.isDigit = true := h c (by simp)
    rw [readDec.eq_def]
    simp only [hc, ite_true, Nat.ofDigitChars_cons]
    rw [readDec_digits _ cs (fun d hd => h d (by simp [hd])), Nat.mul_comm, digitVal]

/-- 自然数の10進表記を `to_i` で読むと元の数（Spinel モードは int64 に収まるとき）。 -/
theorem strToI_toString_nat (n : Nat) (hn : m = .cruby ∨ n ≤ 9223372036854775807) :
    strToI m (toString (n : Int)) = .ok (.int n) := by
  have hall : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hsp : ∀ c ∈ Nat.toDigits 10 n, isRubySpace c = false := fun c hc => by
    obtain ⟨h1, h2⟩ := isDigit_toNat (hall c hc)
    simp only [isRubySpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> rintro rfl <;> simp at h1 h2
  have hdrop : (Nat.toDigits 10 n).dropWhile isRubySpace = Nat.toDigits 10 n := by
    cases hd : Nat.toDigits 10 n with
    | nil => exact absurd hd Nat.toDigits_ne_nil
    | cons c cs => simp [List.dropWhile, hsp c (by simp [hd])]
  have hread : readDigits (Nat.toDigits 10 n) = n := by
    cases hd : Nat.toDigits 10 n with
    | nil => exact absurd hd Nat.toDigits_ne_nil
    | cons c cs =>
      have hc : c.isDigit = true := hall c (by simp [hd])
      simp only [readDigits, hc, ite_true]
      rw [readDec_digits _ cs (fun d hd' => hall d (by simp [hd, hd']))]
      have := Nat.ofDigitChars_ten_toDigits (n := n)
      rw [hd, Nat.ofDigitChars_cons] at this
      simpa [digitVal] using this
  have hsign : splitSign (Nat.toDigits 10 n) = (false, Nat.toDigits 10 n) := by
    cases hd : Nat.toDigits 10 n with
    | nil => exact absurd hd Nat.toDigits_ne_nil
    | cons c cs =>
      obtain ⟨h1, h2⟩ := isDigit_toNat (hall c (by simp [hd]))
      have hcm : c ≠ '-' := by rintro rfl; simp at h1
      have hcp : c ≠ '+' := by rintro rfl; simp at h1
      unfold splitSign
      split <;> simp_all
  have h0d : has0dPrefix (Nat.toDigits 10 n) = false := by
    unfold has0dPrefix
    split
    · rename_i d r hd
      obtain ⟨h1, h2⟩ := isDigit_toNat (hall d (by simp [hd]))
      have : d ≠ 'd' := by rintro rfl; simp at h2
      have : d ≠ 'D' := by rintro rfl; simp at h2
      simp_all
    · rfl
  have hin : m = .spinel → inInt64 (n : Int) = true := by
    intro h; subst h
    rcases hn with h | h
    · cases h
    · have h0 : (int64Min : Int) ≤ (n : Int) := Int.le_trans (by decide) (Int.natCast_nonneg n)
      have h1 : (n : Int) ≤ int64Max := by simp only [int64Max]; omega
      simp [inInt64, h0, h1]
  unfold strToI
  simp only [toString_natCast, toList_toString_nat, hdrop, hsign, h0d, hread, Bool.false_eq_true, ite_false]
  cases m with
  | cruby => rfl
  | spinel => simp [hin rfl]

/-! ## プログラム全体: メソッド定義の列と、出力をするメソッドの呼び出し1つ -/

/-- `def` を並べた後に、メソッドの呼び出し `f(n1, ..., nk)`（引数は整数リテラル）を1つ置いたプログラム。
呼び出しの値は捨て、呼び出しの中の `puts` が出力になる。 -/
def callProgram (ds : List MethodDef) (f : String) (xs : List Int) : Program :=
  ds.map .defn ++ [.expr (.call f (xs.map Expr.int))]

theorem callProgram_hasHandler (ds : List MethodDef) (f : String) (xs : List Int) :
    (callProgram ds f xs).hasHandler = ds.any MethodDef.hasHandler := by
  simp [callProgram, Program.hasHandler, List.any_map, Function.comp_def, TopStmt.hasHandler, Expr.hasHandler,
    Expr.hasHandlerList, hasHandlerList_map_int]

/-- 書き出した文字列（逆順。は `puts` の1行が改行つきの1つ）から、正常終了した実行結果を作る。 -/
def outputLines (out : List String) : RunResult :=
  { stdout := String.join out.reverse, error := none }

/-- **呼び出し1つのプログラムの実行結果**: 呼び出し `f(xs)` が（十分大きな深さで）正常に終わり、
書き出した文字列（逆順）が `out` なら、`callProgram ds f xs` を意味論で実行すると `out` を出力して正常終了する。
中身は一般の定理（`runDenote_correct`）。 -/
theorem callProgram_correct (mode : IntMode) (ds : List MethodDef) (f : String) (xs : List Int)
    (hl : ∀ x ∈ xs, Fits mode x) (out : List String)
    (hv : ∃ N, ∀ k, N ≤ k → ∃ v st', table ds.reverse k f (xs.map Value.int) { mode := mode, fuel := k } { env := [], out := [] } =
      (.ok v, st') ∧ st'.out = out) (hd : ds.all topDefOk = true := by decide +kernel)
    (hh : mode = .cruby ∨ ds.any MethodDef.hasHandler = false ∨ (callProgram ds f xs).hasBigLit = false := by
      first | exact .inr (.inl (by decide +kernel)) | exact .inr (.inr (by decide +kernel)) | exact .inl rfl) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel (callProgram ds f xs) = outputLines out := by
  refine (runDenote_correct mode _ _ (by simp [outputLines])).2 ?_
  obtain ⟨N, hN⟩ := hv
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨v, st', hcall, hout⟩ := hN k hk
  rw [← callProgram_hasHandler ds f xs, callProgram] at hh
  rw [runDenote_eq, callProgram, denoteTop_defs _ _ _ _ hd, List.append_nil]
  simp only [denoteTop_expr, denote_call, denoteArgs_ints (c := { mode := mode, fuel := k }) xs hl, bindO_ok, hcall, denoteTop_nil]
  simp [toRunResult, RunResult.adjust_of_ok hh, outputLines, St.stdout, hout]

/-! ## プログラム全体: メソッド定義の列と、呼び出しの `puts` の列（引数は状態を変えない式） -/

/-- `def` を並べた後に、`puts f(a1, ..., ak)` を並べたプログラム。引数は文字列リテラルなど、状態を変えない式。
`callsProgram`（引数は整数リテラル）を広げたもの。 -/
def callsProgramE (ds : List MethodDef) (calls : List (String × List Expr)) : Program :=
  ds.map .defn ++ calls.map fun fx => .expr (.puts [.call fx.1 fx.2])

/-- 各呼び出しについて: 引数は状態を変えずに値 `avs` になり、呼び出しは状態を変えずに `v` を返す。 -/
def CallReturns (mode : IntMode) (ms : Methods) (k : Nat) (fx : String × List Expr) (v : Value) : Prop :=
  ∃ avs, (∀ (call : Callee) (st : St), denoteArgs call fx.2 { mode := mode, fuel := k } st = (.ok avs, st)) ∧
    ∀ st, table ms k fx.1 avs { mode := mode, fuel := k } st = (.ok v, st)

theorem denoteTop_callsE (mode : IntMode) (ms : Methods) (k : Nat) :
    ∀ (calls : List (String × List Expr)) (vs : List Value) (st : St), (∀ v ∈ vs, v.isObj = false) →
      Forall₂ (CallReturns mode ms k) calls vs →
      denoteTop k ms (calls.map fun fx => .expr (.puts [.call fx.1 fx.2])) { mode := mode, fuel := k } st =
        (.ok (), { st with out := (vs.map (Value.putsLine · ++ "\n")).reverse ++ st.out })
  | [], [], st, _, .nil => by simp [denoteTop]
  | fx :: calls, v :: vs, st, ho, .cons ⟨avs, ha, hv⟩ hr => by
    simp only [List.map_cons, denoteTop_expr, denote_puts, denoteArgs_cons, denote_call, ha, bindO_ok, hv,
      denoteArgs_nil, puts_run (show [v].any Value.isObj = false by simp [ho v (by simp)])]
    rw [denoteTop_callsE mode ms k calls vs _ (fun w hw => ho w (by simp [hw])) hr]
    simp

/-- **呼び出しの列のプログラムの実行結果**（引数が状態を変えない式の版）。 -/
theorem callsProgramE_correct (mode : IntMode) (ds : List MethodDef) (calls : List (String × List Expr))
    (vs : List Value)
    (hv : ∃ N, ∀ k, N ≤ k → Forall₂ (CallReturns mode ds.reverse k) calls vs)
    (ho : ∀ v ∈ vs, v.isObj = false := by simp) (hd : ds.all topDefOk = true := by decide +kernel)
    (hh : mode = .cruby ∨ (callsProgramE ds calls).hasHandler = false ∨ (callsProgramE ds calls).hasBigLit = false := by
      first | exact .inr (by no_handler) | exact .inr (.inl (by simp [callsProgramE, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList]; decide +kernel)) | exact .inl rfl) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel (callsProgramE ds calls) = expectedLines vs := by
  refine (runDenote_correct mode _ _ (by simp [expectedLines])).2 ?_
  obtain ⟨N, hN⟩ := hv
  refine ⟨N, fun k hk => ?_⟩
  rw [callsProgramE] at hh
  rw [runDenote_eq, callsProgramE, denoteTop_defs _ _ _ _ hd, List.append_nil, denoteTop_callsE mode _ k calls vs _ ho (hN k hk)]
  simp only [toRunResult, RunResult.adjust_of_ok hh, expectedLines, St.stdout, List.reverse_reverse, Option.bind_none, ite_self,
    List.append_nil, Option.map_none]

/-- 文字列リテラル1つの引数は、状態を変えずにその文字列になる。 -/
theorem denoteArgs_str {s : String} (h : isAscii s = true) (call : Callee) (c : Ctx) (st : St) :
    denoteArgs call [.str s] c st = (.ok [.str s], st) := by
  simp [denoteArgs_cons, denote_str, evalStr_of_ascii h, liftE, denoteArgs_nil]

/-! ## Integer#to_s と String#to_i -/

/-- **`puts n.to_s.to_i` は、0 以上の n を出力する**（CRuby モードではどんな n でも、Spinel モードでは n ≤ int64Max）。
`strToI_toString_nat` を Ruby のコードの言葉にしたもの。 -/
theorem to_s_to_i_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.expr (.puts [.send (.send (.int n) "to_s" []) "to_i" []])] =
        { stdout := toString (n : Int) ++ "\n", error := none } := by
  have hh : Program.hasHandler [.expr (.puts [.send (.send (.int n) "to_s" []) "to_i" []])] = false := by
    simp [Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList]
  have hfit : Fits m (n : Int) := fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  refine (runDenote_correct m _ _ (by simp)).2 ⟨0, fun k _ => ?_⟩
  rw [runDenote_eq]
  simp only [denoteTop_expr, denote_puts, denoteArgs_cons, denote_send, denote_int, evalLit_of_fits hfit, liftE_ok,
    bindO_ok, denoteArgs_nil, dispatchO_int (f := "to_s") (hb := by decide), dispatchO_str (f := "to_i") (vs := []) (h1 := by simp) (h2 := by simp) (hb := by decide), evalSend_to_s, evalSend_to_i, strToI_toString_nat n hm,
    puts_run (show [Value.int n].any Value.isObj = false by simp), denoteTop_nil]
  simp [toRunResult, RunResult.adjust_of_safe (.inl hh), St.stdout]

end SpinelSem
