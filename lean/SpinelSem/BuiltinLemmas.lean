import SpinelSem.HeapLemmas

/-!
# よく使う組み込みメソッドの仕様の証明の補題

docs/decisions/2026-12-01-common-builtins.md。足した組み込みメソッドを、状態に当てた形と、仕様に使う性質。

- Integer: `even?`・`odd?`・`zero?`・`abs`・`chr`
- String: `reverse`・`upcase`・`downcase`・`empty?`・`include?`・`ord`・`*`、配列を作る `split`・`chars`
- Array: `<<`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`

値を返すだけのもの（`evalSend` の場合）は `rfl` で、`simp` の集合 `rubym` に入れる。
-/

namespace SpinelSem

section Send
variable {m : IntMode}

/-! ## Integer -/

@[rubym] theorem evalSend_even (n : Int) : evalSend m (.int n) "even?" [] = .ok (.bool (n % 2 == 0)) := rfl
@[rubym] theorem evalSend_odd (n : Int) : evalSend m (.int n) "odd?" [] = .ok (.bool (n % 2 == 1)) := rfl
@[rubym] theorem evalSend_zero (n : Int) : evalSend m (.int n) "zero?" [] = .ok (.bool (n == 0)) := rfl

/-- `n.abs`（結果が範囲に収まるとき）。 -/
theorem evalSend_abs {n : Int} (h : Fits m (n.natAbs : Int)) :
    evalSend m (.int n) "abs" [] = .ok (.int (n.natAbs : Int)) := checkArgs_of_fits h "abs" _

/-- `even?` と `odd?` はちょうど一方が真（負の数でも。Ruby の `%` と Lean の `%` はどちらも 0 か 1 を返す）。 -/
theorem even_odd_exclusive (n : Int) : (n % 2 == 0) = !(n % 2 == 1) := by
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

/-- 印字できる ASCII の文字の `chr`。 -/
theorem evalSend_chr {n : Nat} (h0 : 32 ≤ n) (h1 : n < 127) :
    evalSend m (.int n) "%chr" [] = .ok (.str (String.singleton (Char.ofNat n))) := by
  have hs : chrShown n = true := by simp [chrShown]; omega
  simp [evalSend, intChr, hs, show (n : Int) < 128 by omega]

/-- 0〜255 の外の `chr` は RangeError。 -/
theorem evalSend_chr_range {n : Int} (h : n < 0 ∨ 256 ≤ n) :
    evalSend m (.int n) "%chr" [] = .error (.exc "RangeError" s!"{n} out of char range") := by
  have h1 : ¬(0 ≤ n ∧ n < 128) := by omega
  have h2 : ¬(0 ≤ n ∧ n < 256) := by omega
  simp only [evalSend, intChr, h1, h2, ite_false]

/-! ## String -/

@[rubym] theorem evalSend_reverse (s : String) :
    evalSend m (.str s) "reverse" [] = .ok (.str (String.ofList s.toList.reverse)) := rfl
@[rubym] theorem evalSend_str_empty (s : String) : evalSend m (.str s) "empty?" [] = .ok (.bool s.toList.isEmpty) := rfl
@[rubym] theorem evalSend_str_include (s t : String) :
    evalSend m (.str s) "include?" [.str t] = .ok (.bool (charsHas t.toList s.toList)) := rfl

theorem evalSend_upcase {s : String} (h : isAscii s = true) :
    evalSend m (.str s) "upcase" [] = .ok (.str (String.ofList (s.toList.map Char.toUpper))) := by
  simp [evalSend, h]
theorem evalSend_downcase {s : String} (h : isAscii s = true) :
    evalSend m (.str s) "downcase" [] = .ok (.str (String.ofList (s.toList.map Char.toLower))) := by
  simp [evalSend, h]

theorem evalSend_ord {s : String} {ch : Char} {cs : List Char} (h : s.toList = ch :: cs) :
    evalSend m (.str s) "ord" [] = .ok (.int ch.toNat) := by
  simp [evalSend, h]

theorem evalSend_ord_empty {s : String} (h : s.toList = []) :
    evalSend m (.str s) "ord" [] = .error (.exc "ArgumentError" "empty string") := by
  simp [evalSend, h]

/-- `s * n`（n は `long` に収まり、結果が 2^30 文字以下）。 -/
theorem evalBinOp_str_mul {s : String} {n : Nat} (h : s.length * n ≤ 2 ^ 30)
    (hl : n ≤ 9223372036854775807 := by omega) :
    evalBinOp m .mul (.str s) (.int n) = .ok (.str (String.join (List.replicate n s))) := by
  have h' : ¬ (s.length * n > 2 ^ 30) := by omega
  have hneg : ¬ ((n : Int) < 0) := by omega
  have hi : inInt64 (n : Int) = true := (inInt64_iff n).2 (by omega)
  by_cases hb : (n : Int) ≤ 2 ^ 30
  · have hb' : ¬ (1073741824 < (n : Int)) := by omega
    simp [evalBinOp, strBinOp, h', hneg, hb']
  · have hx : s = "" := by
      rw [← String.length_eq_zero_iff]
      rcases Nat.eq_zero_or_pos s.length with h0 | h0
      · exact h0
      · have := Nat.mul_le_mul_right n h0
        omega
    subst hx
    have hj : ∀ k, String.join (List.replicate k "") = "" := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, String.join_cons] using ih
    simp [evalBinOp, strBinOp, hneg, hi, hj]

/-- `String#include?` は「続けて現れる」（`List.IsInfix`）こと。 -/
theorem charsHas_iff (t : List Char) : ∀ cs : List Char, charsHas t cs = true ↔ t <:+: cs
  | [] => by
    simp only [charsHas, List.isEmpty_iff]
    constructor
    · rintro rfl; exact List.nil_infix
    · intro h; exact List.eq_nil_of_infix_nil h
  | c :: cs => by
    simp only [charsHas, Bool.or_eq_true, List.isPrefixOf_iff_prefix, charsHas_iff t cs]
    constructor
    · rintro (h | h)
      · exact h.isInfix
      · exact h.trans (List.suffix_cons c cs).isInfix
    · intro h
      exact (List.infix_cons_iff.mp h).imp id id

/-- `chars` の文字列をつなぐと元に戻る。 -/
theorem strChars_join (s : String) : String.join (strChars s) = s := by
  apply String.ext
  simp only [strChars, String.toList_join]
  have : ∀ l : List Char, List.flatMap String.toList (List.map String.singleton l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons c l ih => simp [ih]
  exact this s.toList

theorem strChars_length (s : String) : (strChars s).length = s.length := by
  simp [strChars, String.length]

/-- 空白で分けた単語は、空でなく、空白を含まない。 -/
theorem splitWs_words (cur : List Char) (hc : ∀ x ∈ cur, isRubySpace x = false) :
    ∀ cs : List Char, ∀ w ∈ splitWs cur cs, w ≠ [] ∧ ∀ x ∈ w, isRubySpace x = false
  | [] => by
    intro w hw
    simp only [splitWs] at hw
    split at hw
    · simp at hw
    · rename_i hne
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨by simpa using hne, fun x hx => hc x (List.mem_reverse.mp hx)⟩
  | c :: cs => by
    intro w hw
    simp only [splitWs] at hw
    split at hw
    · split at hw
      · exact splitWs_words [] (by simp) cs w hw
      · rename_i _ hne
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨by simpa using hne, fun x hx => hc x (List.mem_reverse.mp hx)⟩
        · exact splitWs_words [] (by simp) cs w hw
    · rename_i hsp
      refine splitWs_words (c :: cur) ?_ cs w hw
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hsp
      · exact hc x hx

end Send

/-! ## 配列を作る String のメソッド（`split`・`chars`） -/

section Alloc
variable {c : Ctx} {st : St}

@[rubym] theorem dispatch_split (call : Callee) (s : String) :
    dispatch call (.str s) "split" [] c st = allocO "Array" (.arr ((strSplit s none).map .str)) st := rfl
@[rubym] theorem dispatch_split_sep (call : Callee) (s t : String) :
    dispatch call (.str s) "split" [.str t] c st = allocO "Array" (.arr ((strSplit s (some t)).map .str)) st := rfl
@[rubym] theorem dispatch_chars (call : Callee) (s : String) :
    dispatch call (.str s) "chars" [] c st = allocO "Array" (.arr ((strChars s).map .str)) st := rfl

/-- 引数なしの `split` と `split(" ")` は同じ。 -/
theorem strSplit_space (s : String) : strSplit s (some " ") = strSplit s none := by
  simp [strSplit]

/-- 引数なしの `split` の単語は、空でなく、空白を含まない。 -/
theorem strSplit_words (s : String) :
    ∀ w ∈ strSplit s none, w ≠ "" ∧ ∀ x ∈ w.toList, isRubySpace x = false := by
  intro w hw
  simp only [strSplit, List.mem_map] at hw
  obtain ⟨l, hl, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := splitWs_words [] (by simp) s.toList l hl
  refine ⟨fun h => h1 ?_, by simpa using h2⟩
  have := congrArg String.toList h
  simpa using this

end Alloc

/-! ## Array -/

section Array
variable {mode : IntMode} {st : St}

theorem arr_shovel_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) (v : Value) :
    arraySendO mode a "<<" [v] st = (.ok (.ref "Array" a), st.setHeap a (.arr (ys ++ [v]))) := by
  subst hh
  simp [arraySendO, h]

theorem arr_first_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) :
    arraySendO mode a "first" [] st = (.ok (ys.head?.getD .nil), st) := by
  subst hh
  simp [arraySendO, h]

theorem arr_last_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) :
    arraySendO mode a "last" [] st = (.ok (ys.getLast?.getD .nil), st) := by
  subst hh
  simp [arraySendO, h]

theorem arr_empty_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) :
    arraySendO mode a "empty?" [] st = (.ok (.bool ys.isEmpty), st) := by
  subst hh
  simp [arraySendO, h]

theorem arr_reverse_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) :
    arraySendO mode a "reverse" [] st = allocO "Array" (.arr ys.reverse) st := by
  subst hh
  simp [arraySendO, h]

theorem arr_join_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys)
    (sep : String) (ho : ys.any Value.isObj = false) :
    arraySendO mode a "join" [.str sep] st = (.ok (.str (sep.intercalate (ys.map Value.toS))), st) := by
  subst hh
  simp [arraySendO, h, arrJoin, ho, liftE, strDeref_map_of_noObj ho]

/-- 整数の配列の `count(x)` は、`x` の数。 -/
theorem countEqE_ints (x : Int) : ∀ ns : List Int, countEqE mode hp (.int x) (ns.map .int) = .ok (ns.count x)
  | [] => rfl
  | n :: ns => by
    simp only [List.map_cons, countEqE, strDeref_int, evalBinOp_eq, countEqE_ints x ns, List.count_cons]
    by_cases h : n = x <;> simp [h, Value.truthy]

/-- 文字列の配列の `count(x)` は、`x` の数。 -/
theorem countEqE_strs (x : String) : ∀ ss : List String, countEqE mode hp (.str x) (ss.map .str) = .ok (ss.count x)
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, countEqE, strDeref_str, evalBinOp_eq_str, countEqE_strs x ss, List.count_cons]
    by_cases h : s = x <;> simp [h, Value.truthy]

/-- 整数の配列の `include?(x)` は、`x` が要素にあるか。 -/
theorem arr_include_ints_run {a : Nat} {ns : List Int} {hp : Heap} (hh : st.heap = hp)
    (h : arrGet hp a = some (ns.map .int)) (x : Int) :
    arraySendO mode a "include?" [.int x] st = (.ok (.bool (decide (x ∈ ns))), st) := by
  subst hh
  simp [arraySendO, h, countEqE_ints, liftE, Except.map, List.count_pos_iff]

/-- 文字列の配列の `include?(x)` は、`x` が要素にあるか。 -/
theorem arr_include_strs_run {a : Nat} {ss : List String} {hp : Heap} (hh : st.heap = hp)
    (h : arrGet hp a = some (ss.map .str)) (x : String) :
    arraySendO mode a "include?" [.str x] st = (.ok (.bool (decide (x ∈ ss))), st) := by
  subst hh
  simp [arraySendO, h, countEqE_strs, liftE, Except.map, List.count_pos_iff]

end Array

end SpinelSem
