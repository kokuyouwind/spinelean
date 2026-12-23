import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BlankValues
import SpinelSem.BuiltinLemmas
import SpinelSem.ExcLemmas
import SpinelSem.PatternMatchLemmas

/-!
# tests/programs/blank_values.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BlankValues.Code.<メソッド名>`）と、
それが評価器と一致すること（`BlankValues.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BlankValues.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BlankValues

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/blank_values.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BlankValues.program =
    { stdout := "1\n[0]\n[3]\n7\n", error := none }

/-- トップレベルの文の時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := [BlankValues.«or_default», BlankValues.«__sr_on_blank_p», BlankValues.«__sr_Array_blank_p», BlankValues.«__sr_NilClass_blank_p», BlankValues.«__sr_Object_blank_p»]

/-! ### トップレベルの文ごとの状態（意味論で計算したもの） -/

/-- トップレベルの文を実行する前の状態 -/
def st0 : St :=
  { env := [], out := [], heap := [], frames := [] }

/-- 1 番目の文（16 行目 `p or_default(nil, 1)`）の後の状態 -/
def st1 : St :=
  { env := [], out := ["1\n"], heap := [], frames := [] }

/-- 2 番目の文（17 行目 `p or_default([], [0])`）の 1 番目の呼び出しの前の状態 -/
def st1_1a : St :=
  { env := [], out := ["1\n"], heap := [(.arr []), (.arr [(.int 0)])], frames := [] }

/-- 2 番目の文（17 行目 `p or_default([], [0])`）の後の状態 -/
def st2 : St :=
  { env := [], out := ["[0]\n", "1\n"], heap := [(.arr []), (.arr [(.int 0)])], frames := [] }

/-- 3 番目の文（18 行目 `p or_default([3], [0])`）の 1 番目の呼び出しの前の状態 -/
def st2_1a : St :=
  { env := [], out := ["[0]\n", "1\n"], heap := [(.arr []), (.arr [(.int 0)]), (.arr [(.int 3)]), (.arr [(.int 0)])], frames := [] }

/-- 3 番目の文（18 行目 `p or_default([3], [0])`）の後の状態 -/
def st3 : St :=
  { env := [], out := ["[3]\n", "[0]\n", "1\n"], heap := [(.arr []), (.arr [(.int 0)]), (.arr [(.int 3)]), (.arr [(.int 0)])], frames := [] }

/-- 4 番目の文（19 行目 `p or_default(7, 1)`）の後の状態 -/
def st4 : St :=
  { env := [], out := ["7\n", "[3]\n", "[0]\n", "1\n"], heap := [(.arr []), (.arr [(.int 0)]), (.arr [(.int 3)]), (.arr [(.int 0)])], frames := [] }

/-! ### トップレベルの文ごとの仕様

`Step<i>`: i 番目の文の前の状態で文を実行した結果。`Call<i>`・`Call<i>_<j>`: i 番目の文の中の（j 番目の）呼び出しの結果。
メソッドを呼ばない文の `Step<i>` は自動で証明した（`step<i>`）。呼び出しの形の文（`f(...)`・`obj.f(...)`・`C.new(...)`・
ブロックつきの `f(...) { ... }`・`obj.f(...) { ... }` と、それを `x = ...`・`puts ...` にしたもの）の `Step<i>` は
`Call<i>` から自動で出る（`step<i>_of_call`）。呼び出しが式の中に入れ子になった文（`puts f(x) + 1`・`s.push(2).push(3)` など）の
`Step<i>` は、文の中の呼び出しごとの仕様 `Call<i>_<j>`（j は評価の順）から自動で出る（`step<i>_of_calls`）。
組み込みのメソッドへのブロックつきの呼び出し（`f(x).each { ... }`）と `&` で Proc を渡す呼び出し（`f(xs, &pr)`）も同じ。
手で書くのは、残りの `Step<i>` と `Call<i>`・`Call<i>_<j>` の証明だけ。 -/

/-- 1 番目の文（16 行目 `p or_default(nil, 1)`）の仕様: 状態 `st0` で実行すると、`.ok (.int 1)` で状態 `st1` になる。 -/
def Step1 (m : IntMode) : Prop :=
  TopStep m methods (.pOut [(.call "or_default" [.nil, (.int 1)])])
    st0 (.ok (.int 1), st1)

/-- 1 番目の文の 1 番目（評価の順）の 呼び出し `or_default` の仕様: 状態 `st0` で引数 .nil, (.int 1) で呼ぶと、`.ok (.int 1)` で状態 `st0` になる。 -/
def Call1_1 (m : IntMode) : Prop :=
  TopCall m methods "or_default" [.nil, (.int 1)] st0 (.ok (.int 1), st0)

/-- 2 番目の文（17 行目 `p or_default([], [0])`）の仕様: 状態 `st1` で実行すると、`.ok (.ref "Array" 1)` で状態 `st2` になる。 -/
def Step2 (m : IntMode) : Prop :=
  TopStep m methods (.pOut [(.call "or_default" [(.arr []), (.arr [(.int 0)])])])
    st1 (.ok (.ref "Array" 1), st2)

/-- 2 番目の文の 1 番目（評価の順）の 呼び出し `or_default` の仕様: 状態 `st1_1a` で引数 (.ref "Array" 0), (.ref "Array" 1) で呼ぶと、`.ok (.ref "Array" 1)` で状態 `st1_1a` になる。 -/
def Call2_1 (m : IntMode) : Prop :=
  TopCall m methods "or_default" [(.ref "Array" 0), (.ref "Array" 1)] st1_1a (.ok (.ref "Array" 1), st1_1a)

/-- 3 番目の文（18 行目 `p or_default([3], [0])`）の仕様: 状態 `st2` で実行すると、`.ok (.ref "Array" 2)` で状態 `st3` になる。 -/
def Step3 (m : IntMode) : Prop :=
  TopStep m methods (.pOut [(.call "or_default" [(.arr [(.int 3)]), (.arr [(.int 0)])])])
    st2 (.ok (.ref "Array" 2), st3)

/-- 3 番目の文の 1 番目（評価の順）の 呼び出し `or_default` の仕様: 状態 `st2_1a` で引数 (.ref "Array" 2), (.ref "Array" 3) で呼ぶと、`.ok (.ref "Array" 2)` で状態 `st2_1a` になる。 -/
def Call3_1 (m : IntMode) : Prop :=
  TopCall m methods "or_default" [(.ref "Array" 2), (.ref "Array" 3)] st2_1a (.ok (.ref "Array" 2), st2_1a)

/-- 4 番目の文（19 行目 `p or_default(7, 1)`）の仕様: 状態 `st3` で実行すると、`.ok (.int 7)` で状態 `st4` になる。 -/
def Step4 (m : IntMode) : Prop :=
  TopStep m methods (.pOut [(.call "or_default" [(.int 7), (.int 1)])])
    st3 (.ok (.int 7), st4)

/-- 4 番目の文の 1 番目（評価の順）の 呼び出し `or_default` の仕様: 状態 `st3` で引数 (.int 7), (.int 1) で呼ぶと、`.ok (.int 7)` で状態 `st3` になる。 -/
def Call4_1 (m : IntMode) : Prop :=
  TopCall m methods "or_default" [(.int 7), (.int 1)] st3 (.ok (.int 7), st3)

/-- 1 番目の文の仕様は、文の中の呼び出しの仕様 `Call1_1` から出る（自動で証明した）。 -/
theorem step1_of_calls (h1 : ∀ m, Call1_1 m) (m : IntMode) : Step1 m := by
  cases m <;> exact (topStep_of_p (topArgs_cons (topStep_of_call (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil) rfl rfl)

/-- 2 番目の文の仕様は、文の中の呼び出しの仕様 `Call2_1` から出る（自動で証明した）。 -/
theorem step2_of_calls (h1 : ∀ m, Call2_1 m) (m : IntMode) : Step2 m := by
  cases m <;> exact (topStep_of_p (topArgs_cons (topStep_of_call (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil) rfl rfl)

/-- 3 番目の文の仕様は、文の中の呼び出しの仕様 `Call3_1` から出る（自動で証明した）。 -/
theorem step3_of_calls (h1 : ∀ m, Call3_1 m) (m : IntMode) : Step3 m := by
  cases m <;> exact (topStep_of_p (topArgs_cons (topStep_of_call (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil) rfl rfl)

/-- 4 番目の文の仕様は、文の中の呼び出しの仕様 `Call4_1` から出る（自動で証明した）。 -/
theorem step4_of_calls (h1 : ∀ m, Call4_1 m) (m : IntMode) : Step4 m := by
  cases m <;> exact (topStep_of_p (topArgs_cons (topStep_of_call (topArgs_pure (fun _ => rfl)) (h1 _)) topArgs_nil) rfl rfl)

/-- **文ごとの仕様から tests/programs/blank_values.rb 全体の出力が出る**（自動で証明した。手で書くのは仮定の `Step<i>` の証明だけ）。 -/
theorem program_output_of_steps (s1 : ∀ m, Step1 m) (s2 : ∀ m, Step2 m) (s3 : ∀ m, Step3 m) (s4 : ∀ m, Step4 m) : ProgramOutput := by
  intro m
  obtain ⟨N1, h1⟩ := s1 m
  obtain ⟨N2, h2⟩ := s2 m
  obtain ⟨N3, h3⟩ := s3 m
  obtain ⟨N4, h4⟩ := s4 m
  refine program_output_of_top (ms := methods) (D := 5) (fun _ _ _ => rfl) ⟨N1 + N2 + N3 + N4, fun k hk => ?_⟩ (by simp)
  rw [show ({ env := [], out := [] } : St) = st0 from rfl,
    denoteTop_drop_step (p := BlankValues.program) (n := 5) rfl (h1 k (by omega)),
    denoteTop_drop_step (p := BlankValues.program) (n := 6) rfl (h2 k (by omega)),
    denoteTop_drop_step (p := BlankValues.program) (n := 7) rfl (h3 k (by omega)),
    denoteTop_drop_step (p := BlankValues.program) (n := 8) rfl (h4 k (by omega)),
    denoteTop_drop_end (p := BlankValues.program) (n := 9) (by decide)]
  cases m <;> exact RunResult.eq_of_parts (by decide +kernel)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 組み込みのクラスを開いて足したメソッド

`Object`・`NilClass`・`Array` を開いて足した `blank?` は、読む前の書き換え（`harness/source_rewrite_core.rb`、
docs/decisions/2026-12-23-core-class-rewrite.md）で、受け手を引数にとる関数 `__sr_Object_blank_p` などになり、`x.blank?` は
「x が Array なら Array の、nil なら NilClass の、ほかは Object の `blank?`」を選ぶ関数 `__sr_on_blank_p(x)` の呼び出しになる。

`or_default(x, d)` が、nil と空の配列には d を、中身のある配列と整数にはその値自身を返すことを示す。どれも状態を変えない。
d はどの値でもよい。
-/

/-- Object の `blank?` は、どの値にも false を返す。 -/
theorem object_blank (v : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_Object_blank_p" [v] c st = (.ok (.bool false), st) :=
  table_call_pure { st with env := [("__sr_self", v)] } (m := BlankValues.«__sr_Object_blank_p») rfl rfl rfl rfl

/-- NilClass の `blank?` は true を返す。 -/
theorem nil_blank (v : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_NilClass_blank_p" [v] c st = (.ok (.bool true), st) :=
  table_call_pure { st with env := [("__sr_self", v)] } (m := BlankValues.«__sr_NilClass_blank_p») rfl rfl rfl rfl

/-- Array の `blank?` は、配列が空かを返す。 -/
theorem array_blank (a : Nat) (xs : List Value) (k : Nat) (c : Ctx) (st : St) (h : arrGet st.heap a = some xs) :
    table methods (k + 1) "__sr_Array_blank_p" [.ref "Array" a] c st = (.ok (.bool xs.isEmpty), st) := by
  refine table_call_pure { st with env := [("__sr_self", .ref "Array" a)] } (m := BlankValues.«__sr_Array_blank_p») rfl rfl ?_ rfl
  show denote (table methods k) BlankValues.«__sr_Array_blank_p».body c { st with env := [("__sr_self", .ref "Array" a)] } = _
  rw [BlankValues.Code.«__sr_Array_blank_p_eq»]
  simp only [BlankValues.Code.«__sr_Array_blank_p», RubyM.bind_run, var_run, bindO_ok,
    show Env.lookup [("__sr_self", .ref "Array" a)] "__sr_self" = .ref "Array" a from rfl]
  rw [dispatch_array]
  exact arr_empty_run rfl h

theorem isAVH_nil (h : Heap) : isAVH h .nil "Array" = false ∧ isAVH h .nil "NilClass" = true := ⟨rfl, rfl⟩

theorem isAVH_int (h : Heap) (n : Int) : isAVH h (.int n) "Array" = false ∧ isAVH h (.int n) "NilClass" = false := ⟨rfl, rfl⟩

/-- `x.blank?` で呼ばれるメソッドは、x のクラスで決まる。 -/
theorem on_blank (v : Value) (b : Bool) (k : Nat) (c : Ctx) (st : St)
    (h : (v = .nil ∧ b = true) ∨ (∃ n, v = .int n ∧ b = false) ∨ (∃ a xs, v = .ref "Array" a ∧ arrGet st.heap a = some xs ∧ b = xs.isEmpty)) :
    table methods (k + 2) "__sr_on_blank_p" [v] c st = (.ok (.bool b), st) := by
  refine table_call_pure { st with env := [("r", v)] } (m := BlankValues.«__sr_on_blank_p») rfl rfl ?_ rfl
  show denote (table methods (k + 1)) BlankValues.«__sr_on_blank_p».body c { st with env := [("r", v)] } = _
  rw [BlankValues.Code.«__sr_on_blank_p_eq»]
  rcases h with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨a, xs, rfl, hx, rfl⟩
  · simp [rubym, BlankValues.Code.«__sr_on_blank_p», isAM_run, isAVH_nil, nil_blank]
  · simp [rubym, BlankValues.Code.«__sr_on_blank_p», isAM_run, isAVH_int, object_blank]
  · simp [rubym, BlankValues.Code.«__sr_on_blank_p», isAM_run, isAVH_arr_array]
    exact array_blank a xs k c _ hx

/-- `x.blank?` の値が b のとき、`or_default(x, d)` は b なら d、そうでなければ x を返す。 -/
theorem or_default_of_blank (x d : Value) (b : Bool) (k : Nat) (c : Ctx) (st : St)
    (h : ∀ st' : St, st'.heap = st.heap → table methods k "__sr_on_blank_p" [x] c st' = (.ok (.bool b), st')) :
    table methods (k + 1) "or_default" [x, d] c st = (.ok (if b then d else x), st) := by
  refine table_call_pure { st with env := [("x", x), ("d", d)] } (m := BlankValues.«or_default») rfl rfl ?_ rfl
  show denote (table methods k) BlankValues.«or_default».body c { st with env := [("x", x), ("d", d)] } = _
  rw [BlankValues.Code.«or_default_eq»]
  cases b <;> simp [rubym, BlankValues.Code.«or_default», h { st with env := [("x", x), ("d", d)] } rfl]

/-- **`or_default(nil, d)` は d**（状態は変えない）。 -/
theorem or_default_nil (d : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 3) "or_default" [.nil, d] c st = (.ok d, st) :=
  or_default_of_blank .nil d true _ c st fun st' _ => on_blank _ _ k c st' (.inl ⟨rfl, rfl⟩)

/-- **整数 n の `or_default(n, d)` は n**（0 でも。状態は変えない）。 -/
theorem or_default_int (n : Int) (d : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 3) "or_default" [.int n, d] c st = (.ok (.int n), st) :=
  or_default_of_blank (.int n) d false _ c st fun st' _ => on_blank _ _ k c st' (.inr (.inl ⟨n, rfl, rfl⟩))

/-- **配列の `or_default(xs, d)` は、xs が空なら d、そうでなければ xs 自身**（状態は変えない）。 -/
theorem or_default_array (a : Nat) (xs : List Value) (d : Value) (k : Nat) (c : Ctx) (st : St)
    (h : arrGet st.heap a = some xs) :
    table methods (k + 3) "or_default" [.ref "Array" a, d] c st =
      (.ok (if xs.isEmpty then d else .ref "Array" a), st) :=
  or_default_of_blank (.ref "Array" a) d xs.isEmpty _ c st fun st' hs =>
    on_blank _ _ k c st' (.inr (.inr ⟨a, xs, rfl, by rw [hs]; exact h, rfl⟩))

theorem call1_1 (m : IntMode) : Call1_1 m :=
  ⟨3, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact or_default_nil _ k _ _⟩

theorem call2_1 (m : IntMode) : Call2_1 m :=
  ⟨3, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact or_default_array 0 [] _ k _ _ rfl⟩

theorem call3_1 (m : IntMode) : Call3_1 m :=
  ⟨3, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact or_default_array 2 [.int 3] _ k _ _ rfl⟩

theorem call4_1 (m : IntMode) : Call4_1 m :=
  ⟨3, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact or_default_int 7 _ k _ _⟩

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_calls call1_1) (step2_of_calls call2_1) (step3_of_calls call3_1) (step4_of_calls call4_1)

end SpinelSem.Specs.BlankValues
