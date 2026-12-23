import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MoneyOperator
import SpinelSem.ExcLemmas
import SpinelSem.ObjectLemmas

/-!
# tests/programs/money_operator.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MoneyOperator.Code.<メソッド名>`）と、
それが評価器と一致すること（`MoneyOperator.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MoneyOperator.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MoneyOperator

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/money_operator.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MoneyOperator.program =
    { stdout := "200\n7\n", error := none }

/-- トップレベルの文の時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := MoneyOperator.«total» :: MoneyOperator.«__sr_plus» :: MoneyOperator.«Money».toMethods ++ []

/-! ### トップレベルの文ごとの状態（意味論で計算したもの） -/

/-- トップレベルの文を実行する前の状態 -/
def st0 : St :=
  { env := [], out := [], heap := [], frames := [] }

/-- 1 番目の文（16 行目 `puts total(Money.new(120), Money.new(80)).yen`）の後の状態 -/
def st1 : St :=
  { env := [], out := ["200\n"], heap := [], frames := [] }

/-- 2 番目の文（17 行目 `puts total(3, 4)`）の後の状態 -/
def st2 : St :=
  { env := [], out := ["7\n", "200\n"], heap := [], frames := [] }

/-! ### トップレベルの文ごとの仕様

`Step<i>`: i 番目の文の前の状態で文を実行した結果。`Call<i>`・`Call<i>_<j>`: i 番目の文の中の（j 番目の）呼び出しの結果。
メソッドを呼ばない文の `Step<i>` は自動で証明した（`step<i>`）。呼び出しの形の文（`f(...)`・`obj.f(...)`・`C.new(...)`・
ブロックつきの `f(...) { ... }`・`obj.f(...) { ... }` と、それを `x = ...`・`puts ...` にしたもの）の `Step<i>` は
`Call<i>` から自動で出る（`step<i>_of_call`）。呼び出しが式の中に入れ子になった文（`puts f(x) + 1`・`s.push(2).push(3)` など）の
`Step<i>` は、文の中の呼び出しごとの仕様 `Call<i>_<j>`（j は評価の順）から自動で出る（`step<i>_of_calls`）。
組み込みのメソッドへのブロックつきの呼び出し（`f(x).each { ... }`）と `&` で Proc を渡す呼び出し（`f(xs, &pr)`）も同じ。
手で書くのは、残りの `Step<i>` と `Call<i>`・`Call<i>_<j>` の証明だけ。 -/

/-- 1 番目の文（16 行目 `puts total(Money.new(120), Money.new(80)).yen`）の仕様: 状態 `st0` で実行すると、`.ok .nil` で状態 `st1` になる。 -/
def Step1 (m : IntMode) : Prop :=
  TopStep m methods (.puts [(.send (.call "total" [(.new "Money" [(.int 120)]), (.new "Money" [(.int 80)])]) "yen" [])])
    st0 (.ok .nil, st1)

/-- 1 番目の文の 1 番目（評価の順）の `Money.new` が呼ぶ `Money#initialize`（1つ目の引数は空のオブジェクト） の仕様: 状態 `st0` で引数 (.obj "Money" []), (.int 120) で呼ぶと、`.ok (.obj "Money" [("@yen", (.int 120))])` で状態 `st0` になる。 -/
def Call1_1 (m : IntMode) : Prop :=
  TopCall m methods "Money#initialize" [(.obj "Money" []), (.int 120)] st0 (.ok (.obj "Money" [("@yen", (.int 120))]), st0)

/-- 1 番目の文の 2 番目（評価の順）の `Money.new` が呼ぶ `Money#initialize`（1つ目の引数は空のオブジェクト） の仕様: 状態 `st0` で引数 (.obj "Money" []), (.int 80) で呼ぶと、`.ok (.obj "Money" [("@yen", (.int 80))])` で状態 `st0` になる。 -/
def Call1_2 (m : IntMode) : Prop :=
  TopCall m methods "Money#initialize" [(.obj "Money" []), (.int 80)] st0 (.ok (.obj "Money" [("@yen", (.int 80))]), st0)

/-- 1 番目の文の 3 番目（評価の順）の 呼び出し `total` の仕様: 状態 `st0` で引数 (.obj "Money" [("@yen", (.int 120))]), (.obj "Money" [("@yen", (.int 80))]) で呼ぶと、`.ok (.obj "Money" [("@yen", (.int 200))])` で状態 `st0` になる。 -/
def Call1_3 (m : IntMode) : Prop :=
  TopCall m methods "total" [(.obj "Money" [("@yen", (.int 120))]), (.obj "Money" [("@yen", (.int 80))])] st0 (.ok (.obj "Money" [("@yen", (.int 200))]), st0)

/-- 1 番目の文の 4 番目（評価の順）の メソッドの呼び出し `Money#yen`（1つ目の引数はレシーバ） の仕様: 状態 `st0` で引数 (.obj "Money" [("@yen", (.int 200))]) で呼ぶと、`.ok (.int 200)` で状態 `st0` になる。 -/
def Call1_4 (m : IntMode) : Prop :=
  TopCall m methods "Money#yen" [(.obj "Money" [("@yen", (.int 200))])] st0 (.ok (.int 200), st0)

/-- 2 番目の文（17 行目 `puts total(3, 4)`）の仕様: 状態 `st1` で実行すると、`.ok .nil` で状態 `st2` になる。 -/
def Step2 (m : IntMode) : Prop :=
  TopStep m methods (.puts [(.call "total" [(.int 3), (.int 4)])])
    st1 (.ok .nil, st2)

/-- 2 番目の文の 呼び出し `total` の仕様: 状態 `st1` で引数 (.int 3), (.int 4) で呼ぶと、`.ok (.int 7)` で状態 `st1` になる。 -/
def Call2 (m : IntMode) : Prop :=
  TopCall m methods "total" [(.int 3), (.int 4)] st1 (.ok (.int 7), st1)

/-- 1 番目の文の仕様は、文の中の呼び出しの仕様 `Call1_1`・`Call1_2`・`Call1_3`・`Call1_4` から出る（自動で証明した）。 -/
theorem step1_of_calls (h1 : ∀ m, Call1_1 m) (h2 : ∀ m, Call1_2 m) (h3 : ∀ m, Call1_3 m) (h4 : ∀ m, Call1_4 m) (m : IntMode) : Step1 m := by
  cases m <;> exact (topStep_of_puts (topArgs_cons (topStep_of_send (topStep_of_call (topArgs_cons (topStep_of_new (topArgs_pure (fun _ => rfl)) (h1 _)) (topArgs_cons (topStep_of_new (topArgs_pure (fun _ => rfl)) (h2 _)) topArgs_nil)) (h3 _)) topArgs_nil (by decide) (h4 _)) topArgs_nil) rfl)

/-- 2 番目の文の仕様は、呼び出しの仕様 `Call2` から出る（自動で証明した）。 -/
theorem step2_of_call (h : ∀ m, Call2 m) (m : IntMode) : Step2 m := by
  cases m <;> exact topStep_puts_call (fun _ => rfl) (h _) rfl

/-- **文ごとの仕様から tests/programs/money_operator.rb 全体の出力が出る**（自動で証明した。手で書くのは仮定の `Step<i>` の証明だけ）。 -/
theorem program_output_of_steps (s1 : ∀ m, Step1 m) (s2 : ∀ m, Step2 m) : ProgramOutput := by
  intro m
  obtain ⟨N1, h1⟩ := s1 m
  obtain ⟨N2, h2⟩ := s2 m
  refine program_output_of_top (ms := methods) (D := 3) (fun _ _ _ => rfl) ⟨N1 + N2, fun k hk => ?_⟩ (by simp)
  rw [show ({ env := [], out := [] } : St) = st0 from rfl,
    denoteTop_drop_step (p := MoneyOperator.program) (n := 3) rfl (h1 k (by omega)),
    denoteTop_drop_step (p := MoneyOperator.program) (n := 4) rfl (h2 k (by omega)),
    denoteTop_drop_end (p := MoneyOperator.program) (n := 5) (by decide)]
  cases m <;> exact RunResult.eq_of_parts (by decide +kernel)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### クラスが定義する演算子

`Money` の `+` は、読む前の書き換え（`harness/source_rewrite.rb`、docs/decisions/2026-12-23-library-rewrite.md）で
メソッド `Money#__sr_op_plus` になり、`a + b` は「a が Money ならそのメソッド、ほかなら組み込みの `+`」を選ぶ関数
`__sr_plus(a, b)` の呼び出しになる。`total(a, b)` の本体は `a + b` だけで、どちらの足し算にも使える。

- `money_plus`: `Money.new(x) + Money.new(y)` は `Money.new(x + y)` と同じ値
- `total_money`・`total_int`: 同じ `total` が、Money には Money の足し算、Integer には Integer の足し算をする

前提: Spinel モードでは `x + y` が int64 に収まる。
-/

/-- `Money.new(x)` の値。 -/
def money (x : Int) : Value := .obj "Money" [("@yen", .int x)]

theorem find_init : methods.find? (ctorName "Money") =
    some (ClassMember.toMethod "Money" (.defn MoneyOperator.Money.«initialize»)) := rfl

theorem find_plus : methods.find? (methodKey "Money" "__sr_op_plus") =
    some (ClassMember.toMethod "Money" (.defn MoneyOperator.Money.«__sr_op_plus»)) := rfl

/-- `Money.new(x)` は、`@yen` が x の値を返す（状態は変えない）。 -/
theorem money_new (x : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) "Money" [.int x] c st = (.ok (money x), st) := by
  refine newObj_of_body' (m := MoneyOperator.Money.«initialize») find_init rfl rfl ?_
  rw [MoneyOperator.Code.Money.«initialize_eq»]
  simp [MoneyOperator.Code.Money.«initialize», MoneyOperator.Money.«initialize», rubym, ctorKey, ivarSet, ivarSetO,
    curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- `m.yen` は `@yen` を返す（状態は変えない）。 -/
theorem money_yen (x : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table methods (k + 1)) (money x) "yen" [] c st = (.ok (.int x), st) := by
  have := dispatch_reader (ms := methods) (k := k) (cls := "Money") (x := "yen") (fs := [("@yen", .int x)]) (c := c)
    (st := st) (eq_false (by decide)) rfl
  simpa [money, Env.lookup, List.lookup] using this

/-- Integer は Money ではない（組み込みのクラスの祖先は、ファイルのクラスによらない）。 -/
theorem isA_int (h : Heap) (x : Int) : isAVH h (.int x) "Money" = false := by
  have e : ∀ n, ancestorsH h n "Integer" = classAncestors "Integer" := fun n => by cases n <;> rfl
  show (ancestorsH h h.length "Integer").contains "Money" = false
  rw [e]; decide

theorem mem_withIncl {ms l : List String} {c : String} (h : c ∈ l) : c ∈ withIncl ms l := by
  cases l with
  | nil => simp at h
  | cons d l => simp only [withIncl, List.mem_cons, List.mem_append] at h ⊢; rcases h with h | h <;> simp [h]

/-- Money の値は Money（どのクラスの祖先にも自分自身が入る）。 -/
theorem isA_money (h : Heap) (x : Int) : isAVH h (money x) "Money" = true := by
  have e : ∀ n, "Money" ∈ ancestorsH h n "Money" := fun n => by
    cases n with
    | zero => show "Money" ∈ classAncestors "Money"; decide
    | succ n =>
      rw [ancestorsH, ite_eq_right (by decide)]
      refine mem_withIncl ?_
      have hc : "Money" ∈ classAncestors "Money" := by decide
      split
      · split
        · simp
        · split
          · simp
          · split <;> simp [hc]
      · exact hc
  show (ancestorsH h h.length "Money").contains "Money" = true
  simpa using e h.length

/-- Integer どうしの `x + y` は、書き換えた後も Integer の足し算（状態は変えない）。 -/
theorem int_plus (x y : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (x + y)) :
    table methods (k + 1) "__sr_plus" [.int x, .int y] c st = (.ok (.int (x + y)), st) := by
  refine table_call_pure { st with env := [("r", .int x), ("a", .int y)] } (m := MoneyOperator.«__sr_plus») rfl rfl ?_ rfl
  show denote (table methods k) MoneyOperator.«__sr_plus».body c { st with env := [("r", .int x), ("a", .int y)] } = _
  rw [MoneyOperator.Code.«__sr_plus_eq»]
  simp [rubym, MoneyOperator.Code.«__sr_plus», isAM_run, isA_int, binop_int, evalBinOp_add h]

/-- **`Money.new(x) + Money.new(y)` は `Money.new(x + y)`**（状態は変えない）。 -/
theorem money_plus (x y : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (x + y)) :
    table methods (k + 3) "__sr_plus" [money x, money y] c st = (.ok (money (x + y)), st) := by
  have op : ∀ st : St, table methods (k + 2) (methodKey "Money" "__sr_op_plus") [money x, money y] c st =
      (.ok (money (x + y)), st) := by
    intro st
    refine table_call_pure { st with env := [(selfKey, money x), ("other", money y)] }
      (m := ClassMember.toMethod "Money" (.defn MoneyOperator.Money.«__sr_op_plus»)) find_plus rfl ?_ rfl
    show denote (table methods (k + 1)) MoneyOperator.Money.«__sr_op_plus».body c
      { st with env := [(selfKey, money x), ("other", money y)] } = _
    rw [MoneyOperator.Code.Money.«__sr_op_plus_eq»]
    have hi : ivar "@yen" c { st with env := [(selfKey, money x), ("other", money y)] } =
        (.ok (.int x), { st with env := [(selfKey, money x), ("other", money y)] }) := by
      rw [ivar_run_of (fs := [("@yen", .int x)]) _ (by simp [curFields, money, List.lookup, ctorKey, selfKey])]
      rfl
    simp only [MoneyOperator.Code.Money.«__sr_op_plus», RubyM.bind_run, hi, bindO_ok, var_run,
      show Env.lookup [(selfKey, money x), ("other", money y)] "other" = money y from rfl,
      money_yen, int_plus x y k c _ h, money_new]
  refine table_call_pure { st with env := [("r", money x), ("a", money y)] } (m := MoneyOperator.«__sr_plus») rfl rfl ?_ rfl
  show denote (table methods (k + 2)) MoneyOperator.«__sr_plus».body c { st with env := [("r", money x), ("a", money y)] } = _
  rw [MoneyOperator.Code.«__sr_plus_eq»]
  have hd : ∀ st : St, dispatch (table methods (k + 2)) (money x) "__sr_op_plus" [money y] c st =
      (.ok (money (x + y)), st) := fun st => by
    rw [show money x = .obj "Money" [("@yen", .int x)] from rfl, dispatch_obj _ _ _ (eq_false (by decide)) _ (by decide)]
    exact op st
  simp [rubym, MoneyOperator.Code.«__sr_plus», isAM_run, isA_money]
  exact hd _

/-- **`total` に Money を渡すと、Money の足し算をする**（状態は変えない）。 -/
theorem total_money (x y : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (x + y)) :
    table methods (k + 4) "total" [money x, money y] c st = (.ok (money (x + y)), st) := by
  refine table_call_pure { st with env := [("a", money x), ("b", money y)] } (m := MoneyOperator.«total») rfl rfl ?_ rfl
  show denote (table methods (k + 3)) MoneyOperator.«total».body c { st with env := [("a", money x), ("b", money y)] } = _
  rw [MoneyOperator.Code.«total_eq»]
  simp [rubym, MoneyOperator.Code.«total»]
  exact money_plus x y k c _ h

/-- **同じ `total` に Integer を渡すと、Integer の足し算をする**（状態は変えない）。 -/
theorem total_int (x y : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (x + y)) :
    table methods (k + 2) "total" [.int x, .int y] c st = (.ok (.int (x + y)), st) := by
  refine table_call_pure { st with env := [("a", .int x), ("b", .int y)] } (m := MoneyOperator.«total») rfl rfl ?_ rfl
  show denote (table methods (k + 1)) MoneyOperator.«total».body c { st with env := [("a", .int x), ("b", .int y)] } = _
  rw [MoneyOperator.Code.«total_eq»]
  simp [rubym, MoneyOperator.Code.«total»]
  exact int_plus x y k c _ h

/-- トップレベルの値は小さいので、どちらのモードでも範囲に収まる。 -/
theorem fits_small (m : IntMode) (n : Int) (h0 : 0 ≤ n) (h1 : n ≤ 1000) : Fits m n := fits_of_nonneg h0 (by omega)

theorem call1_1 (m : IntMode) : Call1_1 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact money_new 120 k { mode := m, fuel := k + 1 } st0⟩

theorem call1_2 (m : IntMode) : Call1_2 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact money_new 80 k { mode := m, fuel := k + 1 } st0⟩

theorem call1_3 (m : IntMode) : Call1_3 m :=
  ⟨4, fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact total_money 120 80 k _ st0 (fits_small m _ (by decide) (by decide))⟩

theorem call1_4 (m : IntMode) : Call1_4 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact money_yen 200 k { mode := m, fuel := k + 1 } st0⟩

theorem call2 (m : IntMode) : Call2 m :=
  ⟨2, fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact total_int 3 4 k _ st1 (fits_small m _ (by decide) (by decide))⟩

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_calls call1_1 call1_2 call1_3 call1_4) (step2_of_call call2)

end SpinelSem.Specs.MoneyOperator
