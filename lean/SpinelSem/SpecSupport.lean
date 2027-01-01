import SpinelSem.HeapLemmas
import SpinelSem.ObjectLemmas
import SpinelSem.OutputCheck

/-!
# `bin/spinelean spec` が作る証明のひな形の共通の補題

`bin/spinelean spec FILE.rb Module` は、Ruby のファイル全体の出力の定理を `lean/SpinelSem/Specs/<Module>.lean` に書き出す。
その証明は、決めた fuel の評価器をカーネルに計算させ（`run_output`）、`program_output_of_run` で
「十分大きいすべての fuel で同じ結果」の形にする。ここにあるのはそのための補題だけで、意味論の定義は変えない。
-/

namespace SpinelSem

/-- `RunResult` の2つの欄（stdout と、止まった理由）が決まれば、`RunResult` が決まる。
（`RunResult` 自体には `DecidableEq` がないので、`decide` には欄ごとの等式を渡す） -/
theorem RunResult.eq_of_parts {r : RunResult} {s : String} {e : Option Error} (h : r.stdout = s ∧ r.error = e) :
    r = { stdout := s, error := e } := by
  cases r; simp_all

/-- **プログラム全体の出力の定理の形**: fuel `F` で計算した結果の stdout が `s`、止まった理由が `e`（fuel 切れでない）なら、
`F` 以上のすべての fuel で `runProgram` の結果は `{ stdout := s, error := e }`。 -/
theorem program_output_of_run {m : IntMode} {p : Program} {F : Nat} {s : String} {e : Option Error}
    (h : (runProgram m F p).stdout = s ∧ (runProgram m F p).error = e) (he : e ≠ some .outOfFuel) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel p = { stdout := s, error := e } :=
  runProgram_of_fuel (RunResult.eq_of_parts h) he

/-- 整数1つを `puts` した行は、DSL の `expected` と同じ。 -/
theorem expectedLines_int (v : Int) : expectedLines [.int v] = DSL.expected v := by
  simp [expectedLines, DSL.expected]

/-! ## トップレベルの文ごとの仕様（docs/decisions/2026-12-01-balas-top-steps.md）

`bin/spinelean add --by-spec` は、トップレベルに代入やループがあるプログラムでも、トップレベルの文ごとに
「この状態でこの文を実行すると、この結果（値と次の状態）になる」（`TopStep`）の主張を作る。
状態は意味論で計算した具体的な項で、それぞれの文の主張をつなぐと全体の出力が出る（`program_output_of_top`）。

- メソッドを呼ばない文は、評価器で計算して `decide +kernel` で示す（`topStep_of_eval`）
- `f(...)`・`x = f(...)`・`puts f(...)`（引数は状態を読むだけの式）の文は、呼び出しの結果（`TopCall`）から示す（`topStep_call` など）
- ほかの文は、文の主張を手で示す -/

/-- **トップレベルの文1つの仕様**: 呼び出しの深さと上限 `k` を十分大きくすると、メソッド表 `ms`・状態 `st` で式 `e` を実行した結果が `r`。 -/
def TopStep (m : IntMode) (ms : Methods) (e : Expr) (st : St) (r : Outcome Value) : Prop :=
  ∃ N, ∀ k, N ≤ k → denote (table ms k) e { mode := m, fuel := k } st = r

/-- **トップレベルの呼び出し1つの仕様**: 深さ `k` を十分大きくすると、状態 `st` でメソッド `f` を引数の値 `vs` で呼んだ結果が `r`。 -/
def TopCall (m : IntMode) (ms : Methods) (f : String) (vs : List Value) (st : St) (r : Outcome Value) : Prop :=
  ∃ N, ∀ k, N ≤ k → table ms k f vs { mode := m, fuel := k } st = r

/-- ヒープの中身の比較（Proc は本体の式を比べる手段がないので、いつも false）。 -/
def HeapObj.beqNP : HeapObj → HeapObj → Bool
  | .fields a, .fields b => decide (a = b)
  | .arr a, .arr b => decide (a = b)
  | .cell a, .cell b => decide (a = b)
  | .home, .home => true
  | .hash a d n, .hash b d' n' => decide (a = b) && decide (d = d') && decide (n = n')
  | .byteStr e a, .byteStr f b => decide (e = f) && decide (a = b)
  | .bin a, .bin b => decide (a = b)
  | _, _ => false

theorem HeapObj.eq_of_beqNP : ∀ {a b : HeapObj}, a.beqNP b = true → a = b
  | .fields _, .fields _, h | .arr _, .arr _, h | .cell _, .cell _, h => by simp_all [HeapObj.beqNP]
  | .home, .home, _ => rfl
  | .hash _ _ _, .hash _ _ _, h => by simp_all [HeapObj.beqNP]
  | .byteStr _ _, .byteStr _ _, h => by simp_all [HeapObj.beqNP]
  | .bin _, .bin _, h => by simp_all [HeapObj.beqNP]
  | .fields _, .arr _, h | .fields _, .cell _, h | .fields _, .proc _ _ _ _, h | .fields _, .home, h
  | .fields _, .hash _ _ _, h | .arr _, .fields _, h | .arr _, .cell _, h | .arr _, .proc _ _ _ _, h
  | .arr _, .home, h | .arr _, .hash _ _ _, h | .cell _, .fields _, h | .cell _, .arr _, h
  | .cell _, .proc _ _ _ _, h | .cell _, .home, h | .cell _, .hash _ _ _, h | .proc _ _ _ _, _, h
  | .home, .fields _, h | .home, .arr _, h | .home, .cell _, h | .home, .proc _ _ _ _, h | .home, .hash _ _ _, h
  | .hash _ _ _, .fields _, h | .hash _ _ _, .arr _, h | .hash _ _ _, .cell _, h | .hash _ _ _, .proc _ _ _ _, h
  | .hash _ _ _, .home, h => by simp [HeapObj.beqNP] at h

def heapBeqNP : Heap → Heap → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beqNP b && heapBeqNP as bs
  | _, _ => false

theorem eq_of_heapBeqNP : ∀ {a b : Heap}, heapBeqNP a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [heapBeqNP, Bool.and_eq_true] at h
    rw [HeapObj.eq_of_beqNP h.1, eq_of_heapBeqNP h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [heapBeqNP] at h

def excBeq : Except Error Value → Except Error Value → Bool
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

theorem eq_of_excBeq : ∀ {a b : Except Error Value}, excBeq a b = true → a = b
  | .ok _, .ok _, h | .error _, .error _, h => by simp_all [excBeq]
  | .ok _, .error _, h | .error _, .ok _, h => by simp [excBeq] at h

/-- 評価の結果の比較（`decide +kernel` で計算できる形。ヒープに Proc があれば false）。 -/
def outcomeBeqNP (a b : Outcome Value) : Bool :=
  excBeq a.1 b.1 && decide (a.2.env = b.2.env) && decide (a.2.out = b.2.out) && heapBeqNP a.2.heap b.2.heap &&
    decide (a.2.frames = b.2.frames)

theorem eq_of_outcomeBeqNP {a b : Outcome Value} (h : outcomeBeqNP a b = true) : a = b := by
  obtain ⟨a1, ⟨ae, ao, ah, af⟩⟩ := a
  obtain ⟨b1, ⟨be, bo, bh, bf⟩⟩ := b
  simp only [outcomeBeqNP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, rfl⟩, rfl⟩, h4⟩, rfl⟩ := h
  rw [eq_of_excBeq h1, eq_of_heapBeqNP h4]

/-- **メソッドを呼ばない文などの仕様を評価器の計算から示す**: fuel `F` の評価器の結果が `r`（fuel 切れでない）なら、`TopStep`。
`h` は `decide +kernel` で計算する。 -/
theorem topStep_of_eval {m : IntMode} {ms : Methods} {e : Expr} {st : St} {r : Outcome Value} {F : Nat}
    (h : outcomeBeqNP (eval m ms F e st) r = true) (hr : Conv r) : TopStep m ms e st r := by
  have he := eq_of_outcomeBeqNP h
  exact ⟨F, fun k hk => (denote_of_eval hk hk (he ▸ hr)).trans he⟩

/-- 文 `f(args)` の仕様を、引数の評価と呼び出しの仕様から示す。 -/
theorem topStep_call {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = (.ok vs, st1))
    (hc : TopCall m ms f vs st1 r) : TopStep m ms (.call f args) st r := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by rw [denote_call, ha, bindO_ok, hN k hk]⟩

/-- 文 `x = f(args)` の仕様を、引数の評価と呼び出しの仕様から示す。 -/
theorem topStep_assign_call {m : IntMode} {ms : Methods} {x f : String} {args : List Expr} {st st1 : St}
    {vs : List Value} {r r' : Outcome Value}
    (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = (.ok vs, st1))
    (hc : TopCall m ms f vs st1 r) (hr : bindO r (fun v st' => (.ok v, { st' with env := st'.env.set x v })) = r') :
    TopStep m ms (.assign x (.call f args)) st r' := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by rw [denote_assign, denote_call, ha, bindO_ok, hN k hk, hr]⟩

/-- 文 `puts f(args)` の仕様を、引数の評価と呼び出しの仕様から示す。 -/
theorem topStep_puts_call {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {st st1 : St}
    {vs : List Value} {r r' : Outcome Value}
    (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = (.ok vs, st1))
    (hc : TopCall m ms f vs st1 r) (hr : bindO r (fun v st' => putsO [v] st') = r') :
    TopStep m ms (.puts [.call f args]) st r' := by
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun k hk => ?_⟩
  rw [denote_puts, denoteArgs_cons, denote_call, ha, bindO_ok, hN k hk, ← hr]
  rcases r with ⟨_ | v, st2⟩ <;> rfl

/-! ### オブジェクトのメソッドの呼び出しと `C.new`（docs/decisions/2026-12-01-balas-send-steps.md）

`obj.f(args)`・`C.new(args)` の文も、`f(args)` と同じく呼び出しの仕様（`TopCall`）から示す。呼ぶメソッドは、レシーバが
ユーザー定義のクラス `C` のオブジェクトなら表の `C#f`（レシーバを1つ目の引数にする）、`C.new` なら `C#initialize`
（空のオブジェクト `.obj C []` を1つ目の引数にする）。 -/

/-- ユーザー定義のクラスのオブジェクトへの呼び出しは、表のメソッド `C#f` をレシーバを1つ目の引数にして呼ぶ。 -/
theorem dispatchO_of_userTarget {mode : IntMode} {inv : String → List Value → St → Outcome Value} {v : Value}
    {f g : String} (h : userTarget v f = some g) (vs : List Value) (st : St) :
    dispatchO mode inv v f vs st = inv g (v :: vs) st := by
  cases v with
  | obj c fs =>
    simp only [userTarget] at h
    by_cases h1 : f = allocName ∨ f = "initialize"
    · simp [h1] at h
    · simp only [h1, ite_false, Option.some.injEq] at h
      subst h
      have ha : ¬ f = allocName := fun e => h1 (.inl e)
      have hi : ¬ f = "initialize" := fun e => h1 (.inr e)
      simp [dispatchO, ha, hi]
  | ref c a =>
    simp only [userTarget] at h
    by_cases hS : c = "String"
    · subst hS
      by_cases hb : (f = "split" ∨ f = "chars" ∨ f = "<=>" ∨ isBuiltinMethod "String" f = true ∨
          isReservedOpen "String" f = true ∨ f = "%fresh")
      · simp only [hb, ite_true] at h; cases h
      · simp only [hb, ite_true, ite_false, Option.some.injEq] at h
        subst h
        have hp : ¬ f = "+@" := by
          rintro rfl; exact hb (.inr (.inr (.inr (.inl (by decide)))))
        have ht : ¬ f = "to_s" := by
          rintro rfl; exact hb (.inr (.inr (.inr (.inl (by decide)))))
        have hts : ¬ f = "to_str" := by
          rintro rfl; exact hb (.inr (.inr (.inr (.inl (by decide)))))
        simp only [not_or] at hb
        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
        have hg : ¬ f = "gsub" := by rintro rfl; exact hb4 (by decide)
        have hgb : ¬ f = "gsub!" := by rintro rfl; exact hb4 (by decide)
        simp [dispatchO, strRefSendO, hp, ht, hts, hg, hgb, hb1, hb2, hb3, hb4, hb5, hb6]
    simp only [hS, ite_false] at h
    by_cases h1 : c = "Array" ∨ c = "Hash" ∨ c = "Proc" ∨ f = allocName ∨ f = "initialize"
    · rcases h1 with h1 | h1 | h1 | h1 | h1 <;> simp [h1] at h
    · simp only [h1, ite_false, Option.some.injEq] at h
      subst h
      simp only [not_or] at h1
      obtain ⟨h1, h2, h3, h5, h4⟩ := h1
      simp [dispatchO, hS, h1, h2, h3, h4, h5]
  | int n =>
    simp only [userTarget] at h
    by_cases hf : f = "<=>"
    · simp [hf] at h
    by_cases hfr : f = "%fresh"
    · simp [hfr] at h
    cases hb : isBuiltinMethod "Integer" f
    · simp only [hb, hf, hfr, Bool.false_eq_true, false_or, or_false, ite_false, Option.some.injEq] at h
      subst h
      exact dispatchO_int_open _ _ _ _ _ _ hb (by simp [hf]) (by simp [hfr])
    · simp [hb] at h
  | float x =>
    simp only [userTarget] at h
    by_cases hf : f = "<=>"
    · simp [hf] at h
    by_cases hfr : f = "%fresh"
    · simp [hfr] at h
    cases hb : isBuiltinMethod "Float" f
    · simp only [hb, hf, hfr, Bool.false_eq_true, false_or, or_false, ite_false, Option.some.injEq] at h
      subst h
      simp only [dispatchO, primSendO, Value.className, hb, hf, hfr, Bool.false_eq_true, ite_false]
    · simp [hb] at h
  | str s =>
    simp only [userTarget] at h
    by_cases hf : f = "<=>"
    · simp [hf] at h
    by_cases hfr : f = "%fresh"
    · simp [hfr] at h
    by_cases h1 : f = "split" ∨ f = "chars"
    · rcases h1 with h1 | h1 <;> simp [h1] at h
    · cases hb : isBuiltinMethod "String" f
      · simp only [h1, hb, hf, hfr, Bool.false_eq_true, or_false, ite_false, Option.some.injEq] at h
        subst h
        have h3 : f ≠ "dup" := by rintro rfl; simp [isBuiltinMethod, builtinMethodNames] at hb
        have h4 : f ≠ "%str_new" := by rintro rfl; simp [isBuiltinMethod, builtinMethodNames] at hb
        -- 配列を作る String のメソッド（`strArrNames`）はみな組み込みのメソッド
        have h5 : strArrNames.contains f = false := by
          rw [Bool.eq_false_iff]; intro h5
          simp only [strArrNames, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h5
          rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isBuiltinMethod, builtinMethodNames] at hb
        -- Hash で置き換える `sub`・`gsub` も組み込みのメソッド
        have h6 : reHashArgs f vs = false := by
          rw [Bool.eq_false_iff]; intro h6
          simp only [reHashArgs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h6
          rcases h6.1 with rfl | rfl <;> simp [isBuiltinMethod, builtinMethodNames] at hb
        have h7 : f ≠ "gsub" := by rintro rfl; simp [isBuiltinMethod, builtinMethodNames] at hb
        -- 引数の書き換えできる String を読むのも、組み込みのメソッドだけ
        have h8 : strArgRefs f vs = false := by
          have hs : f ≠ "split" := fun h => h1 (.inl h)
          have hq : f ≠ "%format" := by rintro rfl; simp [isBuiltinMethod, builtinMethodNames] at hb
          simp [strArgRefs, hs, hf, hfr, hq, hb]
        simp only [dispatchO, primSendO, Value.className, h3, h4, h5, h6, h7, h8, hb, hf, hfr, Bool.false_eq_true, or_self,
          false_and, ite_false]
        simp only [or_false]
        simp only [h1, ↓reduceIte]
      · simp [hb] at h
  | _ => simp [userTarget] at h

/-- 式の文 `obj.f(args)` の仕様を、レシーバと引数の評価と呼び出しの仕様から示す。 -/
theorem topStep_send {m : IntMode} {ms : Methods} {r : Expr} {f g : String} {args : List Expr} {st st1 st2 : St}
    {v : Value} {vs : List Value} {res : Outcome Value}
    (hr : ∀ k, denote (table ms k) r { mode := m, fuel := k } st = (.ok v, st1))
    (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st1 = (.ok vs, st2))
    (hg : userTarget v f = some g) (hc : TopCall m ms g (v :: vs) st2 res) : TopStep m ms (.send r f args) st res := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by rw [denote_send, hr, bindO_ok, ha, bindO_ok, dispatchO_of_userTarget hg, hN k hk]⟩

/-- 式の文 `C.new(args)` の仕様を、引数の評価と initialize の呼び出しの仕様から示す。 -/
theorem topStep_new {m : IntMode} {ms : Methods} {cls : String} {args : List Expr} {st st1 : St} {vs : List Value}
    {res : Outcome Value} (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = (.ok vs, st1))
    (hc : TopCall m ms (ctorName cls) (.obj cls [] :: vs) st1 res) : TopStep m ms (.new cls args) st res := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by rw [denote_new, ha, bindO_ok, hN k hk]⟩

/-- **ブロックつきのトップレベルの呼び出し1つの仕様**: 深さ `k` を十分大きくすると、状態 `st` でブロック
`{ |ps| body }`（`ls` はブロックの中だけの変数）を渡してメソッド `g`（`f&` の形の名前）を引数の値 `vs` で呼んだ結果が `r`。
呼び出しの間は呼び出した側のローカル変数を `frames` に積む（`callBlockO`）ので、状態はその形で渡す。 -/
def TopCallBlock (m : IntMode) (ms : Methods) (g : String) (vs : List Value) (ps ls : List String) (body : Expr)
    (st : St) (r : Outcome Value) : Prop :=
  ∃ N, ∀ k, N ≤ k → table ms k g vs
    { mode := m, fuel := k, blk := some (yieldBlkO ps ls (fun s => denote (table ms k) body { mode := m, fuel := k } s)) }
    { st with frames := st.env :: st.frames } = r

/-- ブロックつきの呼び出しがユーザー定義のクラスのオブジェクトへのものなら、表のメソッドをブロックを渡して呼ぶ。 -/
theorem blockDispatchO_of_userBlockTarget {mode : IntMode} {inv : String → List Value → St → Outcome Value} {b : Blk}
    {bound : Nat} {v : Value} {f g : String} (h : userBlockTarget v f = some g) (vs : List Value) (st : St) :
    blockDispatchO mode inv b bound v f vs st = callBlockO (inv g (v :: vs)) st := by
  cases v with
  | obj c fs =>
    simp only [userBlockTarget] at h
    by_cases h1 : f = "initialize"
    · simp [h1] at h
    · simp only [h1, ite_false, Option.some.injEq] at h
      subst h
      simp [blockDispatchO, h1]
  | ref c a =>
    simp only [userBlockTarget] at h
    by_cases h1 : c = "Array" ∨ c = "Hash" ∨ (c = "String" ∧ isReservedOpen "String" f = true) ∨
        (c = "Proc" ∧ procCallAlias f = true) ∨ f = "initialize"
    · simp only [h1, ite_true] at h; cases h
    · simp only [h1, ite_false, Option.some.injEq] at h
      subst h
      simp only [not_or] at h1
      obtain ⟨h1, h2, h4, h5, h3⟩ := h1
      simp only [blockDispatchO, h1, h2, h3, h4, h5, or_self, ite_false]
  | _ => simp [userBlockTarget] at h

theorem callBlockO_of_eq {inv : St → Outcome Value} {st : St} {r0 r : Outcome Value}
    (hc : inv { st with frames := st.env :: st.frames } = r0) (hr : callBlockO (fun _ => r0) st = r) :
    callBlockO inv st = r := by
  rw [← hr]; unfold callBlockO; rw [hc]

/-- 式の文 `f(args) { |ps| body }` の仕様を、引数の評価とブロックつきの呼び出しの仕様から示す。
`hr` は、呼び出しの結果から `frames` を戻す計算（`callBlockO`。`rfl` で示せる）。 -/
theorem topStep_callBlock {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {ps ls : List String}
    {body : Expr} {st st1 : St} {vs : List Value} {r0 r : Outcome Value}
    (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = (.ok vs, st1))
    (hc : TopCallBlock m ms (blockName f) vs ps ls body st1 r0) (hr : callBlockO (fun _ => r0) st1 = r) :
    TopStep m ms (.callBlock f args ps ls body) st r := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by rw [denote_callBlock, ha, bindO_ok]; exact callBlockO_of_eq (hN k hk) hr⟩

/-- 式の文 `obj.f(args) { |ps| body }`（`obj` はユーザー定義のクラスのオブジェクト）の仕様を、レシーバと引数の評価と
ブロックつきの呼び出しの仕様から示す。 -/
theorem topStep_sendBlock {m : IntMode} {ms : Methods} {r : Expr} {f g : String} {args : List Expr}
    {ps ls : List String} {body : Expr} {st st1 st2 : St} {v : Value} {vs : List Value} {r0 res : Outcome Value}
    (hr : ∀ k, denote (table ms k) r { mode := m, fuel := k } st = (.ok v, st1))
    (ha : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st1 = (.ok vs, st2))
    (hg : userBlockTarget v f = some g) (hc : TopCallBlock m ms g (v :: vs) ps ls body st2 r0)
    (hres : callBlockO (fun _ => r0) st2 = res) : TopStep m ms (.sendBlock r f args ps ls body) st res := by
  obtain ⟨N, hN⟩ := hc
  exact ⟨N, fun k hk => by
    rw [denote_sendBlock, hr, bindO_ok, ha, bindO_ok, pairBlockName_of_userBlockTarget hg, blockDispatchO_of_userBlockTarget hg]
    exact callBlockO_of_eq (hN k hk) hres⟩

/-- 文 `x = e` の仕様を、`e` の仕様から示す。 -/
theorem topStep_assign {m : IntMode} {ms : Methods} {x : String} {e : Expr} {st : St} {r r' : Outcome Value}
    (h : TopStep m ms e st r) (hr : bindO r (fun v st' => (.ok v, { st' with env := st'.env.set x v })) = r') :
    TopStep m ms (.assign x e) st r' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun k hk => by rw [denote_assign, hN k hk, hr]⟩

/-- 文 `puts e` の仕様を、`e` の仕様から示す。 -/
theorem topStep_puts {m : IntMode} {ms : Methods} {e : Expr} {st : St} {r r' : Outcome Value}
    (h : TopStep m ms e st r) (hr : bindO r (fun v st' => putsO [v] st') = r') :
    TopStep m ms (.puts [e]) st r' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun k hk => ?_⟩
  rw [denote_puts, denoteArgs_cons, hN k hk, ← hr]
  rcases r with ⟨_ | v, st2⟩ <;> rfl

/-! ### 入れ子の呼び出しの文（docs/decisions/2026-12-01-balas-nested-calls.md）

`puts f(x) + 1`・`s.push(2).push(3)`・`puts Fraction.new(1, 2).add(Fraction.new(1, 3)).show` のように、呼び出しが
式の中に入れ子になった文も、呼び出しごとの仕様（`TopCall`・`TopCallBlock`）から示す。式の木を評価の順にたどり、
部分式ごとに `TopStep`（引数の並びは `TopArgs`）を組み立てる。メソッドを呼ばない部分式は、深さによらず同じ結果になることを
`rfl` で示す（`topStep_pure`）。呼び出しの後に残る計算（`+`・`puts`・組み込みのメソッドなど）は、値と状態が決まった後の
計算なので `rfl` で示す。部分式の結果は値（`.ok`）のときだけ扱う（途中で例外が出る文は手で書く）。 -/

/-- **トップレベルの引数の並びの仕様**: 深さ `k` を十分大きくすると、状態 `st` で引数の式の並び `args` を左から評価した結果が `r`。 -/
def TopArgs (m : IntMode) (ms : Methods) (args : List Expr) (st : St) (r : Outcome (List Value)) : Prop :=
  ∃ N, ∀ k, N ≤ k → denoteArgs (table ms k) args { mode := m, fuel := k } st = r

/-- メソッドを呼ばない式は、深さによらず同じ結果（`rfl` で示す）。 -/
theorem topStep_pure {m : IntMode} {ms : Methods} {e : Expr} {st : St} {r : Outcome Value}
    (h : ∀ k, denote (table ms k) e { mode := m, fuel := k } st = r) : TopStep m ms e st r :=
  ⟨0, fun k _ => h k⟩

/-- メソッドを呼ばない引数の並びは、深さによらず同じ結果（`rfl` で示す）。 -/
theorem topArgs_pure {m : IntMode} {ms : Methods} {args : List Expr} {st : St} {r : Outcome (List Value)}
    (h : ∀ k, denoteArgs (table ms k) args { mode := m, fuel := k } st = r) : TopArgs m ms args st r :=
  ⟨0, fun k _ => h k⟩

theorem topArgs_nil {m : IntMode} {ms : Methods} {st : St} : TopArgs m ms [] st (.ok [], st) :=
  ⟨0, fun _ _ => rfl⟩

theorem topArgs_cons {m : IntMode} {ms : Methods} {a : Expr} {as : List Expr} {st st1 st2 : St} {v : Value}
    {vs : List Value} (ha : TopStep m ms a st (.ok v, st1)) (hs : TopArgs m ms as st1 (.ok vs, st2)) :
    TopArgs m ms (a :: as) st (.ok (v :: vs), st2) := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hs
  exact ⟨N1 + N2, fun k hk => by rw [denoteArgs_cons, h1 k (by omega), bindO_ok, h2 k (by omega)]; rfl⟩

/-- `f(args)`（引数に呼び出しがあってもよい）。 -/
theorem topStep_of_call {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1)) (hc : TopCall m ms f vs st1 r) :
    TopStep m ms (.call f args) st r := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hc
  exact ⟨N1 + N2, fun k hk => by rw [denote_call, h1 k (by omega), bindO_ok, h2 k (by omega)]⟩

/-- `C.new(args)`（引数に呼び出しがあってもよい）。 -/
theorem topStep_of_new {m : IntMode} {ms : Methods} {cls : String} {args : List Expr} {st st1 : St}
    {vs : List Value} {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1))
    (hc : TopCall m ms (ctorName cls) (.obj cls [] :: vs) st1 r) : TopStep m ms (.new cls args) st r := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hc
  exact ⟨N1 + N2, fun k hk => by rw [denote_new, h1 k (by omega), bindO_ok, h2 k (by omega)]⟩

/-- `obj.f(args)`（`obj` はユーザー定義のクラスのオブジェクト。レシーバと引数に呼び出しがあってもよい）。 -/
theorem topStep_of_send {m : IntMode} {ms : Methods} {r : Expr} {f g : String} {args : List Expr} {st st1 st2 : St}
    {v : Value} {vs : List Value} {res : Outcome Value} (hr : TopStep m ms r st (.ok v, st1))
    (ha : TopArgs m ms args st1 (.ok vs, st2)) (hg : userTarget v f = some g) (hc : TopCall m ms g (v :: vs) st2 res) :
    TopStep m ms (.send r f args) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  obtain ⟨N3, h3⟩ := hc
  exact ⟨N1 + N2 + N3, fun k hk => by
    rw [denote_send, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok, dispatchO_of_userTarget hg, h3 k (by omega)]⟩

/-- 組み込みのメソッドの呼び出し `v.f(args)`（レシーバが整数・文字列・配列・Hash など。メソッド表を使わない）。
`hd` は、値が決まった後の組み込みのメソッドの計算（`fun _ => rfl` で示す）。 -/
theorem topStep_of_builtin {m : IntMode} {ms : Methods} {r : Expr} {f : String} {args : List Expr} {st st1 st2 : St}
    {v : Value} {vs : List Value} {res : Outcome Value} (hr : TopStep m ms r st (.ok v, st1))
    (ha : TopArgs m ms args st1 (.ok vs, st2)) (hd : ∀ inv, dispatchO m inv v f vs st2 = res) :
    TopStep m ms (.send r f args) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  exact ⟨N1 + N2, fun k hk => by rw [denote_send, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok, hd]⟩

/-- Proc の呼び出し `pr.call(args)`: メソッド表の呼び出し先を名前 `procCallName` で、Proc を先頭の引数にして呼ぶ。 -/
theorem topStep_of_procCall {m : IntMode} {ms : Methods} {r : Expr} {args : List Expr} {st st1 st2 : St} {p : Nat}
    {vs : List Value} {res : Outcome Value} (hr : TopStep m ms r st (.ok (.ref "Proc" p), st1))
    (ha : TopArgs m ms args st1 (.ok vs, st2)) (hc : TopCall m ms procCallName (.ref "Proc" p :: vs) st2 res) :
    TopStep m ms (.send r "call" args) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  obtain ⟨N3, h3⟩ := hc
  refine ⟨N1 + N2 + N3, fun k hk => ?_⟩
  rw [denote_send, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok]
  simp only [dispatchO, show ("Proc" = "Array") = False by decide, show ("Proc" = "Hash") = False by decide, ite_true, ite_false]
  exact h3 k (by omega)

/-- `f(args) { |ps| body }`（引数に呼び出しがあってもよい）。 -/
theorem topStep_of_callBlock {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {ps ls : List String}
    {body : Expr} {st st1 : St} {vs : List Value} {r0 r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1))
    (hc : TopCallBlock m ms (blockName f) vs ps ls body st1 r0) (hr : callBlockO (fun _ => r0) st1 = r) :
    TopStep m ms (.callBlock f args ps ls body) st r := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hc
  exact ⟨N1 + N2, fun k hk => by
    rw [denote_callBlock, h1 k (by omega), bindO_ok]; exact callBlockO_of_eq (h2 k (by omega)) hr⟩

/-- `obj.f(args) { |ps| body }`（`obj` はユーザー定義のクラスのオブジェクト。レシーバと引数に呼び出しがあってもよい）。 -/
theorem topStep_of_sendBlock {m : IntMode} {ms : Methods} {r : Expr} {f g : String} {args : List Expr}
    {ps ls : List String} {body : Expr} {st st1 st2 : St} {v : Value} {vs : List Value} {r0 res : Outcome Value}
    (hr : TopStep m ms r st (.ok v, st1)) (ha : TopArgs m ms args st1 (.ok vs, st2))
    (hg : userBlockTarget v f = some g) (hc : TopCallBlock m ms g (v :: vs) ps ls body st2 r0)
    (hres : callBlockO (fun _ => r0) st2 = res) : TopStep m ms (.sendBlock r f args ps ls body) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  obtain ⟨N3, h3⟩ := hc
  exact ⟨N1 + N2 + N3, fun k hk => by
    rw [denote_sendBlock, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok, pairBlockName_of_userBlockTarget hg, blockDispatchO_of_userBlockTarget hg]
    exact callBlockO_of_eq (h3 k (by omega)) hres⟩

/-- `a op b`（両辺に呼び出しがあってもよい）。 -/
theorem topStep_of_binop {m : IntMode} {ms : Methods} {op : BinOp} {a b : Expr} {st st1 st2 : St} {va vb : Value}
    {r : Outcome Value} (ha : TopStep m ms a st (.ok va, st1)) (hb : TopStep m ms b st1 (.ok vb, st2))
    (h : binopO m op va vb st2 = r) : TopStep m ms (.binop op a b) st r := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hb
  exact ⟨N1 + N2, fun k hk => by rw [denote_binop, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok]; exact h⟩

/-- `-e`。 -/
theorem topStep_of_neg {m : IntMode} {ms : Methods} {e : Expr} {st st1 : St} {v : Value} {r : Outcome Value}
    (he : TopStep m ms e st (.ok v, st1)) (h : negO m v st1 = r) : TopStep m ms (.neg e) st r := by
  obtain ⟨N, hN⟩ := he
  exact ⟨N, fun k hk => by rw [denote_neg, hN k hk, bindO_ok]; exact h⟩

/-- `!e`。 -/
theorem topStep_of_not {m : IntMode} {ms : Methods} {e : Expr} {st st1 : St} {v : Value}
    (he : TopStep m ms e st (.ok v, st1)) : TopStep m ms (.notOp e) st (.ok (.bool !v.truthy), st1) := by
  obtain ⟨N, hN⟩ := he
  exact ⟨N, fun k hk => by rw [denote_notOp, hN k hk, bindO_ok]⟩

/-- `puts args`（引数に呼び出しがあってもよい）。 -/
theorem topStep_of_puts {m : IntMode} {ms : Methods} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1)) (h : putsO vs st1 = r) :
    TopStep m ms (.puts args) st r := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, fun k hk => by rw [denote_puts, hN k hk, bindO_ok]; exact h⟩

/-- `p args`（引数に呼び出しがあってもよい）。どの値の `inspect` も `inspectTop?` で決まるとき（ユーザーのクラスの
オブジェクトを含まないなど。docs/decisions/2026-12-19-user-inspect.md）。 -/
theorem topStep_of_p {m : IntMode} {ms : Methods} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1)) (hi : (vs.mapM (inspectTop? st1.heap)).isSome)
    (h : pO vs st1 = r) :
    TopStep m ms (.pOut args) st r := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N, fun k hk => ?_⟩
  rw [denote_pOut, hN k hk, bindO_ok]
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.1 hi
  simp [pM, pD, hl, h]

/-- `p args` の一般の形: 十分深い呼び出しで、ユーザーの `inspect` を呼ぶ表示（`pD`）の結果が `r`。 -/
theorem topStep_of_pD {m : IntMode} {ms : Methods} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1))
    (h : ∃ N, ∀ k, N ≤ k → pD (fun g ws s => table ms k g ws { mode := m, fuel := k } s) vs st1 = r) :
    TopStep m ms (.pOut args) st r := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := h
  exact ⟨max N M, fun k hk => by
    rw [denote_pOut, hN k (by omega), bindO_ok]; exact hM k (by omega)⟩

/-- `print args`（引数に呼び出しがあってもよい）。 -/
theorem topStep_of_print {m : IntMode} {ms : Methods} {args : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms args st (.ok vs, st1)) (h : printO vs st1 = r) :
    TopStep m ms (.printOut args) st r := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, fun k hk => by rw [denote_printOut, hN k hk, bindO_ok]; exact h⟩

/-- 文字列の式展開 `"...#{e}..."`（中の式に呼び出しがあってもよい）。 -/
theorem topStep_of_interp {m : IntMode} {ms : Methods} {parts : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms parts st (.ok vs, st1)) (h : interpO vs st1 = r) :
    TopStep m ms (.interp parts) st r := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, fun k hk => by rw [denote_interp, hN k hk, bindO_ok]; exact h⟩

/-- 配列リテラル `[e, ...]`（要素に呼び出しがあってもよい）。 -/
theorem topStep_of_arr {m : IntMode} {ms : Methods} {es : List Expr} {st st1 : St} {vs : List Value}
    {r : Outcome Value} (ha : TopArgs m ms es st (.ok vs, st1)) (h : allocO "Array" (.arr vs) st1 = r) :
    TopStep m ms (.arr es) st r := by
  obtain ⟨N, hN⟩ := ha
  exact ⟨N, fun k hk => by rw [denote_arr, hN k hk, bindO_ok]; exact h⟩

/-! ### 組み込みのメソッドへのブロックつきの呼び出しと、`&` で Proc を渡す呼び出し（docs/decisions/2026-12-01-balas-block-proc-steps.md）

`insertion_sort(c).each { |x| puts x }` のように、組み込みのメソッド（配列の `each`・`map`・`times` など）にブロックを渡す
部分式は、ブロックの本体を繰り返す回数の上限が深さ `k` によるので `rfl` では示せない。値と状態が決まった後の組み込みの
メソッドの計算を、決めた fuel `F` の評価器で計算し（`decide +kernel`）、評価器と Lean のコードの一致（`denote_of_eval`）で
十分大きいすべての深さに広げる。ブロックの本体の中の呼び出しも評価器が計算する（本体の呼び出しごとには分けない）。

`apply_each([1, 2, 3], &inc)`・`apply_each([4, 5]) { |v| ... }`（`&f` を受け取るメソッドへのブロックは Proc にして渡す）は、
メソッド表の `procArgName f` を Proc を1つ目の引数にして呼ぶ（`TopCall`）。 -/

/-- 組み込みのメソッドへのブロックつきの呼び出し `v.f(args) { |ps| body }`（レシーバと引数に呼び出しがあってもよい）。
`h` は、値が決まった後の組み込みのメソッドを fuel `F` の評価器で計算したもの（呼び出し先 `inv` は使わない形にする）。 -/
theorem topStep_of_blockSend {m : IntMode} {ms : Methods} {r : Expr} {f : String} {args : List Expr}
    {ps ls : List String} {body : Expr} {st st1 st2 : St} {v : Value} {vs : List Value} {res : Outcome Value} (F : Nat)
    (hr : TopStep m ms r st (.ok v, st1)) (ha : TopArgs m ms args st1 (.ok vs, st2))
    (h : blockDispatchO m (fun _ _ s => (.error .outOfFuel, s)) (blockO ps ls (fun s => eval m ms F body s)) F v
      (pairBlockName ps v f) vs st2 = res)
    (hc : Conv res) : TopStep m ms (.sendBlock r f args ps ls body) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  refine ⟨N1 + N2 + F, fun k hk => ?_⟩
  rw [denote_sendBlock, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok]
  subst h
  exact blockDispatchO_congr (fun _ _ _ hc' => absurd rfl hc')
    (fun ws s hb => blockO_congr (fun s' hs => denote_of_eval (by omega) (by omega) hs) hb) (show F ≤ k by omega) hc

/-- `f(args, &pe)`（`f` が `&blk` を受け取るメソッドなら `f(args) { ... }` もこの形。引数と `pe` に呼び出しがあってもよい）。
`hr` は、呼び出しの結果から Proc の `break`・`return` を受け止める計算（`homeO`。`rfl` で示せる）。 -/
theorem topStep_of_callProc {m : IntMode} {ms : Methods} {f : String} {args : List Expr} {pe : Expr}
    {st st1 st2 : St} {vs : List Value} {pv : Value} {r0 r : Outcome Value}
    (ha : TopArgs m ms args st (.ok vs, st1)) (hp : TopStep m ms pe st1 (.ok pv, st2))
    (hc : TopCall m ms (procArgName f) (pv :: vs) st2 r0) (hr : homeO pe.isBlockLit pv st2 r0 = r) :
    TopStep m ms (.callProc f args pe) st r := by
  obtain ⟨N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hp
  obtain ⟨N3, h3⟩ := hc
  exact ⟨N1 + N2 + N3, fun k hk => by
    rw [denote_callProc, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok, h3 k (by omega)]; exact hr⟩

/-- `obj.f(args, &pe)`（`obj` はユーザー定義のクラスのオブジェクト）。`hd` は、呼ぶメソッドが表の `g` であること
（`fun _ => rfl` で示せる）。 -/
theorem topStep_of_sendProc {m : IntMode} {ms : Methods} {r : Expr} {f g : String} {args : List Expr} {pe : Expr}
    {st st1 st2 st3 : St} {v pv : Value} {vs : List Value} {r0 res : Outcome Value}
    (hr : TopStep m ms r st (.ok v, st1)) (ha : TopArgs m ms args st1 (.ok vs, st2))
    (hp : TopStep m ms pe st2 (.ok pv, st3))
    (hd : ∀ inv : String → List Value → St → Outcome Value, procDispatchO inv v f vs pv st3 = inv g (pv :: v :: vs) st3)
    (hc : TopCall m ms g (pv :: v :: vs) st3 r0) (hres : homeO pe.isBlockLit pv st3 r0 = res) :
    TopStep m ms (.sendProc r f args pe) st res := by
  obtain ⟨N1, h1⟩ := hr
  obtain ⟨N2, h2⟩ := ha
  obtain ⟨N3, h3⟩ := hp
  obtain ⟨N4, h4⟩ := hc
  exact ⟨N1 + N2 + N3 + N4, fun k hk => by
    rw [denote_sendProc, h1 k (by omega), bindO_ok, h2 k (by omega), bindO_ok, h3 k (by omega), bindO_ok, hd,
      h4 k (by omega)]; exact hres⟩

theorem drop_eq_cons_of_getElem? {α : Type} : ∀ {p : List α} {n : Nat} {a : α}, p[n]? = some a → p.drop n = a :: p.drop (n + 1)
  | _ :: _, 0, _, h => by simp at h; subst h; rfl
  | _ :: _, n + 1, _, h => by simp only [List.getElem?_cons_succ] at h; simp [drop_eq_cons_of_getElem? h]
  | [], _, _, h => by simp at h

/-- トップレベルの文の列を1つ進める（`p.drop n` の先頭が式 `e` の文で、それが値を返したとき）。 -/
theorem denoteTop_drop_step {k : Nat} {ms : Methods} {p : Program} {n : Nat} {e : Expr} {c : Ctx} {st st' : St}
    {v : Value} (he : p[n]? = some (.expr e)) (h : denote (table ms k) e c st = (.ok v, st')) :
    denoteTop k ms (p.drop n) c st = denoteTop k ms (p.drop (n + 1)) c st' := by
  rw [drop_eq_cons_of_getElem? he, denoteTop_expr, h]; rfl

/-- トップレベルの文が例外で止まったら、そこで終わる。 -/
theorem denoteTop_drop_error {k : Nat} {ms : Methods} {p : Program} {n : Nat} {e : Expr} {c : Ctx} {st st' : St}
    {err : Error} (he : p[n]? = some (.expr e)) (h : denote (table ms k) e c st = (.error err, st')) :
    denoteTop k ms (p.drop n) c st = (.error err, st') := by
  rw [drop_eq_cons_of_getElem? he, denoteTop_expr, h]; rfl

/-- トップレベルの文が尽きたら正常に終わる。 -/
theorem denoteTop_drop_end {k : Nat} {ms : Methods} {p : Program} {n : Nat} {c : Ctx} {st : St}
    (h : p.length ≤ n) : denoteTop k ms (p.drop n) c st = (.ok (), st) := by
  rw [List.drop_eq_nil_of_le h]; rfl

/-- **トップレベルの文ごとの仕様から全体の出力を出す**: 先頭の `D` 個の定義の後のメソッド表が `ms` で、
そこから先の文の実行（`denoteTop`）が十分大きな `k` で `r` になるなら、全体の出力が `r`。 -/
theorem program_output_of_top {m : IntMode} {p : Program} {ms : Methods} {D : Nat} {r : RunResult}
    (hp : ∀ k c st, denoteTop k [] p c st = denoteTop k ms (p.drop D) c st)
    (h : ∃ N, ∀ k, N ≤ k →
      (toRunResult (denoteTop k ms (p.drop D) { mode := m, fuel := k } { env := [], out := [] })).adjust m p = r)
    (hr : r.error ≠ some .outOfFuel) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel p = r := by
  refine (runDenote_correct m p r hr).2 ?_
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun k hk => by rw [runDenote_eq, hp]; exact hN k hk⟩

end SpinelSem
