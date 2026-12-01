import SpinelSem.HeapLemmas

/-!
# `bin/balas spec` が作る証明のひな形の共通の補題（段階22）

`bin/balas spec FILE.rb Module` は、Ruby のファイル全体の出力の定理を `lean/SpinelSem/Specs/<Module>.lean` に書き出す。
その証明は、決めた fuel で評価器を `decide +kernel` で計算し、`program_output_of_run` で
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
  simp [expectedLines, DSL.expected, Value.toS]

/-! ## トップレベルの文ごとの仕様（段階28。docs/decisions/2026-12-01-balas-top-steps.md）

`bin/balas add --by-spec` は、トップレベルに代入やループがあるプログラムでも、トップレベルの文ごとに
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
  | _, _ => false

theorem HeapObj.eq_of_beqNP : ∀ {a b : HeapObj}, a.beqNP b = true → a = b
  | .fields _, .fields _, h | .arr _, .arr _, h | .cell _, .cell _, h => by simp_all [HeapObj.beqNP]
  | .home, .home, _ => rfl
  | .hash _ _ _, .hash _ _ _, h => by simp_all [HeapObj.beqNP]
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

/-! ### オブジェクトのメソッドの呼び出しと `C.new`（段階30。docs/decisions/2026-12-01-balas-send-steps.md）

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
    · simp only [h1, if_false, Option.some.injEq] at h
      subst h
      have ha : ¬ f = allocName := fun e => h1 (.inl e)
      have hi : ¬ f = "initialize" := fun e => h1 (.inr e)
      simp [dispatchO, ha, hi]
  | ref c a =>
    simp only [userTarget] at h
    by_cases h1 : c = "Array" ∨ c = "Hash" ∨ c = "Proc" ∨ f = "initialize"
    · simp [h1] at h
    · simp only [h1, if_false, Option.some.injEq] at h
      subst h
      simp only [not_or] at h1
      obtain ⟨h1, h2, h3, h4⟩ := h1
      simp [dispatchO, h1, h2, h3, h4]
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

/-- **ブロックつきのトップレベルの呼び出し1つの仕様**（段階30）: 深さ `k` を十分大きくすると、状態 `st` でブロック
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
    · simp only [h1, if_false, Option.some.injEq] at h
      subst h
      simp [blockDispatchO, h1]
  | ref c a =>
    simp only [userBlockTarget] at h
    by_cases h1 : c = "Array" ∨ c = "Hash" ∨ f = "initialize"
    · simp [h1] at h
    · simp only [h1, if_false, Option.some.injEq] at h
      subst h
      simp only [not_or] at h1
      obtain ⟨h1, h2, h3⟩ := h1
      simp [blockDispatchO, h1, h2, h3]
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
    rw [denote_sendBlock, hr, bindO_ok, ha, bindO_ok, blockDispatchO_of_userBlockTarget hg]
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
