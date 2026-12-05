-- tests/spinelean_add/nested.rb を bin/spinelean add --by-spec したときにできるひな形を埋めた例（段階31）。
-- harness/spinelean_add_check.rb が Specs/SpineleanNested.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/spinelean specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `Point.new(x, y)`（`Point#initialize` を空のオブジェクトで呼ぶ）は、`@x`・`@y` を持つ値オブジェクトを返し、状態を変えない。 -/
theorem point_new (x y : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "Point#initialize" [.obj "Point" [], x, y] c st =
      (.ok (.obj "Point" [("@y", y), ("@x", x)]), st) := by
  show newObj (table methods (k + 1)) "Point" [x, y] c st = _
  refine newObj_of_body' (m := SpineleanNested.Point.«initialize») rfl rfl rfl ⟨y, _, rfl, ?_, rfl, rfl⟩
  rfl

/-- `p.sum` は `@x + @y`（Spinel モードでは和が int64 に収まるとき）。 -/
theorem point_sum (a b : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (a + b)) (st : St) :
    table methods (k + 1) "Point#sum" [.obj "Point" [("@y", .int b), ("@x", .int a)]] c st = (.ok (.int (a + b)), st) := by
  let s0 : St := { st with env := [(selfKey, .obj "Point" [("@y", .int b), ("@x", .int a)])] }
  refine table_call_pure s0 (m := ClassMember.toMethod "Point" (.defn SpineleanNested.Point.«sum»)) rfl rfl ?_ rfl
  have hx := ivar_run_of (st := s0) (c := c) "@x" (fs := [("@y", .int b), ("@x", .int a)]) rfl
  have hy := ivar_run_of (st := s0) (c := c) "@y" (fs := [("@y", .int b), ("@x", .int a)]) rfl
  show denote _ SpineleanNested.Point.«sum».body c s0 = _
  rw [SpineleanNested.Code.Point.«sum_eq»]
  simp only [SpineleanNested.Code.Point.«sum», bind, RubyM.bind, hx, hy, bindO_ok, binop_int]
  have e1 : Env.lookup [("@y", Value.int b), ("@x", .int a)] "@x" = .int a := rfl
  have e2 : Env.lookup [("@y", Value.int b), ("@x", .int a)] "@y" = .int b := rfl
  rw [e1, e2, binop_int, evalBinOp_add h]; rfl

/-- `p.add(q)` は、座標ごとの和の新しい `Point`（Spinel モードでは和が int64 に収まるとき）。 -/
theorem point_add (a b a' b' : Int) (k : Nat) (c : Ctx) (hx : Fits c.mode (a + a')) (hy : Fits c.mode (b + b')) (st : St) :
    table methods (k + 2) "Point#add" [.obj "Point" [("@y", .int b), ("@x", .int a)], .obj "Point" [("@y", .int b'), ("@x", .int a')]] c st =
      (.ok (.obj "Point" [("@y", .int (b + b')), ("@x", .int (a + a'))]), st) := by
  let fs : List (String × Value) := [("@y", .int b), ("@x", .int a)]
  let s0 : St := { st with env := [(selfKey, .obj "Point" fs), ("o", .obj "Point" [("@y", .int b'), ("@x", .int a')])] }
  refine table_call_pure s0 (m := ClassMember.toMethod "Point" (.defn SpineleanNested.Point.«add»)) rfl rfl ?_ rfl
  have h1 := ivar_run_of (st := s0) (c := c) "@x" (fs := fs) rfl
  have h2 := ivar_run_of (st := s0) (c := c) "@y" (fs := fs) rfl
  have rx := dispatch_reader (ms := methods) (k := k) (cls := "Point") (x := "x") (fs := [("@y", .int b'), ("@x", .int a')])
    (c := c) (st := s0) (by decide) rfl
  have ry := dispatch_reader (ms := methods) (k := k) (cls := "Point") (x := "y") (fs := [("@y", .int b'), ("@x", .int a')])
    (c := c) (st := s0) (by decide) rfl
  have e1 : Env.lookup fs "@x" = .int a := rfl
  have e2 : Env.lookup fs "@y" = .int b := rfl
  have e3 : Env.lookup [("@y", Value.int b'), ("@x", .int a')] ("@" ++ "x") = .int a' := rfl
  have e4 : Env.lookup [("@y", Value.int b'), ("@x", .int a')] ("@" ++ "y") = .int b' := rfl
  show denote _ SpineleanNested.Point.«add».body c s0 = _
  rw [SpineleanNested.Code.Point.«add_eq»]
  have hv : var "o" c s0 = (.ok (.obj "Point" [("@y", .int b'), ("@x", .int a')]), s0) := rfl
  simp only [SpineleanNested.Code.Point.«add», bind, RubyM.bind, h1, bindO_ok, binop_int, e1, hv, rx, e3,
    evalBinOp_add hx, liftE_ok, h2, e2, ry, e4, evalBinOp_add hy]
  exact point_new _ _ k c s0

/-- `sq(x)` は `x * x` を返す（Spinel モードでは積が int64 に収まるとき）。 -/
theorem «sq_call» (x : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (x * x)) (st : St) :
    table methods (k + 1) "sq" [.int x] c st = (.ok (.int (x * x)), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } (m := SpineleanNested.«sq») rfl rfl ?_ rfl
  rw [SpineleanNested.Code.«sq_eq»]
  simp [rubym, SpineleanNested.Code.«sq», SpineleanNested.«sq», binop_int, evalBinOp_mul h]

/-- 1 番目の文の呼び出しは、評価の順に `Point.new(1, 2)`・`Point.new(3, 4)`・`add`・`sum`。
どれも状態 `st0` で、クラスのメソッドの仕様を使う。 -/
theorem call1_1 (m : IntMode) : Call1_1 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; exact point_new _ _ k _ st0⟩

theorem call1_2 (m : IntMode) : Call1_2 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; exact point_new _ _ k _ st0⟩

theorem call1_3 (m : IntMode) : Call1_3 m :=
  ⟨2, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    exact point_add 1 2 3 4 k _ (fits_of_nonneg (by omega) (by decide)) (fits_of_nonneg (by omega) (by decide)) st0⟩

theorem call1_4 (m : IntMode) : Call1_4 m :=
  ⟨1, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact point_sum 4 6 k _ (fits_of_nonneg (by omega) (by decide)) st0⟩

/-- `sq` の呼び出しは、どれもメソッドの仕様 `sq_call` を、文の前の状態で使う。 -/
theorem sq_top (x : Int) (st : St) (h : ∀ m : IntMode, Fits m (x * x)) (m : IntMode) :
    TopCall m methods "sq" [.int x] st (.ok (.int (x * x)), st) :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; exact sq_call x k _ (h m) st⟩

theorem call2_1 (m : IntMode) : Call2_1 m := sq_top 3 st1 (fun _ => fits_of_nonneg (by omega) (by decide)) m
theorem call3_1 (m : IntMode) : Call3_1 m := sq_top 2 st2 (fun _ => fits_of_nonneg (by omega) (by decide)) m
theorem call3_2 (m : IntMode) : Call3_2 m := sq_top 4 st2 (fun _ => fits_of_nonneg (by omega) (by decide)) m
theorem call4_1 (m : IntMode) : Call4_1 m := sq_top 10 st3 (fun _ => fits_of_nonneg (by omega) (by decide)) m

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_calls call1_1 call1_2 call1_3 call1_4) (step2_of_calls call2_1)
    (step3_of_calls call3_1 call3_2) (step4_of_calls call4_1)
