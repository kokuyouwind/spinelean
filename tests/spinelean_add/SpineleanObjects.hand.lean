-- tests/spinelean_add/objects.rb を bin/spinelean add --by-spec したときにできるひな形を埋めた例（段階30）。
-- harness/spinelean_add_check.rb が Specs/SpineleanObjects.lean の「メソッドの仕様（ここから下は手で書き足す）」より下をこの内容に置き換え、
-- Lean が通ることと bin/spinelean specs が通ることを確かめる。1行目から3行目（このコメント）は置き換えるときに除く。

/-- `Point.new(x, y)`（`Point#initialize` を空のオブジェクトで呼ぶ）は、`@x`・`@y` を持つ値オブジェクトを返し、状態を変えない。 -/
theorem point_new (x y : Value) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "Point#initialize" [.obj "Point" [], x, y] c st =
      (.ok (.obj "Point" [("@y", y), ("@x", x)]), st) := by
  show newObj (table methods (k + 1)) "Point" [x, y] c st = _
  refine newObj_of_body' (m := SpineleanObjects.Point.«initialize») rfl rfl rfl ⟨y, _, rfl, ?_, rfl, rfl⟩
  rfl

/-- `p.sum` は `@x + @y`（Spinel モードでは和が int64 に収まるとき）。 -/
theorem point_sum (a b : Int) (k : Nat) (c : Ctx) (h : Fits c.mode (a + b)) (st : St) :
    table methods (k + 1) "Point#sum" [.obj "Point" [("@y", .int b), ("@x", .int a)]] c st = (.ok (.int (a + b)), st) := by
  let s0 : St := { st with env := [(selfKey, .obj "Point" [("@y", .int b), ("@x", .int a)])] }
  refine table_call_pure s0 (m := ClassMember.toMethod "Point" (.defn SpineleanObjects.Point.«sum»)) rfl rfl ?_ rfl
  have hx := ivar_run_of (st := s0) (c := c) "@x" (fs := [("@y", .int b), ("@x", .int a)]) rfl
  have hy := ivar_run_of (st := s0) (c := c) "@y" (fs := [("@y", .int b), ("@x", .int a)]) rfl
  show denote _ SpineleanObjects.Point.«sum».body c s0 = _
  rw [SpineleanObjects.Code.Point.«sum_eq»]
  simp only [SpineleanObjects.Code.Point.«sum», bind, RubyM.bind, hx, hy, bindO_ok, binop_int]
  have e1 : Env.lookup [("@y", Value.int b), ("@x", .int a)] "@x" = .int a := rfl
  have e2 : Env.lookup [("@y", Value.int b), ("@x", .int a)] "@y" = .int b := rfl
  rw [e1, e2, binop_int, evalBinOp_add h]; rfl

/-- `p.add(q)` は、座標ごとの和の新しい `Point`（Spinel モードでは和が int64 に収まるとき）。 -/
theorem point_add (a b a' b' : Int) (k : Nat) (c : Ctx) (hx : Fits c.mode (a + a')) (hy : Fits c.mode (b + b')) (st : St) :
    table methods (k + 2) "Point#add" [.obj "Point" [("@y", .int b), ("@x", .int a)], .obj "Point" [("@y", .int b'), ("@x", .int a')]] c st =
      (.ok (.obj "Point" [("@y", .int (b + b')), ("@x", .int (a + a'))]), st) := by
  let fs : List (String × Value) := [("@y", .int b), ("@x", .int a)]
  let s0 : St := { st with env := [(selfKey, .obj "Point" fs), ("o", .obj "Point" [("@y", .int b'), ("@x", .int a')])] }
  refine table_call_pure s0 (m := ClassMember.toMethod "Point" (.defn SpineleanObjects.Point.«add»)) rfl rfl ?_ rfl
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
  show denote _ SpineleanObjects.Point.«add».body c s0 = _
  rw [SpineleanObjects.Code.Point.«add_eq»]
  have hv : var "o" c s0 = (.ok (.obj "Point" [("@y", .int b'), ("@x", .int a')]), s0) := rfl
  simp only [SpineleanObjects.Code.Point.«add», bind, RubyM.bind, h1, bindO_ok, binop_int, e1, hv, rx, e3,
    evalBinOp_add hx, liftE_ok, h2, e2, ry, e4, evalBinOp_add hy]
  exact point_new _ _ k c s0

/-- `a = Point.new(1, 2)` の呼び出しは、クラスのメソッドの仕様 `point_new` を状態 `st0` で使う。 -/
theorem call1 (m : IntMode) : Call1 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; exact point_new _ _ k _ st0⟩

/-- `b = Point.new(3, 4)` の呼び出しは、`point_new` を状態 `st1` で使う。 -/
theorem call2 (m : IntMode) : Call2 m :=
  ⟨1, fun k hk => by obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; exact point_new _ _ k _ st1⟩

/-- `c = a.add(b)` の呼び出しは、`point_add` を状態 `st2` で使う（中で `Point.new` を呼ぶので深さは 2 から）。 -/
theorem call3 (m : IntMode) : Call3 m :=
  ⟨2, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    exact point_add 1 2 3 4 k _ (fits_of_nonneg (by omega) (by decide)) (fits_of_nonneg (by omega) (by decide)) st2⟩

/-- `puts c.sum` の呼び出しは、`point_sum` を状態 `st3` で使う。 -/
theorem call4 (m : IntMode) : Call4 m :=
  ⟨1, fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact point_sum 4 6 k _ (fits_of_nonneg (by omega) (by decide)) st3⟩

/-- `puts apply(5) { |v| v * 3 }` の呼び出しは軽いので、深さを `k + 2` の形にして、両モードで計算して示す
（ブロックは `yield` で1回呼ばれるだけ）。 -/
theorem call5 (m : IntMode) : Call5 m := by
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  cases m <;> rfl

theorem program_output : ProgramOutput :=
  program_output_of_steps (step1_of_call call1) (step2_of_call call2) (step3_of_call call3) (step4_of_call call4)
    (step5_of_call call5)
