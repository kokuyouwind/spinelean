import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntGcdOpen
import SpinelSem.ExcLemmas
import SpinelSem.ObjectLemmas
import SpinelSem.Specs.IntGcd

/-!
# tests/programs/int_gcd_open.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntGcdOpen.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntGcdOpen.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntGcdOpen.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntGcdOpen

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_gcd_open.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntGcdOpen.program =
      { stdout := "6\n6\n7\n12\n12\n0\n[6, 36]\nnot an integer\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### 組み込みクラスを開く形のままの Spinel の Integer#gcd・lcm

docs/decisions/2026-12-02-open-class-inherit.md。Spinel の builtins/integer.rb の `class Integer` の `gcd`・`lcm` を、
`class Integer ... end` の形のまま書いたもの。`Specs/IntGcd.lean`（受け手を第1引数 `x` にした版）と同じ性質を、
レシーバつきの呼び出し `x.gcd(y)`・`x.lcm(y)` の言葉で示す。

- `gcd_send`: 整数 x, y について、`x.gcd(y)` は `Int.gcd x y` を返し、状態を変えない
- `gcd_send_type_error`: Integer でない y について、`x.gcd(y)` は TypeError「not an integer」で止まる
- `lcm_send`: 整数 x, y について、`x.lcm(y)` は `Int.lcm x y` を返し、状態を変えない

前提は前と同じ（Spinel モードでは |x|, |y|（lcm は結果も）が int64 に収まる。|y| が while の上限 `c.fuel` より小さい）。
メソッド表 `ms` は、`Integer#gcd`・`Integer#lcm` が `class Integer` で足したメソッドであること（`hmg`・`hml`）だけを前提にする。
-/

/-- `class Integer` で足した `gcd` のメソッド表での形（`Integer#gcd(self, other)`）。 -/
abbrev gcdM : MethodDef := ClassMember.toMethod "Integer" (.defn IntGcdOpen.Integer.«gcd»)
/-- `class Integer` で足した `lcm` のメソッド表での形。 -/
abbrev lcmM : MethodDef := ClassMember.toMethod "Integer" (.defn IntGcdOpen.Integer.«lcm»)

/-- `gcd` の while を回しているときのローカル変数（a, b は符号つき）。 -/
def gcdSt (st : St) (x y a b : Int) : St :=
  { st with env := [("b", .int b), ("a", .int a), (selfKey, .int x), ("other", .int y)] }

/-- Ruby の `%`（`Int.fmod`）は、割る数と同じ向きに -b の側から寄せる: `a.fmod b = -((-a).fmod (-b))`。 -/
theorem fmod_eq_neg_fmod_neg (a b : Int) : a.fmod b = -((-a).fmod (-b)) := by
  rw [Int.fmod_def, Int.fmod_def, Int.neg_fdiv_neg]
  simp [Int.neg_mul]; omega

/-- 0 でない b で割った余り `a % b` の絶対値は |b| より小さい（b が負でも）。 -/
theorem natAbs_fmod_lt (a b : Int) (hb : b ≠ 0) : (a.fmod b).natAbs < b.natAbs := by
  rcases Int.lt_or_gt_of_ne hb with h | h
  · have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -b by omega)
    have h2 := Int.fmod_lt_of_pos (-a) (show 0 < -b by omega)
    rw [fmod_eq_neg_fmod_neg]; omega
  · have h1 := Int.fmod_nonneg_of_pos a h
    have h2 := Int.fmod_lt_of_pos a h
    omega

/-- `a, b = b, a % b` は最大公約数を変えない。 -/
theorem gcd_fmod (a b : Int) : Int.gcd b (a.fmod b) = Int.gcd a b := by
  rw [Int.fmod_def, Int.gcd_sub_mul_left_right, Int.gcd_comm]

/-- `gcd` の while（`a, b = b, a % b` を b が 0 になるまで、符号つきのまま）は、b を 0 にし、a を絶対値が `Int.gcd a b` の
整数にして終わる（a, b がモードの範囲に収まり、|b| が while の上限より小さい）。 -/
theorem gcd_loop (x y : Int) (c : Ctx) (st : St) (a b : Int) (ha : Fits c.mode a) (hb : Fits c.mode b)
    (hfuel : b.natAbs < c.fuel) :
    ∃ g : Int, g.natAbs = Int.gcd a b ∧ Fits c.mode g ∧
      whileM (do binop .ne (← var "b") (← lit 0)) (do
        masgnM [(.var "a"), (.var "b")] [← var "b", ← binop .mod (← var "a") (← var "b")]) c (gcdSt st x y a b)
        = (.ok .nil, gcdSt st x y g 0) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  generalize hW : whileM _ _ c (gcdSt st x y a b) = W
  let μ : St → Nat := fun s' => match s'.env.lookup "b" with
    | .int i => i.natAbs
    | _ => 0
  have hres := whileM_inv_eq hW
    (fun s' => ∃ a' b', b'.natAbs ≤ b.natAbs ∧ Fits c.mode a' ∧ Fits c.mode b' ∧ Int.gcd a' b' = Int.gcd a b ∧
      s' = gcdSt st x y a' b')
    (fun s' => ∃ g : Int, g.natAbs = Int.gcd a b ∧ Fits c.mode g ∧ s' = gcdSt st x y g 0) μ ?step
    ⟨a, b, by omega, ha, hb, rfl, rfl⟩
    (by simp [μ, gcdSt, Env.lookup_cons]; omega)
  case step =>
    clear hW
    rintro s' ⟨a', b', hb', ha', hfb, hg, rfl⟩
    refine ⟨.bool (decide (b' ≠ 0)), gcdSt st x y a' b', ?_, ?_, ?_⟩
    · simp [gcdSt, rubym, lit_run h0]
    · intro ht
      simp only [truthy_bool, decide_eq_true_eq] at ht
      have hlt := natAbs_fmod_lt a' b' ht
      have hfit : Fits c.mode (a'.fmod b') := by
        rcases hfb with h | ⟨h1, h2⟩
        · exact .inl h
        · have hmax : int64Max = 9223372036854775807 := rfl
          simp only [int64Min, hmax] at h1 h2
          exact .inr ⟨by simp only [int64Min]; omega, by simp only [hmax]; omega⟩
      refine ⟨.nil, gcdSt st x y b' (a'.fmod b'), ?_, ⟨b', a'.fmod b', by omega, hfb, hfit, ?_, rfl⟩, ?_⟩
      · simp [gcdSt, rubym, Env.set, selfKey, evalBinOp_mod ht hfit]
      · rw [gcd_fmod, hg]
      · simp [μ, gcdSt, Env.lookup_cons]; omega
    · intro hf
      simp only [truthy_bool, decide_eq_false_iff_not, Decidable.not_not] at hf
      subst hf
      refine ⟨a', ?_, ha', rfl⟩
      rw [← hg, Int.gcd_zero_right]
  obtain ⟨s', rfl, g, hga, hgf, rfl⟩ := hres
  exact ⟨g, hga, hgf, rfl⟩

/-- |x|, |y| がモードの範囲に収まれば `Int.gcd x y` も収まる。 -/
theorem fits_gcd {m : IntMode} {x y : Int} (hx : Fits m (x.natAbs : Int)) (hy : Fits m (y.natAbs : Int)) :
    Fits m (Int.gcd x y : Int) := by
  rcases hx with h | ⟨_, hx2⟩
  · exact .inl h
  · rcases hy with h | ⟨_, hy2⟩
    · exact .inl h
    · refine .inr ⟨by simp only [int64Min]; omega, ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simp only [Int.gcd_zero_left]; exact hy2
      · have := Nat.gcd_le_left y.natAbs (show 0 < x.natAbs by omega)
        simp only [Int.gcd]; omega

/-- `gcd` の本体は `Int.gcd x y` を返し、出力とヒープを変えない（メソッド表によらない。組み込みの `Integer#gcd` も同じ本体。
`Specs/IntArrays.lean`）。終わったときのローカル変数 a は、絶対値が `Int.gcd x y` の整数 g。 -/
theorem gcd_body (ms : Methods) (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hfuel : y.natAbs < c.fuel) :
    ∃ g : Int, denote (table ms k) gcdM.body c { st with env := gcdM.params.zip [.int x, .int y] } =
      (.ok (.int (Int.gcd x y : Int)), gcdSt st x y g 0) := by
  show ∃ g, denote _ IntGcdOpen.Integer.«gcd».body _ _ = _
  rw [IntGcdOpen.Code.Integer.«gcd_eq»]
  have hp : gcdM.params = [selfKey, "other"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have hfx := (Specs.IntGcd.fits_of_natAbs hx).1
  have hfy := (Specs.IntGcd.fits_of_natAbs hy).1
  obtain ⟨g, hga, hgf, hloop⟩ := gcd_loop x y c st x y hfx hfy hfuel
  have hgn : Fits c.mode (-g) := by
    have := fits_gcd hx hy
    rw [← hga] at this
    exact (Specs.IntGcd.fits_of_natAbs this).2
  refine ⟨g, ?_⟩
  simp only [gcdSt, selfKey] at hloop
  by_cases hg0 : g < 0 <;>
  simp [IntGcdOpen.Code.Integer.«gcd», hp, rubym, List.lookup, lit_run h0, selfVal, evalSelf, selfKey,
    Env.set, gcdSt, hloop, hg0, negM_run hgn] <;>
  omega


/-- メソッド表の `Integer#gcd` を呼ぶと `Int.gcd x y` を返し、状態を変えない。 -/
theorem gcd_table (ms : Methods) (hms : ms.find? (methodKey "Integer" "gcd") = some gcdM) (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hfuel : y.natAbs < c.fuel) :
    table ms (k + 1) (methodKey "Integer" "gcd") [.int x, .int y] c st = (.ok (.int (Int.gcd x y : Int)), st) :=
  have ⟨_, hb⟩ := gcd_body ms k x y c st hx hy hfuel
  table_call_pure (m := gcdM) _ hms rfl hb rfl

/-- **`x.gcd(y)` の仕様**: 整数 x, y について、`class Integer` で足した `gcd` は `Int.gcd x y` を返し、状態を変えない
（|x|, |y| がモードの範囲に収まり、|y| が while の上限 `c.fuel` より小さい）。 -/
theorem gcd_send (ms : Methods) (hms : ms.find? (methodKey "Integer" "gcd") = some gcdM) (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hfuel : y.natAbs < c.fuel) :
    dispatch (table ms (k + 1)) (.int x) "gcd" [.int y] c st = (.ok (.int (Int.gcd x y : Int)), st) := by
  rw [dispatch_int_open (f := "gcd") (hb := by decide)]
  exact gcd_table ms hms k x y c st hx hy hfuel

/-- **`x.gcd(y)` の TypeError**: `is_a?(Integer)` が偽の値 y（Float・String・nil など）について、`x.gcd(y)` は
TypeError「not an integer」で止まり、状態を変えない。 -/
theorem gcd_send_type_error (ms : Methods) (hms : ms.find? (methodKey "Integer" "gcd") = some gcdM) (k : Nat) (x : Int)
    (y : Value) (hy : isAV y "Integer" = false) (c : Ctx) (st : St) :
    dispatch (table ms (k + 1)) (.int x) "gcd" [y] c st = (.error (.exc "TypeError" "not an integer"), st) := by
  rw [dispatch_int_open (f := "gcd") (hb := by decide)]
  have hp : gcdM.params = [selfKey, "other"] := rfl
  rw [table_call_error (e := .exc "TypeError" "not an integer") (st2 := { st with env := gcdM.params.zip [.int x, y] })
    hms rfl ?_]
  · rfl
  · show denote _ IntGcdOpen.Integer.«gcd».body _ _ = _
    rw [IntGcdOpen.Code.Integer.«gcd_eq»]
    simp [IntGcdOpen.Code.Integer.«gcd», hp, rubym, hy, selfKey]

/-- **`x.lcm(y)` の仕様**: 整数 x, y について、`class Integer` で足した `lcm` は `Int.lcm x y` を返し、状態を変えない
（|x|, |y| と `Int.lcm x y` がモードの範囲に収まり、|y| が while の上限 `c.fuel` より小さい）。`lcm` の中の `gcd(other)` は
レシーバなしの呼び出し（`self.gcd(other)`）で、`gcd_send` を使う。 -/
theorem lcm_send (ms : Methods) (hmg : ms.find? (methodKey "Integer" "gcd") = some gcdM)
    (hml : ms.find? (methodKey "Integer" "lcm") = some lcmM) (k : Nat) (x y : Int)
    (c : Ctx) (st : St) (hx : Fits c.mode (x.natAbs : Int)) (hy : Fits c.mode (y.natAbs : Int))
    (hl : Fits c.mode (Int.lcm x y : Int)) (hfuel : y.natAbs < c.fuel) :
    dispatch (table ms (k + 2)) (.int x) "lcm" [.int y] c st = (.ok (.int (Int.lcm x y : Int)), st) := by
  rw [dispatch_int_open (f := "lcm") (hb := by decide)]
  have hp : lcmM.params = [selfKey, "other"] := rfl
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have hnx := (Specs.IntGcd.fits_of_natAbs hx).2
  have hny := (Specs.IntGcd.fits_of_natAbs hy).2
  have hg := fun s => gcd_send ms hmg k x y c s hx hy hfuel
  by_cases hz : x = 0 ∨ y = 0
  · refine table_call_pure (m := lcmM) { st with env := [(selfKey, .int x), ("other", .int y)] } hml rfl ?_ rfl
    show denote _ IntGcdOpen.Integer.«lcm».body _ _ = _
    rw [IntGcdOpen.Code.Integer.«lcm_eq»]
    have hl0 : Int.lcm x y = 0 := by rcases hz with rfl | rfl <;> simp
    rcases hz with rfl | rfl <;>
    simp [IntGcdOpen.Code.Integer.«lcm», hp, rubym, List.lookup, orM_run, lit_run h0, hl0, selfVal, evalSelf, selfKey] <;>
    (try (intro h1 h2; exact absurd h1 h2))
  · obtain ⟨n, hxn⟩ := Int.eq_nat_or_neg x
    obtain ⟨p, hyp⟩ := Int.eq_nat_or_neg y
    have hxa : x.natAbs = n := by rcases hxn with rfl | rfl <;> simp
    have hya : y.natAbs = p := by rcases hyp with rfl | rfl <;> simp
    have hn : 0 < n := by rcases hxn with rfl | rfl <;> omega
    have hp0 : 0 < p := by rcases hyp with rfl | rfl <;> omega
    have hgpos : 0 < Int.gcd x y := Nat.gcd_pos_of_pos_left _ (by omega)
    have hlcm : (Int.lcm x y : Int) = ((n / Int.gcd x y : Nat) : Int) * (p : Int) := by
      simp only [Int.lcm, Nat.lcm, Int.gcd]
      rw [← Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _), hxa, hya]
      simp
    generalize Int.gcd x y = G at hgpos hlcm hg
    have hdiv : evalBinOp c.mode .div (.int n) (.int G) = .ok (.int ((n / G : Nat) : Int)) := by
      have := evalBinOp_div_nat (m := c.mode) n (G : Int) (by omega) (hxa ▸ hx)
      simpa using this
    have hmul : evalBinOp c.mode .mul (.int ((n / G : Nat) : Int)) (.int p) = .ok (.int (((n / G : Nat) : Int) * p)) :=
      evalBinOp_mul (hlcm ▸ hl)
    push_cast at hmul
    refine table_call_pure (m := lcmM)
      { st with env := [("b", .int p), ("a", .int n), ("g", .int G), (selfKey, .int x), ("other", .int y)] }
      hml rfl ?_ rfl
    show denote _ IntGcdOpen.Integer.«lcm».body _ _ = _
    rw [IntGcdOpen.Code.Integer.«lcm_eq», hlcm]
    have hn1 : ¬ ((n : Int) < 0) := by omega
    have hn2 : -(n : Int) < 0 := by omega
    have hp1 : ¬ ((p : Int) < 0) := by omega
    have hp2 : -(p : Int) < 0 := by omega
    rcases hxn with rfl | rfl <;> rcases hyp with rfl | rfl <;>
    simp [hn1, hp1, IntGcdOpen.Code.Integer.«lcm», hp, rubym, List.lookup, orM_run, lit_run h0, hg,
      negM_run hnx, negM_run hny, Env.set, selfVal, evalSelf, selfKey,
      hdiv, hmul, hn, hp0, Nat.pos_iff_ne_zero.mp hn, Nat.pos_iff_ne_zero.mp hp0]

end SpinelSem.Specs.IntGcdOpen
