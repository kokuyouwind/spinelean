import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Ip4Addr
import SpinelSem.ExcLemmas
import SpinelSem.HeapLemmas
import SpinelSem.IntBitLemmas
import SpinelSem.IntQueryLemmas
import SpinelSem.LogicLemmas
import SpinelSem.ObjectLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/ip4_addr.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Ip4Addr.Code.<メソッド名>`）と、
それが評価器と一致すること（`Ip4Addr.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Ip4Addr.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Ip4Addr

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ip4_addr.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Ip4Addr.program =
      { stdout := "\"192.168.1.0\"\n24\ntrue\nfalse\n\"10.0.0.0\"\ntrue\n\"10.1.2.3\"\n\"invalid address: 4294967296\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
アドレスはヒープに置いたオブジェクト `obj o`（`@addr`・`@mask_addr` を書き換えるので、意味論はヒープに置く）。
定数 `Ip4Addr::IN4MASK` が定義されたヒープ（`HasMask`）を前提にする。k は「下の何桁を 0 にするか」（k = 32 - p、p はマスクの長さ）。

- 整数の性質: `maskK k = 2^32 - 2^k`（上の 32 - k 桁が 1）は `(IN4MASK >> k) << k`（`in4_shr_shl`）、
  `y & maskK k = (y >> k) << k`（`intAnd_maskK`）、`IN4MASK ^ maskK k = 2^k - 1`（`in4_xor_mask`）
- `include_call`: `include?` はもとの比べ方そのまま（範囲 `[a & m, a | (IN4MASK ^ m)]` が引数の範囲を含むか）
- **`include_host`**: ネットワーク（`netOf a k`・`maskK k`）がホスト x（マスク IN4MASK）を含むのは `x & mask == net` のとき。
  `include_host_shift`: 同じことを上の桁 `x >> k == a >> k` で
- `mask_bang_call`・`mask_call`: `mask!(p)`・`mask(p)` は上の p 桁だけを残したアドレスと、長さ p のマスク
- `set_call`・`set_invalid`・`ip4_call`・`ip4_invalid`: 0〜IN4MASK のアドレスを受け、範囲の外は ArgumentError
- `prefix_call`・`prefix_of_mask`: `prefix` は while でマスクの 1 の桁を数える。`mask(p)` の `prefix` は p
- **`ip4_mask_include`**: 式 `ip4(a).mask(p).include?(ip4(x))` は `x >> (32 - p) == a >> (32 - p)` を返す
-/

def in4 : Int := 4294967295

theorem nat_and_mask (n k : Nat) (hn : n < 2 ^ 32) (hk : k ≤ 32) :
    n &&& (2 ^ 32 - 2 ^ k) = n / 2 ^ k * 2 ^ k := by
  have hm : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.one_mul, Nat.sub_add_cancel hk]
  rw [hm, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp -implicitDefEqProofs only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : k ≤ i
  · by_cases h32 : i < 32
    · have : i - k < 32 - k := by omega
      simp [hi, this, Nat.add_sub_cancel' hi]
    · have : ¬ (i - k < 32 - k) := by omega
      have hb : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this, hb]
  · simp [hi]

theorem pow_le32 {k : Nat} (hk : k ≤ 32) : (2 : Int) ^ k ≤ 2 ^ 32 := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) hk
  exact_mod_cast this

/-- マスクの値（下の k 桁が 0、上の 32 - k 桁が 1）。 -/
def maskK (k : Nat) : Int := 2 ^ 32 - 2 ^ k

theorem in4_shr_shl : ∀ k, k ≤ 32 → in4 / 2 ^ k * 2 ^ k = maskK k := by
  decide +kernel

theorem in4_xor_mask : ∀ k, k ≤ 32 → intXor in4 (maskK k) = 2 ^ k - 1 := by
  decide +kernel

theorem intAnd_maskK {y : Int} (h0 : 0 ≤ y) (h1 : y < 2 ^ 32) {k : Nat} (hk : k ≤ 32) :
    intAnd y (maskK k) = y / 2 ^ k * 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, by omega⟩
  have hp := pow_le32 hk
  have hm : maskK k = Int.ofNat (2 ^ 32 - 2 ^ k) := by
    have hle := Nat.pow_le_pow_right (n := 2) (by omega) hk
    have hc : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
    simp -implicitDefEqProofs only [maskK, Int.ofNat_eq_natCast]; omega
  rw [hm]
  show Int.ofNat (n &&& (2 ^ 32 - 2 ^ k)) = _
  rw [nat_and_mask n k (by omega) hk]
  push_cast; rfl

theorem intOr_low {q : Int} (hq : 0 ≤ q) (k : Nat) : intOr (q * 2 ^ k) (2 ^ k - 1) = q * 2 ^ k + (2 ^ k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, q = n := ⟨q.toNat, by omega⟩
  have hc : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
  have hone := Nat.one_le_two_pow (n := k)
  have h1 : (2 : Int) ^ k - 1 = Int.ofNat (2 ^ k - 1) := by
    simp -implicitDefEqProofs only [Int.ofNat_eq_natCast]; omega
  have h2 : (n : Int) * 2 ^ k = Int.ofNat (2 ^ k * n) := by simp -implicitDefEqProofs only [Int.ofNat_eq_natCast]; push_cast; rw [Int.mul_comm]
  rw [h1, h2]
  show Int.ofNat (2 ^ k * n ||| (2 ^ k - 1)) = _
  rw [← Nat.two_pow_add_eq_or_of_lt (Nat.sub_lt (Nat.two_pow_pos k) (by omega))]
  simp -implicitDefEqProofs only [Int.ofNat_eq_natCast]
  have : ((2 ^ k * n : Nat) : Int) = (n : Int) * 2 ^ k := by push_cast; rw [Int.mul_comm]
  omega

theorem intAnd_in4 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : intAnd x in4 = x := by
  have := intAnd_pow_sub_one x 32
  rw [show (2 : Int) ^ 32 - 1 = in4 by decide] at this
  rw [this]; omega

theorem intXor_in4_self : intXor in4 in4 = 0 := by decide
theorem intOr_zero (x : Int) : intOr x 0 = x := by cases x <;> simp [intOr, natAndNot]

/-- `include?` の比べ方: ネットワーク（番地 a の上の 32 - k 桁、マスク maskK k）がホスト x を含むかは、
x の上の 32 - k 桁が a と同じか。 -/
theorem include_arith {a x : Int} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) {k : Nat} (hk : k ≤ 32) :
    (decide (a / 2 ^ k * 2 ^ k ≤ x) && decide (x ≤ a / 2 ^ k * 2 ^ k + (2 ^ k - 1))) =
      decide (intAnd x (maskK k) = a / 2 ^ k * 2 ^ k) := by
  rw [intAnd_maskK hx0 hx1 hk]
  have hP : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  generalize (2 : Int) ^ k = P at hP ⊢
  have e1 := Int.ediv_mul_le x (Int.ne_of_gt hP)
  have e2 := Int.lt_ediv_add_one_mul_self x hP
  rw [Int.add_mul, Int.one_mul] at e2
  rcases Int.lt_trichotomy (x / P) (a / P) with h | h | h
  · have hm := Int.mul_le_mul_of_nonneg_right (show x / P + 1 ≤ a / P by omega) (Int.le_of_lt hP)
    rw [Int.add_mul, Int.one_mul] at hm
    have hne : x / P * P ≠ a / P * P := by omega
    simp -implicitDefEqProofs only [hne, decide_false]
    have : ¬ (a / P * P ≤ x) := by omega
    simp [this]
  · rw [h] at e1 e2 ⊢
    simp -implicitDefEqProofs only [decide_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have hm := Int.mul_le_mul_of_nonneg_right (show a / P + 1 ≤ x / P by omega) (Int.le_of_lt hP)
    rw [Int.add_mul, Int.one_mul] at hm
    have hne : x / P * P ≠ a / P * P := by omega
    simp -implicitDefEqProofs only [hne, decide_false]
    have : ¬ (x ≤ a / P * P + (P - 1)) := by omega
    simp [this]


abbrev ipMs : Methods := Ip4Addr.«ip4» :: Ip4Addr.«Ip4Addr».methodsIn []

def obj (o : Nat) : Value := .ref "Ip4Addr" o

theorem self_env (o : Nat) (rest : Env) (h0 : List.lookup ctorKey rest = none) :
    curRef ((selfKey, obj o) :: rest) = some o := curRef_self (cls := "Ip4Addr") (by simp -implicitDefEqProofs only [List.lookup, show (ctorKey == selfKey) = false by decide, h0]) (by simp [List.lookup, obj])

theorem begin_call (k o : Nat) (fs : List (String × Value)) (a m : Int) (c : Ctx) (st : St)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int a) (hm : Env.lookup fs "@mask_addr" = .int m) :
    table ipMs (k + 1) (methodKey "Ip4Addr" "begin_addr") [obj o] c st = (.ok (.int (intAnd a m)), st) := by
  refine table_call_pure (m := { name := methodKey "Ip4Addr" "begin_addr", params := [selfKey], body := Ip4Addr.Ip4Addr.«begin_addr».body })
    { st with env := [(selfKey, obj o)] } (by with_unfolding_all rfl) rfl ?_ rfl
  have hr : curRef [(selfKey, obj o)] = some o := self_env o [] rfl
  show denote _ Ip4Addr.Ip4Addr.«begin_addr».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«begin_addr_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«begin_addr», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [ivar, ivarO_ref (st := { st with env := [(selfKey, obj o)] }) hr hf, ha, hm, bindO_ok, dispatch_int, rubym, liftE]


/-- 定数 `Ip4Addr::IN4MASK` が定義されたヒープ。 -/
def HasMask (h : Heap) : Prop := constGet h "Ip4Addr::IN4MASK" = some (.int in4)

theorem end_call (k o : Nat) (fs : List (String × Value)) (a m : Int) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int a) (hm : Env.lookup fs "@mask_addr" = .int m) :
    table ipMs (k + 1) (methodKey "Ip4Addr" "end_addr") [obj o] c st = (.ok (.int (intOr a (intXor in4 m))), st) := by
  refine table_call_pure (m := { name := methodKey "Ip4Addr" "end_addr", params := [selfKey], body := Ip4Addr.Ip4Addr.«end_addr».body })
    { st with env := [(selfKey, obj o)] } (by with_unfolding_all rfl) rfl ?_ rfl
  have hr : curRef [(selfKey, obj o)] = some o := self_env o [] rfl
  show denote _ Ip4Addr.Ip4Addr.«end_addr».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«end_addr_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«end_addr», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [ivar, ivarO_ref (st := { st with env := [(selfKey, obj o)] }) hr hf, ha, hm, bindO_ok, dispatch_int, rubym, liftE,
    constM_run (st := { st with env := [(selfKey, obj o)] }) hK]

theorem dispatch_obj_ip (call : Callee) (o : Nat) (f : String) (vs : List Value) (hf : (f = "initialize") = False)
    (ha : (f = allocName) = False := by simp [allocName]) :
    dispatch call (obj o) f vs c st = call (methodKey "Ip4Addr" f) (obj o :: vs) c st :=
  dispatch_ref call o (by simp) (by simp) hf vs (by simp) ha

/-- **`net.include?(other)` の仕様**（もとの `include?` の比べ方そのまま）: 受け手の範囲 `[a & m, a | (IN4MASK ^ m)]` が
引数の範囲を含むか。状態は変えない。 -/
theorem include_call (k o p : Nat) (fs gs : List (String × Value)) (a m b n : Int) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int a) (hm : Env.lookup fs "@mask_addr" = .int m)
    (hg : fieldsGet st.heap p = some gs) (hb : Env.lookup gs "@addr" = .int b) (hn : Env.lookup gs "@mask_addr" = .int n) :
    table ipMs (k + 2) (methodKey "Ip4Addr" "include?") [obj o, obj p] c st =
      (.ok (.bool (decide (intAnd a m ≤ intAnd b n) && decide (intOr b (intXor in4 n) ≤ intOr a (intXor in4 m)))), st) := by
  refine table_call_pure (m := { name := methodKey "Ip4Addr" "include?", params := [selfKey, "other"], body := Ip4Addr.Ip4Addr.«include?».body })
    { st with env := [(selfKey, obj o), ("other", obj p)] } (by with_unfolding_all rfl) rfl ?_ rfl
  show denote _ Ip4Addr.Ip4Addr.«include?».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«include?_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«include?», andM_run, RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  have hs : selfVal c { st with env := [(selfKey, obj o), ("other", obj p)] } = (.ok (obj o), { st with env := [(selfKey, obj o), ("other", obj p)] }) := by
    simp [selfVal, evalSelf, liftE, List.lookup, selfKey]
  have hv : var "other" c { st with env := [(selfKey, obj o), ("other", obj p)] } = (.ok (obj p), { st with env := [(selfKey, obj o), ("other", obj p)] }) := by
    rw [var_run]; rfl
  by_cases h1 : intAnd a m ≤ intAnd b n <;>
    simp [rubym, h1, Value.truthy, hs, show ("other" = selfKey) = False by simp [selfKey], bindO_ok, dispatch_obj_ip _ _ "begin_addr" [] (by simp), dispatch_obj_ip _ _ "end_addr" [] (by simp),
    begin_call k o fs a m c { st with env := [(selfKey, obj o), ("other", obj p)] } hf ha hm,
    begin_call k p gs b n c { st with env := [(selfKey, obj o), ("other", obj p)] } hg hb hn,
    end_call k o fs a m c { st with env := [(selfKey, obj o), ("other", obj p)] } hK hf ha hm,
    end_call k p gs b n c { st with env := [(selfKey, obj o), ("other", obj p)] } hK hg hb hn]


/-- 上の 32 - k 桁だけを残したアドレス（`(a >> k) << k`）。 -/
def netOf (a : Int) (k : Nat) : Int := a / 2 ^ k * 2 ^ k

theorem netOf_bounds {a : Int} (h0 : 0 ≤ a) (k : Nat) : 0 ≤ netOf a k ∧ netOf a k ≤ a := by
  have hP : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  exact ⟨Int.mul_nonneg (Int.ediv_nonneg h0 (Int.le_of_lt hP)) (Int.le_of_lt hP), Int.ediv_mul_le a (Int.ne_of_gt hP)⟩

theorem netOf_netOf (a : Int) (k : Nat) : netOf (netOf a k) k = netOf a k := by
  have hP : (2 : Int) ^ k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  simp -implicitDefEqProofs only [netOf, Int.mul_ediv_cancel _ hP]

/-- **ホストのアドレスの `include?`**: マスクの長さ 32 - k のネットワーク（`ip4(a).mask(32 - k)` の形）が、ホストのアドレス
（`ip4(x)` の形。マスクは IN4MASK）を含むのは、`x & mask == net` のとき、つまり x と a の上の 32 - k 桁が同じとき。 -/
theorem include_host (k' o p : Nat) (fs gs : List (String × Value)) (a x : Int) (k : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hk : k ≤ 32)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int (netOf a k)) (hm : Env.lookup fs "@mask_addr" = .int (maskK k))
    (hg : fieldsGet st.heap p = some gs) (hb : Env.lookup gs "@addr" = .int x) (hn : Env.lookup gs "@mask_addr" = .int in4) :
    table ipMs (k' + 2) (methodKey "Ip4Addr" "include?") [obj o, obj p] c st =
      (.ok (.bool (decide (intAnd x (maskK k) = netOf a k))), st) := by
  rw [include_call k' o p fs gs _ _ _ _ c st hK hf ha hm hg hb hn]
  obtain ⟨hn0, hn1⟩ := netOf_bounds ha0 k
  have hq : 0 ≤ a / 2 ^ k := Int.ediv_nonneg ha0 (Int.le_of_lt (Int.pow_pos (by decide)))
  rw [intAnd_maskK hn0 (by omega) hk, intAnd_in4 hx0 hx1, intXor_in4_self, intOr_zero, in4_xor_mask k hk]
  rw [show netOf a k / 2 ^ k * 2 ^ k = netOf a k from netOf_netOf a k]
  rw [show intOr (netOf a k) (2 ^ k - 1) = netOf a k + (2 ^ k - 1) from intOr_low hq k]
  simp -implicitDefEqProofs only [netOf]
  exact congrArg (fun b => ((.ok (.bool b) : Except Error Value), st)) (include_arith hx0 hx1 hk)

/-- 同じことを、上の 32 - k 桁（`x >> k` と `a >> k`）が等しいことで。 -/
theorem include_host_shift (k' o p : Nat) (fs gs : List (String × Value)) (a x : Int) (k : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hk : k ≤ 32)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int (netOf a k)) (hm : Env.lookup fs "@mask_addr" = .int (maskK k))
    (hg : fieldsGet st.heap p = some gs) (hb : Env.lookup gs "@addr" = .int x) (hn : Env.lookup gs "@mask_addr" = .int in4) :
    table ipMs (k' + 2) (methodKey "Ip4Addr" "include?") [obj o, obj p] c st =
      (.ok (.bool (decide (x / 2 ^ k = a / 2 ^ k))), st) := by
  rw [include_host k' o p fs gs a x k c st hK ha0 ha1 hx0 hx1 hk hf ha hm hg hb hn, intAnd_maskK hx0 hx1 hk]
  have hP : (2 : Int) ^ k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  simp -implicitDefEqProofs only [netOf]
  by_cases h : x / 2 ^ k = a / 2 ^ k
  · simp [h]
  · have : ¬ x / 2 ^ k * 2 ^ k = a / 2 ^ k * 2 ^ k := fun e => h (Int.eq_of_mul_eq_mul_right hP e)
    simp [h, this]


theorem fits_small {m : IntMode} {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ 2 ^ 32) : Fits m n := fits_of_nonneg h0 (by omega)

theorem maskK_bounds {k : Nat} (hk : k ≤ 32) : 0 ≤ maskK k ∧ maskK k ≤ 2 ^ 32 := by
  have := pow_le32 hk
  have : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  simp -implicitDefEqProofs only [maskK]; omega

/-- マスクの長さ p のフィールド（もとの `mask!` が `@mask_addr`、`@addr` の順に書く）。 -/
def maskedFields (fs : List (String × Value)) (a : Int) (k : Nat) : List (String × Value) :=
  Env.put (Env.put fs "@mask_addr" (.int (maskK k))) "@addr" (.int (netOf a k))

/-- **`x.mask!(p)` の仕様**（0 ≤ p ≤ 32）: k = 32 - p として、`@mask_addr` を上の p 桁が 1 のマスク（`maskK k`）に、
`@addr` を上の p 桁だけを残したアドレス（`netOf a k`）に書き換え、自分を返す。 -/
theorem mask_bang_call (k' o : Nat) (fs : List (String × Value)) (a : Int) (p : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hp : p ≤ 32)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int a) :
    table ipMs (k' + 1) (methodKey "Ip4Addr" "mask!") [obj o, .int p] c st =
      (.ok (obj o), { st with heap := st.heap.set o (.fields (maskedFields fs a (32 - p))) }) := by
  have hlt : o < st.heap.length := fieldsGet_lt hf
  have hpk : (32 : Int) - (p : Int) = ((32 - p : Nat) : Int) := by omega
  have hmk := in4_shr_shl (32 - p) (by omega)
  obtain ⟨hm0, hm1⟩ := maskK_bounds (k := 32 - p) (by omega)
  obtain ⟨hn0, hn1⟩ := netOf_bounds ha0 (32 - p)
  have hr : ∀ v, curRef (Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" v) = some o := by
    intro v; simp [Env.set, Env.put, curRef, List.lookup, ctorKey, selfKey, obj]
  have hf2 : fieldsGet (st.heap.set o (.fields (Env.put fs "@mask_addr" (.int (maskK (32 - p)))))) o = some (Env.put fs "@mask_addr" (.int (maskK (32 - p)))) :=
    fieldsGet_set_self hlt _
  have ha2 : Env.lookup (Env.put fs "@mask_addr" (.int (maskK (32 - p)))) "@addr" = .int a := by
    rw [Env.lookup_put_of_ne _ _ (by decide)]; exact ha
  rw [table_call (m := { name := methodKey "Ip4Addr" "mask!", params := [selfKey, "prefixlen"], body := Ip4Addr.Ip4Addr.«mask!».body })
    (st2 := { st with env := Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" (.int ((32 - p : Nat) : Int)), heap := st.heap.set o (.fields (maskedFields fs a (32 - p))) })
    (by with_unfolding_all rfl) rfl ?_]
  show denote _ Ip4Addr.Ip4Addr.«mask!».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«mask!_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«mask!», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [rubym, orM_run, lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), lit_run (fits_small (show (0:Int) ≤ 32 by omega) (by omega)),
    Value.truthy, show ¬ (p : Int) < 0 by omega, show ¬ (p : Int) > 32 by omega, show ("prefixlen" = selfKey) = False by simp [selfKey],
    evalBinOp_sub (fits_small (show (0 : Int) ≤ 32 - p by omega) (by omega)), hpk, liftE, bindO_ok,
    constM_run (st := { st with env := Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" (.int ((32 - p : Nat) : Int)) }) hK,
    dispatch_int, evalSend_int_shr, Env.lookup_put_self, Env.lookup_set_self,
    evalSend_int_shl (m := c.mode) (a := in4 / 2 ^ (32 - p)) (k := 32 - p) (by rw [hmk]; exact fits_small hm0 hm1), hmk, ivar, ivarSet,
    ivarSetO_ref (st := { st with env := Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" (.int ((32 - p : Nat) : Int)) }) (hr _) hf,
    St.setHeap,
    ivarO_ref (st := { st with env := Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" (.int ((32 - p : Nat) : Int)), heap := st.heap.set o (.fields (Env.put fs "@mask_addr" (.int (maskK (32 - p))))) }) (hr _) hf2, ha2,
    evalSend_int_shl (m := c.mode) (a := a / 2 ^ (32 - p)) (k := 32 - p) (fits_small hn0 (by simp -implicitDefEqProofs only [netOf] at hn1 ⊢; omega)),
    ivarSetO_ref (st := { st with env := Env.set [(selfKey, obj o), ("prefixlen", .int p)] "masklen" (.int ((32 - p : Nat) : Int)), heap := st.heap.set o (.fields (Env.put fs "@mask_addr" (.int (maskK (32 - p))))) }) (hr _) hf2,
    List.set_set, maskedFields, netOf]
  simp [selfVal, evalSelf, Env.set, Env.put, List.lookup, selfKey, liftE]


/-- **`Ip4Addr.new(a, m)` の仕様**: ヒープの末尾に `@addr = a`・`@mask_addr = m` のオブジェクトを置き、その参照を返す。 -/
theorem new_call (va vm : Value) (k : Nat) (c : Ctx) (st : St) :
    newObj (table ipMs (k + 1)) "Ip4Addr" [va, vm] c st =
      (.ok (obj st.heap.length), { st with heap := st.heap ++ [.fields [("@mask_addr", vm), ("@addr", va)]] }) := by
  unfold newObj
  rw [table_call (m := MethodDef.allocFirst "Ip4Addr" (ClassMember.toMethod "Ip4Addr" (.defn Ip4Addr.Ip4Addr.«initialize»)))
    (st2 := { st with env := [(ctorKey, obj st.heap.length), ("addr", va), ("mask_addr", vm)], heap := st.heap ++ [.fields [("@mask_addr", vm), ("@addr", va)]] })
    (by with_unfolding_all rfl) rfl ?_ (by decide)]
  simp [MethodDef.allocFirst, ClassMember.toMethod, Ip4Addr.Ip4Addr.«initialize», ctorName, denote, rubym, dispatch, dispatchO, allocName, allocO,
    ivarSet, ivarSetO, curRef, List.lookup, ctorKey, Env.set, Env.put, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, Env.lookup, var, obj]


/-- マスクの長さ p（k = 32 - p）のネットワークのフィールド。 -/
def netFields (a : Int) (k : Nat) : List (String × Value) := [("@mask_addr", .int (maskK k)), ("@addr", .int (netOf a k))]

theorem hasMask_append {h : Heap} (hK : HasMask h) (h' : Heap) : HasMask (h ++ h') := constGet_append_of_some hK h'

/-- **`x.mask(p)` の仕様**（0 ≤ p ≤ 32）: k = 32 - p として、上の p 桁だけを残したアドレスと、上の p 桁が 1 のマスクを持つ
新しいオブジェクトをヒープの末尾に置いて返す（もとのオブジェクトは変えない）。 -/
theorem mask_call (k' o : Nat) (fs : List (String × Value)) (a : Int) (mv : Value) (p : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hp : p ≤ 32)
    (hf : fieldsGet st.heap o = some fs) (ha : Env.lookup fs "@addr" = .int a) (hm : Env.lookup fs "@mask_addr" = mv) :
    table ipMs (k' + 2) (methodKey "Ip4Addr" "mask") [obj o, .int p] c st =
      (.ok (obj st.heap.length), { st with heap := st.heap ++ [.fields (netFields a (32 - p))] }) := by
  have hr : curRef [(selfKey, obj o), ("prefixlen", .int p)] = some o := self_env o _ rfl
  rw [table_call (m := { name := methodKey "Ip4Addr" "mask", params := [selfKey, "prefixlen"], body := Ip4Addr.Ip4Addr.«mask».body })
    (st2 := { st with env := [(selfKey, obj o), ("prefixlen", .int p)], heap := st.heap ++ [.fields (netFields a (32 - p))] })
    (by with_unfolding_all rfl) rfl ?_]
  show denote _ Ip4Addr.Ip4Addr.«mask».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«mask_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«mask», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  have hK' := hasMask_append hK [.fields [("@mask_addr", mv), ("@addr", .int a)]]
  have hl := mask_bang_call k' st.heap.length [("@mask_addr", mv), ("@addr", .int a)] a p c
    { st with env := [(selfKey, obj o), ("prefixlen", .int p)], heap := st.heap ++ [.fields [("@mask_addr", mv), ("@addr", .int a)]] }
    hK' ha0 ha1 hp (by simp) (by simp [Env.lookup, List.lookup])
  simp [ivar, ivarO_ref (st := { st with env := [(selfKey, obj o), ("prefixlen", .int p)] }) hr hf, ha, hm, bindO_ok,
    new_call, var_run, show Env.lookup [(selfKey, obj o), ("prefixlen", .int p)] "prefixlen" = .int p by simp [Env.lookup, List.lookup, selfKey], dispatch_obj_ip _ _ "mask!" _ (by simp)] at hl ⊢
  rw [hl]
  simp [maskedFields, netFields, Env.set, Env.put]


/-- **`x.set(n)` の仕様**（0 ≤ n ≤ IN4MASK）: `@addr` を n に書き換えて自分を返す。 -/
theorem set_call (k' o : Nat) (fs : List (String × Value)) (x : Int) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (hx0 : 0 ≤ x) (hx1 : x ≤ in4) (hf : fieldsGet st.heap o = some fs) :
    table ipMs (k' + 1) (methodKey "Ip4Addr" "set") [obj o, .int x] c st =
      (.ok (obj o), { st with heap := st.heap.set o (.fields (Env.put fs "@addr" (.int x))) }) := by
  have hr : curRef [(selfKey, obj o), ("addr", .int x)] = some o := self_env o _ rfl
  rw [table_call (m := { name := methodKey "Ip4Addr" "set", params := [selfKey, "addr"], body := Ip4Addr.Ip4Addr.«set».body })
    (st2 := { st with env := [(selfKey, obj o), ("addr", .int x)], heap := st.heap.set o (.fields (Env.put fs "@addr" (.int x))) })
    (by with_unfolding_all rfl) rfl ?_]
  show denote _ Ip4Addr.Ip4Addr.«set».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«set_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«set», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [rubym, orM_run, lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), Value.truthy,
    show ¬ x < 0 by omega, show ¬ x > in4 by omega, show ("addr" = selfKey) = False by simp [selfKey],
    constM_run (st := { st with env := [(selfKey, obj o), ("addr", .int x)] }) hK, liftE, bindO_ok, ivarSet,
    ivarSetO_ref (st := { st with env := [(selfKey, obj o), ("addr", .int x)] }) hr hf, St.setHeap]
  simp [selfVal, evalSelf, List.lookup, selfKey, liftE]

/-- 範囲の外の n の `x.set(n)` は ArgumentError「invalid address: n」。 -/
theorem set_invalid (k' o : Nat) (x : Int) (c : Ctx) (st : St) (hK : HasMask st.heap) (hx : x < 0 ∨ in4 < x) :
    table ipMs (k' + 1) (methodKey "Ip4Addr" "set") [obj o, .int x] c st =
      (.error (.exc "ArgumentError" ("invalid address: " ++ x.repr)), st) := by
  rw [table_call_error (m := { name := methodKey "Ip4Addr" "set", params := [selfKey, "addr"], body := Ip4Addr.Ip4Addr.«set».body })
    (e := .exc "ArgumentError" ("invalid address: " ++ x.repr))
    (st2 := { st with env := [(selfKey, obj o), ("addr", .int x)] }) (by with_unfolding_all rfl) rfl ?_]
  · rfl
  show denote _ Ip4Addr.Ip4Addr.«set».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«set_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«set», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  rcases hx with hx | hx
  · simp [rubym, orM_run, lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), Value.truthy, hx,
      show ("addr" = selfKey) = False by simp [selfKey], liftE, bindO_ok, raiseCM_str]
  · simp [rubym, orM_run, lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), Value.truthy, hx, show ¬ x < 0 by simp -implicitDefEqProofs only [in4] at hx; omega,
      show ("addr" = selfKey) = False by simp [selfKey], liftE, bindO_ok, raiseCM_str,
      constM_run (st := { st with env := [(selfKey, obj o), ("addr", .int x)] }) hK]


/-- ホストのアドレスのフィールド（マスクは IN4MASK）。 -/
def hostFields (x : Int) : List (String × Value) := [("@mask_addr", .int in4), ("@addr", .int x)]

/-- **`ip4(n)` の仕様**（0 ≤ n ≤ IN4MASK。もとの `IPAddr.new(n, Socket::AF_INET)`）: `@addr = n`・`@mask_addr = IN4MASK` の
オブジェクトをヒープの末尾に置いて返す。 -/
theorem ip4_call (k' : Nat) (x : Int) (c : Ctx) (st : St) (hK : HasMask st.heap) (hx0 : 0 ≤ x) (hx1 : x ≤ in4) :
    table ipMs (k' + 2) "ip4" [.int x] c st =
      (.ok (obj st.heap.length), { st with heap := st.heap ++ [.fields (hostFields x)] }) := by
  rw [table_call (m := Ip4Addr.«ip4») (st2 := { st with env := [("addr", .int x)], heap := st.heap ++ [.fields (hostFields x)] })
    (by with_unfolding_all rfl) rfl ?_]
  rw [Ip4Addr.Code.«ip4_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.«ip4», RubyM.bind_run, show Ip4Addr.«ip4».params = ["addr"] from rfl, List.zip_cons_cons, List.zip_nil_left]
  have hK' := hasMask_append hK [.fields [("@mask_addr", .int in4), ("@addr", .int 0)]]
  have hl := set_call k' st.heap.length [("@mask_addr", .int in4), ("@addr", .int 0)] x c
    { st with env := [("addr", .int x)], heap := st.heap ++ [.fields [("@mask_addr", .int in4), ("@addr", .int 0)]] } hK' hx0 hx1 (by simp)
  simp [lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), bindO_ok, constM_run (st := { st with env := [("addr", .int x)] }) hK,
    new_call, var_run, show Env.lookup [("addr", .int x)] "addr" = .int x by simp [Env.lookup, List.lookup],
    dispatch_obj_ip _ _ "set" _ (by simp)] at hl ⊢
  rw [hl]
  simp [hostFields, Env.set, Env.put]

/-- 範囲の外の n の `ip4(n)` は ArgumentError「invalid address: n」。 -/
theorem ip4_invalid (k' : Nat) (x : Int) (c : Ctx) (st : St) (hK : HasMask st.heap) (hx : x < 0 ∨ in4 < x) :
    ∃ st', table ipMs (k' + 2) "ip4" [.int x] c st = (.error (.exc "ArgumentError" ("invalid address: " ++ x.repr)), st') := by
  rw [table_call_error (m := Ip4Addr.«ip4») (e := .exc "ArgumentError" ("invalid address: " ++ x.repr))
    (st2 := { st with env := [("addr", .int x)], heap := st.heap ++ [.fields [("@mask_addr", .int in4), ("@addr", .int 0)]] })
    (by with_unfolding_all rfl) rfl ?_]
  · exact ⟨_, rfl⟩
  rw [Ip4Addr.Code.«ip4_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.«ip4», RubyM.bind_run, show Ip4Addr.«ip4».params = ["addr"] from rfl, List.zip_cons_cons, List.zip_nil_left]
  have hK' := hasMask_append hK [.fields [("@mask_addr", .int in4), ("@addr", .int 0)]]
  have hl := set_invalid k' st.heap.length x c
    { st with env := [("addr", .int x)], heap := st.heap ++ [.fields [("@mask_addr", .int in4), ("@addr", .int 0)]] } hK' hx
  simp [lit_run (fits_small (show (0:Int) ≤ 0 by omega) (by omega)), bindO_ok, constM_run (st := { st with env := [("addr", .int x)] }) hK,
    new_call, var_run, show Env.lookup [("addr", .int x)] "addr" = .int x by simp [Env.lookup, List.lookup],
    dispatch_obj_ip _ _ "set" _ (by simp)] at hl ⊢
  rw [hl]


theorem pow_succ_sub_one_div (m : Nat) : ((2 : Int) ^ (m + 1) - 1) / 2 ^ 1 = 2 ^ m - 1 := by
  have h : (2 : Int) ^ (m + 1) = 2 * 2 ^ m := by rw [Int.pow_succ, Int.mul_comm]
  have hp : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  rw [h]; simp -implicitDefEqProofs only [Int.pow_one]; omega

/-- `prefix` の while の不変条件: j 回まわった後、n = 2^(k-j) - 1、i = 32 - j。 -/
def PreInv (S0 : St) (k : Nat) (fin : Nat → Prop) (s : St) : Prop :=
  ∃ (E : Env) (j : Nat), s = { S0 with env := E } ∧ E.lookup "n" = .int (2 ^ (k - j) - 1) ∧
    E.lookup "i" = .int (32 - (j : Int)) ∧ j ≤ k ∧ fin j

theorem prefix_loop (call : Callee) (k : Nat) (hk : k ≤ 32) (c : Ctx) (S0 : St) (E0 : Env)
    (h0 : PreInv S0 k (fun _ => True) { S0 with env := E0 }) (hfuel : k < c.fuel) :
    ∃ s1, whileM (do dispatch call (← var "n") "positive?" []) (do
        let _ ← assign "n" (← dispatch call (← var "n") ">>" [← lit 1])
        assign "i" (← binop .sub (← var "i") (← lit 1))) c { S0 with env := E0 } = (.ok .nil, s1) ∧
      PreInv S0 k (· = k) s1 := by
  have h1f : Fits c.mode 1 := fits_small (by omega) (by omega)
  generalize hW : whileM _ _ c _ = W
  have hres := whileM_inv_eq hW (PreInv S0 k (fun _ => True)) (PreInv S0 k (· = k))
    (fun s => match s.env.lookup "i" with | .int v => (v - (32 - (k : Int))).toNat | _ => 0) ?step h0 ?fuel
  · exact hres
  case fuel =>
    obtain ⟨E, j, he, hn, hi, hj, -⟩ := h0
    rw [he]; simp -implicitDefEqProofs only [hi]; omega
  case step =>
    rintro s ⟨E, j, rfl, hn, hi, hj, -⟩
    refine ⟨.bool (decide (0 < (2 : Int) ^ (k - j) - 1)), { S0 with env := E }, ?_, ?_, ?_⟩
    · simp [rubym, hn, dispatch_int, liftE]
    · intro ht
      simp -implicitDefEqProofs only [truthy_bool, decide_eq_true_eq] at ht
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · rw [show k - j = 0 by omega] at ht; simp at ht
      have hfi : Fits c.mode (32 - (j : Int) - 1) := fits_small (by omega) (by omega)
      have hsh := pow_succ_sub_one_div (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega] at hsh
      refine ⟨.int (32 - ((j + 1 : Nat) : Int)), { S0 with env := (E.set "n" (.int (2 ^ (k - (j + 1)) - 1))).set "i" (.int (32 - ((j + 1 : Nat) : Int))) },
        ?_, ⟨_, j + 1, rfl, ?_, ?_, by omega, trivial⟩, ?_⟩
      · have hs1 : evalSend c.mode (.int (2 ^ (k - j) - 1)) ">>" [.int 1] = .ok (.int (2 ^ (k - (j + 1)) - 1)) := by
          have := evalSend_int_shr (m := c.mode) (2 ^ (k - j) - 1) 1
          rw [hsh] at this; exact this
        have hsub : evalBinOp c.mode .sub (.int (32 - (j : Int))) (.int 1) = .ok (.int (32 - ((j + 1 : Nat) : Int))) := by
          rw [evalBinOp_sub hfi]; congr 2; omega
        simp [rubym, hn, dispatch_int, liftE, lit_run h1f, hs1, Env.lookup_set_of_ne _ _ (show "i" ≠ "n" by decide), hi, hsub]
      · rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
      · rw [Env.lookup_set_self]
      · simp -implicitDefEqProofs only [Env.lookup_set_self, hi]; omega
    · intro hf
      simp -implicitDefEqProofs only [truthy_bool, decide_eq_false_iff_not] at hf
      refine ⟨E, j, rfl, hn, hi, hj, ?_⟩
      rcases Nat.lt_or_ge j k with h | h
      · exfalso; apply hf
        have : (1 : Int) < 2 ^ (k - j) := by
          have := Nat.one_lt_two_pow (n := k - j) (by omega); exact_mod_cast this
        omega
      · omega


/-- **`x.prefix` の仕様**: マスクが上の 32 - k 桁が 1 の `maskK k` なら、32 - k を返す（状態は変えない。while の回る回数 k が
上限 `c.fuel` より小さいとき）。 -/
theorem prefix_call (k' o : Nat) (fs : List (String × Value)) (k : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap) (hk : k ≤ 32)
    (hf : fieldsGet st.heap o = some fs) (hm : Env.lookup fs "@mask_addr" = .int (maskK k)) (hfuel : k < c.fuel) :
    table ipMs (k' + 1) (methodKey "Ip4Addr" "prefix") [obj o] c st = (.ok (.int (32 - (k : Int))), st) := by
  have hr : curRef [(selfKey, obj o)] = some o := self_env o [] rfl
  have h32 : Fits c.mode 32 := fits_small (by omega) (by omega)
  let S0 : St := { st with env := [(selfKey, obj o)] }
  let E0 : Env := Env.set (Env.set [(selfKey, obj o)] "n" (.int (2 ^ k - 1))) "i" (.int 32)
  obtain ⟨s1, hW, E1, j, he, hn, hi, hj, rfl⟩ := prefix_loop (table ipMs k') k hk c S0 E0
    ⟨E0, 0, rfl, by simp [E0, Env.lookup_set_of_ne _ _ (show "n" ≠ "i" by decide), Env.lookup_set_self],
      by simp [E0, Env.lookup_set_self], by omega, trivial⟩ hfuel
  refine table_call_pure (m := { name := methodKey "Ip4Addr" "prefix", params := [selfKey], body := Ip4Addr.Ip4Addr.«prefix».body })
    s1 (by with_unfolding_all rfl) rfl ?_ (by rw [he]) (by rw [he])
  show denote _ Ip4Addr.Ip4Addr.«prefix».body _ _ = _
  rw [Ip4Addr.Code.Ip4Addr.«prefix_eq»]
  simp -implicitDefEqProofs only [Ip4Addr.Code.Ip4Addr.«prefix», RubyM.bind_run, List.zip_cons_cons, List.zip_nil_left]
  simp [constM_run (st := { st with env := [(selfKey, obj o)] }) hK, ivar, ivarO_ref (st := { st with env := [(selfKey, obj o)] }) hr hf, hm, dispatch_int, rubym, liftE, in4_xor_mask _ hk, lit_run h32, bindO_ok]
  rw [hW, bindO_ok, he]
  simp [hi]


theorem fieldsGet_app3 (h : Heap) (f1 f2 f3 : List (String × Value)) :
    fieldsGet (h ++ [.fields f1, .fields f2, .fields f3]) h.length = some f1 ∧
    fieldsGet (h ++ [.fields f1, .fields f2, .fields f3]) (h.length + 1) = some f2 ∧
    fieldsGet (h ++ [.fields f1, .fields f2, .fields f3]) (h.length + 2) = some f3 := by
  simp [fieldsGet]

/-- **ネットワークとホストの組み合わせ**: 式 `ip4(a).mask(p).include?(ip4(x))`（0 ≤ a, x < 2^32、0 ≤ p ≤ 32）は、
x と a の上の p 桁（`x >> (32 - p)` と `a >> (32 - p)`）が等しいかを返す。ヒープの末尾に、ホスト a・ネットワーク・ホスト x の
3つのオブジェクトを置く。 -/
theorem ip4_mask_include (k' : Nat) (a x : Int) (p : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap)
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 32) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hp : p ≤ 32) :
    denote (table ipMs (k' + 3)) (.send (.send (.call "ip4" [.int a]) "mask" [.int p]) "include?" [.call "ip4" [.int x]]) c st =
      (.ok (.bool (decide (x / 2 ^ (32 - p) = a / 2 ^ (32 - p)))),
        { st with heap := st.heap ++ [.fields (hostFields a), .fields (netFields a (32 - p)), .fields (hostFields x)] }) := by
  have hla : evalLit c.mode a = .ok (.int a) := evalLit_of_fits (fits_small ha0 (by omega))
  have hlx : evalLit c.mode x = .ok (.int x) := evalLit_of_fits (fits_small hx0 (by omega))
  have hlp : evalLit c.mode (p : Int) = .ok (.int p) := evalLit_of_fits (fits_small (by omega) (by omega))
  have h1 := ip4_call (k' + 1) a c st hK ha0 (by simp -implicitDefEqProofs only [in4]; omega)
  have hK1 := hasMask_append hK [.fields (hostFields a)]
  have h2 := mask_call (k' + 1) st.heap.length (hostFields a) a (.int in4) p c { st with heap := st.heap ++ [.fields (hostFields a)] } hK1
    ha0 ha1 hp (by simp) (by simp [hostFields, Env.lookup, List.lookup]) (by simp [hostFields, Env.lookup, List.lookup])
  have hK2 := hasMask_append hK1 [.fields (netFields a (32 - p))]
  have h3 := ip4_call (k' + 1) x c { st with heap := st.heap ++ [.fields (hostFields a)] ++ [.fields (netFields a (32 - p))] } hK2 hx0 (by simp -implicitDefEqProofs only [in4]; omega)
  obtain ⟨g1, g2, g3⟩ := fieldsGet_app3 st.heap (hostFields a) (netFields a (32 - p)) (hostFields x)
  have hK3 := hasMask_append hK [.fields (hostFields a), .fields (netFields a (32 - p)), .fields (hostFields x)]
  have h4 := include_host_shift (k' + 1) (st.heap.length + 1) (st.heap.length + 2) (netFields a (32 - p)) (hostFields x) a x (32 - p) c
    { st with heap := st.heap ++ [.fields (hostFields a), .fields (netFields a (32 - p)), .fields (hostFields x)] } hK3 ha0 ha1 hx0 hx1 (by omega)
    g2 (by simp [netFields, Env.lookup, List.lookup]) (by simp [netFields, Env.lookup, List.lookup])
    g3 (by simp [hostFields, Env.lookup, List.lookup]) (by simp [hostFields, Env.lookup, List.lookup])
  simp -implicitDefEqProofs only [denote_send, denote_call, denoteArgs_cons, denoteArgs_nil, denote_int, hla, hlx, hlp, liftE, bindO_ok, h1]
  have hd : ∀ (o : Nat) (f : String) (vs : List Value) (s : St), (f = "initialize") = False → (f = allocName) = False →
      dispatchO c.mode (fun g ws s => table ipMs (k' + 3) g ws c s) (obj o) f vs s = table ipMs (k' + 3) (methodKey "Ip4Addr" f) (obj o :: vs) c s :=
    fun o f vs s hf ha => dispatch_obj_ip (st := s) (c := c) _ o f vs hf ha
  rw [hd _ "mask" _ _ (by simp) (by simp [allocName])]
  simp -implicitDefEqProofs only [List.append_assoc, List.cons_append, List.nil_append] at h3 h4
  simp -implicitDefEqProofs only [h2, bindO_ok, h3, List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil]
  rw [hd _ "include?" _ _ (by simp) (by simp [allocName])]
  rw [show st.heap.length + (0 + 1) = st.heap.length + 1 by omega, show st.heap.length + 1 + (0 + 1) = st.heap.length + 2 by omega, h4]


/-- **`mask(p)` の結果の `prefix` は p に戻る**（`mask_call` が作るオブジェクトのフィールド）。 -/
theorem prefix_of_mask (k' o : Nat) (a : Int) (p : Nat) (c : Ctx) (st : St) (hK : HasMask st.heap) (hp : p ≤ 32)
    (hf : fieldsGet st.heap o = some (netFields a (32 - p))) (hfuel : 32 - p < c.fuel) :
    table ipMs (k' + 1) (methodKey "Ip4Addr" "prefix") [obj o] c st = (.ok (.int p), st) := by
  rw [prefix_call k' o _ (32 - p) c st hK (by omega) hf (by simp [netFields, Env.lookup, List.lookup]) hfuel]
  congr 3; omega


end SpinelSem.Specs.Ip4Addr
