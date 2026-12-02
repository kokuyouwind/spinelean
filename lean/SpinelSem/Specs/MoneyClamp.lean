import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MoneyClamp
import SpinelSem.ComparableLemmas
import SpinelSem.SymConstLemmas
import SpinelSem.StructLemmas

/-!
# tests/programs/money_clamp.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MoneyClamp.Code.<メソッド名>`）と、
それが評価器と一致すること（`MoneyClamp.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MoneyClamp.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MoneyClamp

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/money_clamp.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MoneyClamp.program =
      { stdout := "300\n500\nfalse\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### BalasRuby 段階43: モジュールの関数と include Comparable

docs/decisions/2026-12-02-module-comparable.md。`Units.cents` はモジュールの関数で、メソッド表では `Units.cents` の名前で引く。
定数 `CENTS` はモジュールの中では `Units::CENTS` を読む。`Money` は `include Comparable` で、`<=>` だけを書き、
`clamp`・`between?`・`<` などは意味論が写した Comparable のメソッド（CRuby の compar.c と同じ手順）を使う。

- `cents_call`: `Units.cents(yen)` は `yen * 100`（`Units::CENTS` が 100 のとき）
- `cmp_call`: `m <=> o` は、2つの Money の `@cents` を Integer の `<=>` で比べた -1・0・1
- `clamp_call`: `m.clamp(lo, hi)` は、lo の金額が hi より大きければ ArgumentError、そうでなければ m の金額が lo より小さいなら lo、
  hi より大きいなら hi、どちらでもなければ m そのもの（新しいオブジェクトを作らない）
- `between_call`: `m.between?(lo, hi)` は、lo ≤ m ≤ hi（金額で）のときだけ true

前提: Spinel モードでは `yen * 100` が int64 に収まる（比べるだけのメソッドには前提はいらない）。
-/

/-- `Units` と `Money` を定義した後のメソッド表。 -/
abbrev methods : Methods :=
  MoneyClamp.«Money».methodsIn (MoneyClamp.«Units».methodsIn []) ++ MoneyClamp.«Units».methodsIn []

/-- **`Units.cents(yen)` の仕様**（モジュールの関数）: `yen * 100` を返す（状態は変えない）。 -/
theorem cents_call (y : Int) (k : Nat) (c : Ctx) (st : St) (hK : constGet st.heap "Units::CENTS" = some (.int 100))
    (hm : Fits c.mode (y * 100)) :
    table methods (k + 1) "Units.cents" [.int y] c st = (.ok (.int (y * 100)), st) := by
  have hf : methods.find? "Units.cents" = some { MoneyClamp.Units.«self.cents» with name := "Units.cents" } := by
    with_unfolding_all rfl
  refine table_call_pure { st with env := [("yen", .int y)] } hf rfl ?_ rfl rfl
  show denote (table methods k) MoneyClamp.Units.«self.cents».body c { st with env := [("yen", .int y)] } = _
  rw [MoneyClamp.Code.Units.«self.cents_eq»]
  simp only [MoneyClamp.Code.Units.«self.cents», RubyM.bind_run, var_run, bindO_ok, constM_run (st := { st with env := [("yen", .int y)] }) hK,
    liftE_ok]
  rw [show Env.lookup [("yen", Value.int y)] "yen" = .int y from rfl, binop_int, evalBinOp_mul hm, liftE_ok]

theorem reader_cents {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Money" "cents") [.ref "Money" a] c st = (.ok (Env.lookup fs "@cents"), st) :=
  struct_reader_call (x := "cents") (by with_unfolding_all rfl) hg

/-- **`m <=> o` の仕様**: 2つの Money の金額 `@cents` を Integer の `<=>` で比べる（状態は変えない）。 -/
theorem cmp_call (a b : Nat) (fs gs : List (String × Value)) (x y : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hb : fieldsGet st.heap b = some gs)
    (hx : Env.lookup fs "@cents" = .int x) (hy : Env.lookup gs "@cents" = .int y) :
    table methods (k + 2) (methodKey "Money" "<=>") [.ref "Money" a, .ref "Money" b] c st = (.ok (.int (cmpI x y)), st) := by
  have hf : methods.find? (methodKey "Money" "<=>") = some (ClassMember.toMethod "Money" (.defn MoneyClamp.Money.«<=>»)) := by
    with_unfolding_all rfl
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Money" a), ("other", .ref "Money" b)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hSe : S.env = [(selfKey, .ref "Money" a), ("other", .ref "Money" b)] := by rw [hS]
  refine table_call_pure S hf rfl ?_ (by rw [hS]) hSh rfl
  have hS0 : ({ st with env := (List.zip (ClassMember.toMethod "Money" (.defn MoneyClamp.Money.«<=>»)).params
      [.ref "Money" a, .ref "Money" b]) } : St) = S := by rw [hS]; rfl
  rw [hS0]
  show denote (table methods (k + 1)) MoneyClamp.Money.«<=>».body c S = _
  rw [MoneyClamp.Code.Money.«<=>_eq»]
  have hr : curRef S.env = some a := by rw [hSe]; simp [curRef, List.lookup, ctorKey, selfKey]
  have hi : ivar "@cents" c S = (.ok (.int x), S) := by
    show ivarO S "@cents" = _; rw [ivarO_ref hr (hSh ▸ ha), hx]
  have ho : var "other" c S = (.ok (.ref "Money" b), S) := by rw [var_run, hSe]; rfl
  simp only [MoneyClamp.Code.Money.«<=>», RubyM.bind_run, hi, ho, bindO_ok,
    dispatch_ref (cls := "Money") (f := "cents") _ _ (by simp) (by simp) (by simp),
    reader_cents (hSh ▸ hb), hy, dispatch_cmp _ (.int x) (.int y) rfl, spaceship_int, liftE_ok]

/-- **`m.clamp(lo, hi)` の仕様**（Comparable#clamp）: lo の金額が hi より大きければ ArgumentError。そうでなければ、
m の金額が lo と同じなら m、lo より小さいなら lo、hi より大きいなら hi、どれでもなければ m（状態は変えない）。 -/
theorem clamp_call (a b d : Nat) (fs gs hs : List (String × Value)) (x lo hi : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hb : fieldsGet st.heap b = some gs) (hd : fieldsGet st.heap d = some hs)
    (hx : Env.lookup fs "@cents" = .int x) (hl : Env.lookup gs "@cents" = .int lo) (hh : Env.lookup hs "@cents" = .int hi) :
    table methods (k + 3) (methodKey "Money" "clamp") [.ref "Money" a, .ref "Money" b, .ref "Money" d] c st =
      if hi < lo then (.error (.exc "ArgumentError" "min argument must be less than or equal to max argument"), st)
      else (.ok (if x = lo then .ref "Money" a else if x < lo then .ref "Money" b else if hi < x then .ref "Money" d
        else .ref "Money" a), st) := by
  rw [SpinelSem.clamp_call (r1 := cmpI lo hi) (r2 := cmpI x lo) (r3 := cmpI x hi) (by with_unfolding_all rfl) (by decide)
    (by simp) (by simp) (by simp)
    (fun st' h _ => cmp_call b d gs hs lo hi k c st' (h ▸ hb) (h ▸ hd) hl hh)
    (fun st' h _ => cmp_call a b fs gs x lo k c st' (h ▸ ha) (h ▸ hb) hx hl)
    (fun st' h _ => cmp_call a d fs hs x hi k c st' (h ▸ ha) (h ▸ hd) hx hh)]
  simp only [cmpI_pos, cmpI_zero, cmpI_neg]

/-- **`m.between?(lo, hi)` の仕様**（Comparable#between?）: 金額が lo 以上 hi 以下のときだけ true（状態は変えない）。 -/
theorem between_call (a b d : Nat) (fs gs hs : List (String × Value)) (x lo hi : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hb : fieldsGet st.heap b = some gs) (hd : fieldsGet st.heap d = some hs)
    (hx : Env.lookup fs "@cents" = .int x) (hl : Env.lookup gs "@cents" = .int lo) (hh : Env.lookup hs "@cents" = .int hi) :
    table methods (k + 3) (methodKey "Money" "between?") [.ref "Money" a, .ref "Money" b, .ref "Money" d] c st =
      (.ok (.bool (decide (lo ≤ x ∧ x ≤ hi))), st) := by
  rw [SpinelSem.between_call (r2 := cmpI x lo) (r3 := cmpI x hi) (by with_unfolding_all rfl) (by decide)
    (by simp) (by simp) (by simp)
    (fun st' h _ => cmp_call a b fs gs x lo k c st' (h ▸ ha) (h ▸ hb) hx hl)
    (fun st' h _ => cmp_call a d fs hs x hi k c st' (h ▸ ha) (h ▸ hd) hx hh)]
  congr 3
  unfold cmpI; by_cases h1 : x < lo <;> by_cases h2 : x = lo <;> by_cases h3 : x < hi <;> by_cases h4 : x = hi <;>
    simp [h1, h2, h3, h4] <;> omega

end SpinelSem.Specs.MoneyClamp
