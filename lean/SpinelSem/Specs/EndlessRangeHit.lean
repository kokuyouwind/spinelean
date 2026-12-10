import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessRangeHit
import SpinelSem.EndlessFuelLemmas

/-!
# tests/programs/endless_range_hit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessRangeHit.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessRangeHit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessRangeHit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessRangeHit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_range_hit.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessRangeHit.program =
      { stdout := "5\n1\n101\n5\n1\n4\n5\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
3つのメソッドは同じ形のブロック `{ |y| c += 1; break if y == m }` を終わりのない Range の繰り返しに渡す。ブロックの1回は
`c` を1つ進め、渡った値が `m` なら `break` する（`hit_blk`）。当たる値があれば、そこまでの回数を返し（`*_call`）、
当たらなければ、どの繰り返しの上限でもその上限で尽きる（`*_outOfFuel`。上限によらないので、意味論でも終わらない）。
-/

/-- 共通のブロックの本体 `c += 1; break if y == m`（`Code` の do ブロックと同じ形）。 -/
def hitBody (y : String) : RubyM Value := do
  let _ ← assign "c" (← binop .add (← var "c") (← lit 1))
  if (← binop .eq (← var y) (← var "m")).truthy then
    breakM .nil
  else
    pure .nil

/-- **共通のブロックの1回**: 環境が `("c", j) :: R`（`R` は `c` と `y` を持たず、`m` が Integer の `m`）のとき、値 `v` を受けると
`c` を `j + 1` にして、`v = m` なら `break nil`、ほかは `nil` を返す。環境のほかは変えない。 -/
theorem hit_blk (y : String) (R : Env) (m v : Int) (j : Nat) (c : Ctx) (s : St) (hj : j < 2 ^ 62) (hyc : y ≠ "c")
    (hRc : R.filter (·.1 != "c") = R) (hRy : R.filter (·.1 != y) = R) (hRly : List.lookup y R = none)
    (hRm : Env.lookup R "m" = .int m) (hmy : "m" ≠ y) (he : s.env = ("c", .int j) :: R) :
    (blockM [y] [y] (hitBody y)).run [.int v] c s =
      ((if v = m then .error (.brk .nil) else .ok .nil), { s with env := ("c", .int (j + 1)) :: R }) := by
  obtain ⟨env0, out0, heap0, fr0⟩ := s
  simp only at he
  subst he
  have hc1 : Fits c.mode ((j : Int) + 1) := fits_of_or (.inr ⟨by omega, by omega⟩)
  have hcy : ("c" == y) = false := by simp [Ne.symm hyc]
  have hcy' : ("c" != y) = true := by simp [Ne.symm hyc]
  have hyc2 : (y == "c") = false := by simp [hyc]
  have hmy2 : ("m" == y) = false := by simp [hmy]
  have hmc2 : ("m" == "c") = false := by decide
  have hRlm : List.lookup "m" R = some (.int m) := by
    unfold Env.lookup at hRm; split at hRm <;> simp_all
  simp only [Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
    bindParams, List.headD_cons, Env.set, List.filter_cons, hRy, hitBody, RubyM.bind_run, var_run,
    Env.lookup, List.lookup, hcy, hcy', beq_self_eq_true, bindO_ok, lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 1)]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hc1]
  simp only [liftE, bindO_ok, assign_run, Env.set, List.filter_cons, List.lookup, hyc2, hmy2, hmc2, hRlm,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, hRc, hyc,
    beq_self_eq_true]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_eq]
  by_cases hvm : v = m
  · subst hvm
    simp [liftE, Value.truthy, breakM, RubyM.throw, handleO, excO, restoreVars, hRly, hRy, List.lookup, hyc2, Ne.symm hyc]
  · simp [liftE, Value.truthy, hvm, handleO, excO, restoreVars, hRly, hRy, pure, RubyM.pure, List.lookup, hyc2, Ne.symm hyc]

/-!
### `count_to(a, m)` — `(a..).each`
-/

/-- **`count_to` の仕様（当たる）**: `a ≤ m` なら `count_to(a, m)` は `m - a + 1` を返し、状態を変えない。前提は、回数が繰り返しの
上限より小さいことと、上限が `2^62` より小さいこと（数える `c` が Spinel モードでもあふれない）。 -/
theorem count_to_call (ms : Methods) (hf : ms.find? "count_to" = some EndlessRangeHit.«count_to») (a m : Int) (k : Nat)
    (c : Ctx) (st : St) (ham : a ≤ m) (hfuel : m - a < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table ms (k + 1) "count_to" [.int a, .int m] c st = (.ok (.int (m - a + 1)), st) := by
  obtain ⟨N, hN⟩ : ∃ N : Nat, m - a = N := ⟨(m - a).toNat, by omega⟩
  let R : Env := [("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  refine table_call_pure' (m := EndlessRangeHit.«count_to») hf rfl ⟨S (N + 1), ?_, rfl, rfl⟩
  rw [EndlessRangeHit.Code.«count_to_eq»]
  simp only [EndlessRangeHit.Code.«count_to», RubyM.bind_run, var_run, List.zip,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«count_to».params [Value.int a, Value.int m]) "c" (.int 0) =
      ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«count_to»]
  simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl, rangeM_endless,
    bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .nil) (f := "each") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
  have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
      B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
    intro j s v hj hs
    subst hB hs
    exact hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
  obtain ⟨e, s', h, he, hs'⟩ := each_endless_stops (mode := c.mode) (blk := B) (a := a) (x := false) (bound := c.fuel)
    (st := S 0) N (fun i s => s = S i) (fun e s => e = .brk .nil ∧ s = S (N + 1))
    (fun i s hi hs => by
      by_cases hiN : i < N
      · left
        refine ⟨hiN, .nil, S (i + 1), ?_, rfl⟩
        rw [hblk i s (a + i) (by omega) hs]
        simp only [show ¬(a + (i : Int) = m) by omega, ↓reduceIte]
      · right
        have hiN' : i = N := by omega
        subst hiN'
        refine ⟨.brk .nil, S (i + 1), ?_, rfl, rfl⟩
        rw [hblk i s (a + i) (by omega) hs]
        simp only [show a + (i : Int) = m by omega, ↓reduceIte])
    (by omega) rfl
  subst he hs'
  rw [h]
  simp only [brkResult, bindO_ok]
  show (Except.ok (Value.int ((N + 1 : Nat) : Int)), S (N + 1)) = _
  rw [show ((N + 1 : Nat) : Int) = m - a + 1 by omega]

/-- **`count_to` は当たらなければ終わらない**: `m < a` なら、`count_to(a, m)` はどの繰り返しの上限（`c.fuel`）でもその上限で尽きる
（`.outOfFuel`）。上限によらずこうなるので、意味論でもこの呼び出しは終わらない。前提の `c.fuel < 2^62` は、数える `c` が
Spinel モードでもあふれない範囲。 -/
theorem count_to_outOfFuel (ms : Methods) (hf : ms.find? "count_to" = some EndlessRangeHit.«count_to») (a m : Int)
    (k : Nat) (c : Ctx) (st : St) (hma : m < a) (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "count_to" [.int a, .int m] c st = (.error .outOfFuel, st') := by
  let R : Env := [("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  have hb : ∃ S2, denote (table ms k) EndlessRangeHit.«count_to».body c
      { st with env := EndlessRangeHit.«count_to».params.zip [.int a, .int m] } = (.error .outOfFuel, S2) := by
    rw [EndlessRangeHit.Code.«count_to_eq»]
    simp only [EndlessRangeHit.Code.«count_to», RubyM.bind_run, var_run, List.zip,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«count_to».params [Value.int a, Value.int m]) "c" (.int 0) =
        ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«count_to»]
    simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl, rangeM_endless,
      bindO_ok]
    rw [sendBlock_frange (lo := .int a) (hi := .nil) (f := "each") (hb := rfl)]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
    have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
        B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
      intro j s v hj hs
      subst hB hs
      exact hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
    obtain ⟨s', h⟩ := each_endless_outOfFuel (mode := c.mode) (blk := B) (a := a) (x := false) (bound := c.fuel)
      (st := S 0) (fun i s => s = S i)
      (fun i hi s hs => ⟨.nil, S (i + 1), by
        rw [hblk i s (a + i) (by omega) hs]
        simp only [show ¬(a + (i : Int) = m) by omega, ↓reduceIte], rfl⟩) rfl
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error hf rfl hb⟩

/-!
### `count_down_to(b, m)` — `(..b).reverse_each`

`(..b).reverse_each` は `infStepO` で `b` から幅 `-1` の値を渡す。値が Fixnum の範囲を越えたら意味論の対象外なので、渡る値が
範囲に収まることを前提にする。
-/

/-- **`count_down_to` の仕様（当たる）**: `m ≤ b` なら `count_down_to(b, m)` は `b - m + 1` を返し、状態を変えない。前提は、
`b` と `m` が Fixnum の範囲にあること、回数が繰り返しの上限より小さいこと、上限が `2^62` より小さいこと。 -/
theorem count_down_to_call (ms : Methods) (hf : ms.find? "count_down_to" = some EndlessRangeHit.«count_down_to»)
    (b m : Int) (k : Nat) (c : Ctx) (st : St) (hmb : m ≤ b) (hb62 : b < 2 ^ 62) (hm62 : -(2 ^ 62) ≤ m)
    (hfuel : b - m < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table ms (k + 1) "count_down_to" [.int b, .int m] c st = (.ok (.int (b - m + 1)), st) := by
  obtain ⟨N, hN⟩ : ∃ N : Nat, b - m = N := ⟨(b - m).toNat, by omega⟩
  let R : Env := [("b", .int b), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  refine table_call_pure' (m := EndlessRangeHit.«count_down_to») hf rfl ⟨S (N + 1), ?_, rfl, rfl⟩
  rw [EndlessRangeHit.Code.«count_down_to_eq»]
  simp only [EndlessRangeHit.Code.«count_down_to», RubyM.bind_run, var_run, List.zip,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«count_down_to».params [Value.int b, Value.int m]) "c"
      (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«count_down_to»]
  simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "b" = .int b from rfl, rangeM_beginless,
    bindO_ok]
  rw [sendBlock_frange (lo := .nil) (hi := .int b) (f := "reverse_each") (hb := rfl), blockSendO_beginless_reverse_each]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
  have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
      B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
    intro j s v hj hs
    subst hB hs
    exact hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
  obtain ⟨v, s', h, hv, hs'⟩ := infStepO_breaks (blk := B) (bound := c.fuel) (recv := .frange .nil (.int b) false)
    (a := b) (d := -1) (st := S 0) (fun i s => s = S i) (fun v s => v = .nil ∧ s = S (N + 1)) N (by decide)
    (by simp [fixnumOk]; omega) (by decide) (fun i hi => by simp [fixnumOk]; omega)
    (fun i s hi hs => by
      by_cases hiN : i < N
      · left
        refine ⟨hiN, .nil, S (i + 1), ?_, rfl⟩
        rw [hblk i s (b + i * -1) (by omega) hs]
        simp only [show ¬(b + (i : Int) * -1 = m) by omega, ↓reduceIte]
      · right
        have hiN' : i = N := by omega
        subst hiN'
        refine ⟨.nil, S (i + 1), ?_, rfl, rfl⟩
        rw [hblk i s (b + i * -1) (by omega) hs]
        simp only [show b + (i : Int) * -1 = m by omega, ↓reduceIte])
    (by omega) rfl
  subst hv hs'
  rw [h]
  simp only [bindO_ok]
  show (Except.ok (Value.int ((N + 1 : Nat) : Int)), S (N + 1)) = _
  rw [show ((N + 1 : Nat) : Int) = b - m + 1 by omega]

/-- **`count_down_to` は当たらなければ終わらない**: `b < m` なら、`count_down_to(b, m)` はどの繰り返しの上限（`c.fuel`）でもその
上限で尽きる（`.outOfFuel`）。前提は、`b` と `b - c.fuel` が Fixnum の範囲にあること（上限より前に渡る値はそのあいだ）と、
`c.fuel < 2^62`。 -/
theorem count_down_to_outOfFuel (ms : Methods) (hf : ms.find? "count_down_to" = some EndlessRangeHit.«count_down_to»)
    (b m : Int) (k : Nat) (c : Ctx) (st : St) (hbm : b < m) (hb62 : b < 2 ^ 62) (hlo : -(2 ^ 62) ≤ b - c.fuel)
    (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "count_down_to" [.int b, .int m] c st = (.error .outOfFuel, st') := by
  let R : Env := [("b", .int b), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  have hb : ∃ S2, denote (table ms k) EndlessRangeHit.«count_down_to».body c
      { st with env := EndlessRangeHit.«count_down_to».params.zip [.int b, .int m] } = (.error .outOfFuel, S2) := by
    rw [EndlessRangeHit.Code.«count_down_to_eq»]
    simp only [EndlessRangeHit.Code.«count_down_to», RubyM.bind_run, var_run, List.zip,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«count_down_to».params [Value.int b, Value.int m]) "c"
        (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«count_down_to»]
    simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "b" = .int b from rfl, rangeM_beginless,
      bindO_ok]
    rw [sendBlock_frange (lo := .nil) (hi := .int b) (f := "reverse_each") (hb := rfl), blockSendO_beginless_reverse_each]
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
    have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
        B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
      intro j s v hj hs
      subst hB hs
      exact hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
    obtain ⟨s', h⟩ := infStepO_outOfFuel (blk := B) (bound := c.fuel) (recv := .frange .nil (.int b) false)
      (a := b) (d := -1) (st := S 0) (fun i s => s = S i) (by decide) (by simp [fixnumOk]; omega) (by decide)
      (fun i hi => by simp [fixnumOk]; omega)
      (fun i hi s hs => ⟨.nil, S (i + 1), by
        rw [hblk i s (b + i * -1) (by omega) hs]
        simp only [show ¬(b + (i : Int) * -1 = m) by omega, ↓reduceIte], rfl⟩) rfl
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error hf rfl hb⟩

/-!
### `step_hits(a, d, m)` — `(a..).step(d)`

`(a..).step(d)` は `infStepO` で `a + i * d` を渡す。幅が 0 でなければ値はどれも違うので、`a + n * d = m` となる `n` があれば
`n + 1` 回目ではじめて当たる。渡る値は `a` と最後の値のあいだにあるので、両端が Fixnum なら途中も Fixnum（`fix_between`）。
-/

/-- `a` と `a + n * d` が Fixnum なら、そのあいだの `a + i * d`（`i ≤ n`）も Fixnum。 -/
theorem fix_between {a d : Int} {n i : Nat} (ha : fixnumOk a = true) (hn : fixnumOk (a + n * d) = true) (hi : i ≤ n) :
    fixnumOk (a + i * d) = true := by
  simp only [fixnumOk, Bool.and_eq_true, decide_eq_true_eq] at *
  have hin : (i : Int) ≤ n := by omega
  rcases Int.le_total 0 d with hd | hd
  · have h1 := Int.mul_le_mul_of_nonneg_right hin hd
    have h2 := Int.mul_nonneg (Int.natCast_nonneg i) hd
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_right hin hd
    have h2 : (i : Int) * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hd
    omega

/-- **`step_hits` の仕様（当たる）**: 幅 `d` が 0 でなく、`a + n * d = m` なら、`step_hits(a, d, m)` は `n + 1` を返し、状態を
変えない。前提は、`a`・`d`・`m` が Fixnum の範囲にあること、`n` が繰り返しの上限より小さいこと、上限が `2^62` より小さいこと。 -/
theorem step_hits_call (ms : Methods) (hf : ms.find? "step_hits" = some EndlessRangeHit.«step_hits»)
    (a d m : Int) (n k : Nat) (c : Ctx) (st : St) (hd : d ≠ 0) (hn : a + n * d = m)
    (hfa : fixnumOk a = true) (hfd : fixnumOk d = true) (hfm : fixnumOk m = true)
    (hfuel : n < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table ms (k + 1) "step_hits" [.int a, .int d, .int m] c st = (.ok (.int (n + 1)), st) := by
  let R : Env := [("a", .int a), ("d", .int d), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  refine table_call_pure' (m := EndlessRangeHit.«step_hits») hf rfl ⟨S (n + 1), ?_, rfl, rfl⟩
  rw [EndlessRangeHit.Code.«step_hits_eq»]
  simp only [EndlessRangeHit.Code.«step_hits», RubyM.bind_run, var_run, List.zip,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«step_hits».params [Value.int a, Value.int d, Value.int m]) "c"
      (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«step_hits»]
  simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
    show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "d" = .int d from rfl, rangeM_endless, bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .nil) (f := "step") (hb := rfl), blockSendO_endless_step]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
  have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
      B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
    intro j s v hj hs
    subst hB hs
    exact hit_blk "x" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
  have hne : ∀ i : Nat, i < n → a + i * d ≠ m := by
    intro i hi heq
    have : (i : Int) * d = n * d := by omega
    have := Int.eq_of_mul_eq_mul_right hd this
    omega
  obtain ⟨v, s', h, hv, hs'⟩ := infStepO_breaks (blk := B) (bound := c.fuel) (recv := .frange (.int a) .nil false)
    (a := a) (d := d) (st := S 0) (fun i s => s = S i) (fun v s => v = .nil ∧ s = S (n + 1)) n hd hfa hfd
    (fun i hi => fix_between hfa (by rw [hn]; exact hfm) hi)
    (fun i s hi hs => by
      by_cases hin : i < n
      · left
        refine ⟨hin, .nil, S (i + 1), ?_, rfl⟩
        rw [hblk i s (a + i * d) (by omega) hs]
        simp only [hne i hin, ↓reduceIte]
      · right
        have hin' : i = n := by omega
        subst hin'
        refine ⟨.nil, S (i + 1), ?_, rfl, rfl⟩
        rw [hblk i s (a + i * d) (by omega) hs]
        simp only [hn, ↓reduceIte])
    hfuel rfl
  subst hv hs'
  rw [h]
  simp only [bindO_ok]
  rfl

/-- **`step_hits` は当たらなければ終わらない**: 幅 `d` が 0 でなく、上限より前のどの `a + i * d` も `m` でなければ、
`step_hits(a, d, m)` はどの繰り返しの上限（`c.fuel`）でもその上限で尽きる（`.outOfFuel`）。前提は、`a`・`d` と
`a + c.fuel * d` が Fixnum の範囲にあること（あいだの値も収まる）と、`c.fuel < 2^62`。 -/
theorem step_hits_outOfFuel (ms : Methods) (hf : ms.find? "step_hits" = some EndlessRangeHit.«step_hits»)
    (a d m : Int) (k : Nat) (c : Ctx) (st : St) (hd : d ≠ 0) (hmiss : ∀ i : Nat, i < c.fuel → a + i * d ≠ m)
    (hfa : fixnumOk a = true) (hfd : fixnumOk d = true) (hfe : fixnumOk (a + c.fuel * d) = true)
    (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "step_hits" [.int a, .int d, .int m] c st = (.error .outOfFuel, st') := by
  let R : Env := [("a", .int a), ("d", .int d), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  have hb : ∃ S2, denote (table ms k) EndlessRangeHit.«step_hits».body c
      { st with env := EndlessRangeHit.«step_hits».params.zip [.int a, .int d, .int m] } = (.error .outOfFuel, S2) := by
    rw [EndlessRangeHit.Code.«step_hits_eq»]
    simp only [EndlessRangeHit.Code.«step_hits», RubyM.bind_run, var_run, List.zip,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hE0 : Env.set (List.zipWith Prod.mk EndlessRangeHit.«step_hits».params [Value.int a, Value.int d, Value.int m])
        "c" (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by simp [R, Env.set, EndlessRangeHit.«step_hits»]
    simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
      show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "d" = .int d from rfl, rangeM_endless, bindO_ok]
    rw [sendBlock_frange (lo := .int a) (hi := .nil) (f := "step") (hb := rfl), blockSendO_endless_step]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["x"] ["x"] _).run ws c s) = B
    have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
        B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
      intro j s v hj hs
      subst hB hs
      exact hit_blk "x" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl (by decide) rfl
    obtain ⟨s', h⟩ := infStepO_outOfFuel (blk := B) (bound := c.fuel) (recv := .frange (.int a) .nil false)
      (a := a) (d := d) (st := S 0) (fun i s => s = S i) hd hfa hfd
      (fun i hi => fix_between hfa hfe (Nat.le_of_lt hi))
      (fun i hi s hs => ⟨.nil, S (i + 1), by
        rw [hblk i s (a + i * d) (by omega) hs]
        simp only [hmiss i hi, ↓reduceIte], rfl⟩) rfl
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error hf rfl hb⟩

/-- **`step_hits` は `m` を通り過ぎた先からは終わらない**: 幅 `d` が正で `m < a` なら、値は `a` から増えるだけなので当たらず、
呼び出しはどの上限でも尽きる（`step_hits_outOfFuel` の系）。 -/
theorem step_hits_past_outOfFuel (ms : Methods) (hf : ms.find? "step_hits" = some EndlessRangeHit.«step_hits»)
    (a d m : Int) (k : Nat) (c : Ctx) (st : St) (hd : 0 < d) (hma : m < a)
    (hfa : fixnumOk a = true) (hfd : fixnumOk d = true) (hfe : fixnumOk (a + c.fuel * d) = true)
    (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "step_hits" [.int a, .int d, .int m] c st = (.error .outOfFuel, st') :=
  step_hits_outOfFuel ms hf a d m k c st (by omega) (fun i _ => by
    have := Int.mul_nonneg (Int.natCast_nonneg i) (Int.le_of_lt hd)
    omega) hfa hfd hfe hf62

end SpinelSem.Specs.EndlessRangeHit
