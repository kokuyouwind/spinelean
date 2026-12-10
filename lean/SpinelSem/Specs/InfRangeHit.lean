import SpinelSem.SpecSupport
import SpinelSem.FromRuby.InfRangeHit
import SpinelSem.InfRangeFuelLemmas
import SpinelSem.FloatEndlessStepLemmas
import SpinelSem.Specs.EndlessRangeHit

/-!
# tests/programs/inf_range_hit.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`InfRangeHit.Code.<メソッド名>`）と、
それが評価器と一致すること（`InfRangeHit.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/InfRangeHit.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.InfRangeHit

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/inf_range_hit.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel InfRangeHit.program =
      { stdout := "5\n1\n101\n4\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 200) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
2つのメソッドは `inf = 1.0 / 0` を作り、`(a..inf)`（端を含まない `(a...inf)` も）の `each` に、`EndlessRangeHit` と同じブロック
`{ |i| c += 1; break if i == m }` を渡す（`Specs.EndlessRangeHit.hit_blk`）。終わりが正の無限大なので、`each` は終わりのない
Range と同じく `a + i` を渡し続ける（`each_posInf_stops`・`each_posInf_outOfFuel`）。
-/

/-- `1.0 / 0` は正の無限大（`Float.Model.inf`）。 -/
theorem div_zero_inf (m : IntMode) :
    evalBinOp m .div (.float (floatLit 10 (-1))) (.int 0) = .ok (.float Float.Model.inf) := by
  cases m <;> rfl

theorem cmpIntFloat_inf (a : Int) : (cmpIntFloat a Float.Model.inf).isSome = true := by
  simp [cmpIntFloat, floatModel_unpack_inf]

/-!
### `count_to_inf(a, m)` — ``(a..inf).each``
-/

/-- **`count_to_inf` の仕様（当たる）**: `a ≤ m` なら `count_to_inf(a, m)` は `m - a + 1` を返し、状態を変えない。前提は、回数が繰り返しの
上限より小さいことと、上限が `2^62` より小さいこと（数える `c` が Spinel モードでもあふれない）。 -/
theorem count_to_inf_call (ms : Methods) (hf : ms.find? "count_to_inf" = some InfRangeHit.«count_to_inf») (a m : Int) (k : Nat)
    (c : Ctx) (st : St) (ham : a ≤ m) (hfuel : m - a < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table ms (k + 1) "count_to_inf" [.int a, .int m] c st = (.ok (.int (m - a + 1)), st) := by
  obtain ⟨N, hN⟩ : ∃ N : Nat, m - a = N := ⟨(m - a).toNat, by omega⟩
  let R : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  refine table_call_pure' (m := InfRangeHit.«count_to_inf») hf rfl ⟨S (N + 1), ?_, rfl, rfl⟩
  rw [InfRangeHit.Code.«count_to_inf_eq»]
  simp only [InfRangeHit.Code.«count_to_inf», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE0 : Env.set (Env.set (List.zipWith Prod.mk InfRangeHit.«count_to_inf».params [Value.int a, Value.int m]) "inf"
      (.float Float.Model.inf)) "c" (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by
    simp [R, Env.set, InfRangeHit.«count_to_inf»]
  simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
    show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "inf" = .float Float.Model.inf from rfl,
    rangeM_if false a _ (cmpIntFloat_inf a), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "each") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
  have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
      B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
    intro j s v hj hs
    subst hB hs
    exact Specs.EndlessRangeHit.hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl
      (by decide) rfl
  obtain ⟨e, s', h, he, hs'⟩ := each_posInf_stops (mode := c.mode) (blk := B) (a := a) (x := false) (bound := c.fuel)
    (st := S 0) floatModel_unpack_inf N (fun i s => s = S i) (fun e s => e = .brk .nil ∧ s = S (N + 1))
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

/-- **`count_to_inf` は当たらなければ終わらない**: `m < a` なら、`count_to_inf(a, m)` はどの繰り返しの上限（`c.fuel`）でもその上限で
尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でもこの呼び出しは終わらない。 -/
theorem count_to_inf_outOfFuel (ms : Methods) (hf : ms.find? "count_to_inf" = some InfRangeHit.«count_to_inf») (a m : Int)
    (k : Nat) (c : Ctx) (st : St) (hma : m < a) (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "count_to_inf" [.int a, .int m] c st = (.error .outOfFuel, st') := by
  let R : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  have hb : ∃ S2, denote (table ms k) InfRangeHit.«count_to_inf».body c
      { st with env := InfRangeHit.«count_to_inf».params.zip [.int a, .int m] } = (.error .outOfFuel, S2) := by
    rw [InfRangeHit.Code.«count_to_inf_eq»]
    simp only [InfRangeHit.Code.«count_to_inf», RubyM.bind_run, var_run, List.zip, floatLitM_run,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_inf]
    simp only [liftE, bindO_ok]
    have hE0 : Env.set (Env.set (List.zipWith Prod.mk InfRangeHit.«count_to_inf».params [Value.int a, Value.int m]) "inf"
        (.float Float.Model.inf)) "c" (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by
      simp [R, Env.set, InfRangeHit.«count_to_inf»]
    simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
      show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "inf" = .float Float.Model.inf from rfl,
      rangeM_if false a _ (cmpIntFloat_inf a), bindO_ok]
    rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "each") (hb := rfl)]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
    have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
        B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
      intro j s v hj hs
      subst hB hs
      exact Specs.EndlessRangeHit.hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R])
        rfl (by decide) rfl
    obtain ⟨s', h⟩ := each_posInf_outOfFuel (mode := c.mode) (blk := B) (a := a) (x := false) (bound := c.fuel)
      (st := S 0) floatModel_unpack_inf (fun i s => s = S i)
      (fun i hi s hs => ⟨.nil, S (i + 1), by
        rw [hblk i s (a + i) (by omega) hs]
        simp only [show ¬(a + (i : Int) = m) by omega, ↓reduceIte], rfl⟩) rfl
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error hf rfl hb⟩

/-!
### `count_to_inf_excl(a, m)` — ``(a...inf).each`（端を含まない）`
-/

/-- **`count_to_inf_excl` の仕様（当たる）**: `a ≤ m` なら `count_to_inf_excl(a, m)` は `m - a + 1` を返し、状態を変えない。前提は、回数が繰り返しの
上限より小さいことと、上限が `2^62` より小さいこと（数える `c` が Spinel モードでもあふれない）。 -/
theorem count_to_inf_excl_call (ms : Methods) (hf : ms.find? "count_to_inf_excl" = some InfRangeHit.«count_to_inf_excl») (a m : Int) (k : Nat)
    (c : Ctx) (st : St) (ham : a ≤ m) (hfuel : m - a < c.fuel) (hf62 : c.fuel < 2 ^ 62) :
    table ms (k + 1) "count_to_inf_excl" [.int a, .int m] c st = (.ok (.int (m - a + 1)), st) := by
  obtain ⟨N, hN⟩ : ∃ N : Nat, m - a = N := ⟨(m - a).toNat, by omega⟩
  let R : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  refine table_call_pure' (m := InfRangeHit.«count_to_inf_excl») hf rfl ⟨S (N + 1), ?_, rfl, rfl⟩
  rw [InfRangeHit.Code.«count_to_inf_excl_eq»]
  simp only [InfRangeHit.Code.«count_to_inf_excl», RubyM.bind_run, var_run, List.zip, floatLitM_run,
    lit_run (fits_zero' c.mode), bindO_ok, assign_run]
  rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_inf]
  simp only [liftE, bindO_ok]
  have hE0 : Env.set (Env.set (List.zipWith Prod.mk InfRangeHit.«count_to_inf_excl».params [Value.int a, Value.int m]) "inf"
      (.float Float.Model.inf)) "c" (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by
    simp [R, Env.set, InfRangeHit.«count_to_inf_excl»]
  simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
    show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "inf" = .float Float.Model.inf from rfl,
    rangeM_if true a _ (cmpIntFloat_inf a), bindO_ok]
  rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "each") (hb := rfl)]
  generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
  have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
      B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
    intro j s v hj hs
    subst hB hs
    exact Specs.EndlessRangeHit.hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R]) rfl
      (by decide) rfl
  obtain ⟨e, s', h, he, hs'⟩ := each_posInf_stops (mode := c.mode) (blk := B) (a := a) (x := true) (bound := c.fuel)
    (st := S 0) floatModel_unpack_inf N (fun i s => s = S i) (fun e s => e = .brk .nil ∧ s = S (N + 1))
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

/-- **`count_to_inf_excl` は当たらなければ終わらない**: `m < a` なら、`count_to_inf_excl(a, m)` はどの繰り返しの上限（`c.fuel`）でもその上限で
尽きる（`.outOfFuel`）。上限によらずこうなるので、意味論でもこの呼び出しは終わらない。 -/
theorem count_to_inf_excl_outOfFuel (ms : Methods) (hf : ms.find? "count_to_inf_excl" = some InfRangeHit.«count_to_inf_excl») (a m : Int)
    (k : Nat) (c : Ctx) (st : St) (hma : m < a) (hf62 : c.fuel < 2 ^ 62) :
    ∃ st', table ms (k + 1) "count_to_inf_excl" [.int a, .int m] c st = (.error .outOfFuel, st') := by
  let R : Env := [("inf", .float Float.Model.inf), ("a", .int a), ("m", .int m)]
  let S : Nat → St := fun j => { st with env := ("c", .int j) :: R }
  have hb : ∃ S2, denote (table ms k) InfRangeHit.«count_to_inf_excl».body c
      { st with env := InfRangeHit.«count_to_inf_excl».params.zip [.int a, .int m] } = (.error .outOfFuel, S2) := by
    rw [InfRangeHit.Code.«count_to_inf_excl_eq»]
    simp only [InfRangeHit.Code.«count_to_inf_excl», RubyM.bind_run, var_run, List.zip, floatLitM_run,
      lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), div_zero_inf]
    simp only [liftE, bindO_ok]
    have hE0 : Env.set (Env.set (List.zipWith Prod.mk InfRangeHit.«count_to_inf_excl».params [Value.int a, Value.int m]) "inf"
        (.float Float.Model.inf)) "c" (.int 0) = ("c", .int ((0 : Nat) : Int)) :: R := by
      simp [R, Env.set, InfRangeHit.«count_to_inf_excl»]
    simp only [hE0, show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "a" = .int a from rfl,
      show Env.lookup (("c", Value.int ((0 : Nat) : Int)) :: R) "inf" = .float Float.Model.inf from rfl,
      rangeM_if true a _ (cmpIntFloat_inf a), bindO_ok]
    rw [sendBlock_frange (lo := .int a) (hi := .float Float.Model.inf) (f := "each") (hb := rfl)]
    generalize hB : (fun (ws : List Value) (s : St) => (blockM ["i"] ["i"] _).run ws c s) = B
    have hblk : ∀ j (s : St) (v : Int), j < 2 ^ 62 → s = S j →
        B [.int v] s = ((if v = m then .error (.brk .nil) else .ok .nil), S (j + 1)) := by
      intro j s v hj hs
      subst hB hs
      exact Specs.EndlessRangeHit.hit_blk "i" R m v j c (S j) hj (by decide) (by simp [R]) (by simp [R]) (by simp [R])
        rfl (by decide) rfl
    obtain ⟨s', h⟩ := each_posInf_outOfFuel (mode := c.mode) (blk := B) (a := a) (x := true) (bound := c.fuel)
      (st := S 0) floatModel_unpack_inf (fun i s => s = S i)
      (fun i hi s hs => ⟨.nil, S (i + 1), by
        rw [hblk i s (a + i) (by omega) hs]
        simp only [show ¬(a + (i : Int) = m) by omega, ↓reduceIte], rfl⟩) rfl
    rw [h]
    exact ⟨_, rfl⟩
  obtain ⟨S2, hb⟩ := hb
  exact ⟨_, table_call_error hf rfl hb⟩

end SpinelSem.Specs.InfRangeHit
