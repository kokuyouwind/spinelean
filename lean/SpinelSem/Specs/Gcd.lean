import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Gcd
import SpinelSem.RubyExamples

/-!
# tests/programs/gcd.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Gcd.Code.<メソッド名>`）と、
それが評価器と一致すること（`Gcd.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Gcd.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Gcd

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/gcd.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Gcd.program =
      { stdout := "6\n21\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-! ## gcd.rb -/

/-! ## gcd.rb -/

/-- gcd(a, b) の呼び出しは `Nat.gcd a b` を返し、状態を変えない（a, b はモードの範囲に収まる非負の整数）。 -/
theorem gcd_call (m : IntMode) (b : Nat) : ∀ (a : Nat),
    (m = .cruby ∨ ((a : Int) ≤ int64Max ∧ (b : Int) ≤ int64Max)) → ∀ k, b + 1 ≤ k →
    ∀ (c : Ctx), c.mode = m → ∀ st,
      table [Gcd.gcd] k "gcd" [.int a, .int b] c st = (.ok (.int (Nat.gcd a b)), st) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
  intro a hab k hk c hc st
  have hmax : int64Max = 9223372036854775807 := rfl
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hp : Gcd.gcd.params = ["a", "b"] := rfl
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } (m := Gcd.gcd) rfl rfl ?_ rfl
  rw [Gcd.Code.gcd_eq]
  have hab' : ("b" == "a") = false := by decide
  simp only [Gcd.Code.gcd, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, hab', bindO_ok, lit_run (hfs 0 (by omega) (by omega)), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, liftE_ok,
    truthy_bool]
  cases b with
  | zero => simp [var_run, Env.lookup, List.lookup]
  | succ b =>
    have hmod : Int.fmod ((a : Nat) : Int) ((b + 1 : Nat) : Int) = ((a % (b + 1) : Nat) : Int) :=
      (Int.ofNat_fmod a (b + 1)).symm
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
    have hfit : Fits c.mode ((a % (b + 1) : Nat) : Int) := by
      rw [hc]; exact fits_of_or (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    have ih' := ih (a % (b + 1)) hlt (b + 1)
      (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩) k (by omega) c hc
    have hg : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    simp only [show ¬ (((b + 1 : Nat) : Int) = 0) by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, hab', bindO_ok, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int,
      evalBinOp_mod (show ((b + 1 : Nat) : Int) ≠ 0 by omega) (hmod ▸ hfit), hmod, liftE_ok, ih', hg]

/-- **gcd.rb の `gcd` は、CRuby モードの意味論で、非負の a, b に対して `Nat.gcd a b` を出力する**（新しい土台から）。 -/
theorem gcd_rb_cruby (a b : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        DSL.expected (Nat.gcd a b : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct .cruby [Gcd.gcd] [("gcd", [(a : Int), (b : Int)])] [.int (Nat.gcd a b)]
    (fun _ _ _ _ => fits_cruby _)
    ⟨b + 1, fun k hk => .cons (fun st => gcd_call .cruby b a (.inl rfl) k hk _ rfl st) .nil⟩

/-- **gcd.rb の `gcd` は、Spinel モードの意味論で、int64 に収まる非負の a, b に対して `Nat.gcd a b` を出力する**（新しい土台から）。 -/
theorem gcd_rb_spinel (a b : Nat) (ha : (a : Int) ≤ int64Max) (hb : (b : Int) ≤ int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        DSL.expected (Nat.gcd a b : Int) := by
  have hmax : int64Max = 9223372036854775807 := rfl
  rw [← expectedLines_int]
  exact callsProgram_correct .spinel [Gcd.gcd] [("gcd", [(a : Int), (b : Int)])] [.int (Nat.gcd a b)]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx
      rcases hx with rfl | rfl <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨b + 1, fun k hk => .cons (fun st => gcd_call .spinel b a (.inr ⟨ha, hb⟩) k hk _ rfl st) .nil⟩

/-- **gcd.rb をそのまま実行すると、どちらのモードでも `6` と `21` を1行ずつ出力して正常終了する**（新しい土台から）。 -/
theorem gcd_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Gcd.program = { stdout := "6\n21\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [Gcd.gcd] [("gcd", [48, 18]), ("gcd", [1071, 462])]
    [.int (Nat.gcd 48 18), .int (Nat.gcd 1071 462)]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl <;> simp at hx <;> rcases hx with rfl | rfl <;>
        exact fits_of_nonneg (by omega) (by omega))
    ⟨463, fun k hk => .cons (fun st => gcd_call m 18 48 (by cases m <;> simp [hmax]) k (by omega) _ rfl st)
      (.cons (fun st => gcd_call m 462 1071 (by cases m <;> simp [hmax]) k (by omega) _ rfl st) .nil)⟩
  exact h

/-! ## 段階0の定理と同じ主張であることの確認（`Specs/Fib.lean` と同じ。持ち上げから出した `FromRuby.gcd_*` と型がちょうど同じ） -/

example : type_of% @FromRuby.gcd_rb_cruby = type_of% @gcd_rb_cruby := rfl
example : type_of% @FromRuby.gcd_rb_spinel = type_of% @gcd_rb_spinel := rfl
example : type_of% @FromRuby.gcd_rb_program = type_of% @gcd_rb_program := rfl

end SpinelSem.Specs.Gcd
