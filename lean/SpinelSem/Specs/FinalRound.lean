import SpinelSem.SpecSupport
import SpinelSem.BuiltinEnumLemmas
import SpinelSem.FromRuby.FinalRound
import SpinelSem.ObjectLemmas

/-!
# tests/programs/final_round.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FinalRound.Code.<メソッド名>`）と、
それが評価器と一致すること（`FinalRound.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FinalRound.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FinalRound

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/final_round.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FinalRound.program =
      { stdout := "155\n165\n165\n85\n[14, 17, 2]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### include Enumerable したクラスの継承

docs/decisions/2026-12-24-mixin-inheritance.md。`FinalRound` は `include Enumerable` した `Round` を継承し、`each` を書き直す。
`sum` は `Round` の `include` でもらったものを受けつぐが、呼ぶ `each` は `FinalRound` のもの。

- `each_yields`: `FinalRound` の `each` は `@first`・`@second`・`@bonus` を順に1回ずつブロックに渡す（高階の仕様 `EachYields`）
- `sum_call`: 受けついだ `sum` は、ボーナスも入れた3つの点の和（Spinel モードでは途中の和が int64 に収まること）
- `total_run`: `sum` をレシーバなしで呼ぶ `total` も同じ
-/

/-- `Round` と `FinalRound` を定義した後のメソッド表。 -/
abbrev methods : Methods :=
  let ms := FinalRound.«Round».methodsIn []
  FinalRound.«FinalRound».methodsIn ms ++ ms

/-- 受けついだ `sum` は、`Round` に写した Enumerable の `sum` と同じ本体。 -/
theorem find_sum : methods.find? (methodKey "FinalRound" "sum") = some (enumSumM "FinalRound") := by
  with_unfolding_all rfl

/-- 点が整数 x・y・b の `FinalRound`。 -/
abbrev final (x y b : Int) : Value := .obj "FinalRound" [("@first", .int x), ("@second", .int y), ("@bonus", .int b)]

/-- **`each` の仕様**（高階）: 3つの点を順に1回ずつブロックに渡す。 -/
theorem each_yields (x y b : Int) (k : Nat) (c : Ctx) :
    EachYields methods k "FinalRound" (final x y b) ([x, y, b].map .int) c := by
  intro y' st J hJ h0 hy
  have hcb : ({ c with blk := some y' } : Ctx).blk = some y' := rfl
  let S0 : St := { st with env := (blockMarker, .bool true) :: [selfKey].zip [final x y b] }
  have hcur : ∀ s : St, s.env = S0.env →
      curFields s.env = some [("@first", .int x), ("@second", .int y), ("@bonus", .int b)] := fun s h => by
    rw [h]; simp [S0, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hmk : ∀ s : St, s.env = S0.env → List.lookup blockMarker s.env = some (.bool true) := fun s h => by
    rw [h]; simp [S0, List.lookup]
  obtain ⟨v1, s1, h1, he1, hh1, hJ1⟩ := hy 0 (by simp) S0 (hJ 0 st _ h0) rfl
  obtain ⟨v2, s2, h2, he2, hh2, hJ2⟩ := hy 1 (by simp) s1 hJ1 (by rw [hh1])
  obtain ⟨v3, s3, h3, he3, hh3, hJ3⟩ := hy 2 (by simp) s2 hJ2 (by rw [hh2, hh1])
  simp only [List.map_cons, List.map_nil, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 h3
  have hb : denote (table methods k) FinalRound.FinalRound.«each».body { c with blk := some y' } S0 =
      (.ok (final x y b), s3) := by
    rw [FinalRound.Code.FinalRound.«each_eq»]
    simp only [FinalRound.Code.FinalRound.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
      yieldM_run hcb (hmk S0 rfl)]
    rw [show Env.lookup [("@first", Value.int x), ("@second", .int y), ("@bonus", .int b)] "@first" = .int x from rfl, h1]
    simp only [bindO_ok]
    rw [ivar_run_of (st := s1) "@second" (hcur s1 he1)]; simp only [bindO_ok]
    rw [yieldM_run hcb (hmk s1 he1),
      show Env.lookup [("@first", Value.int x), ("@second", .int y), ("@bonus", .int b)] "@second" = .int y from rfl, h2]
    simp only [bindO_ok]
    rw [ivar_run_of (st := s2) "@bonus" (hcur s2 (he2.trans he1))]; simp only [bindO_ok]
    rw [yieldM_run hcb (hmk s2 (he2.trans he1)),
      show Env.lookup [("@first", Value.int x), ("@second", .int y), ("@bonus", .int b)] "@bonus" = .int b from rfl, h3]
    simp only [bindO_ok]
    simp [selfVal, evalSelf, he3, he2, he1, S0, List.lookup, liftE, selfKey, blockMarker]
  refine ⟨_, { s3 with env := st.env }, table_block_call (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl hb, rfl,
    by simp [hh3, hh2, hh1, S0], hJ _ _ _ hJ3⟩

/-- **受けついだ `sum` の仕様**: ボーナスも入れた3つの点の和（状態は変えない）。 -/
theorem sum_call (x y b : Int) (k : Nat) (c : Ctx) (st : St)
    (h0 : Fits c.mode x) (h1 : Fits c.mode (x + y)) (h2 : Fits c.mode (x + y + b)) :
    table methods (k + 2) (methodKey "FinalRound" "sum") [final x y b] c st = (.ok (.int (x + y + b)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have h := enum_sum_call (st := st) find_sum (each_yields x y b k c) (fun i hi => by
    match i, hi with
    | 0, _ => simpa using hc0
    | 1, _ => simpa using h0
    | 2, _ => simpa using h1
    | 3, _ => simpa [Int.add_assoc] using h2)
  simpa [Int.add_assoc] using h

/-- **`total` の仕様**: 本体の `sum` は受けついだもので、値は3つの点の和（状態は変えない）。 -/
theorem total_run (x y b : Int) (k : Nat) (c : Ctx) (st : St) (hs : List.lookup selfKey st.env = some (final x y b))
    (h0 : Fits c.mode x) (h1 : Fits c.mode (x + y)) (h2 : Fits c.mode (x + y + b)) :
    denote (table methods (k + 2)) FinalRound.FinalRound.«total».body c st = (.ok (.int (x + y + b)), st) := by
  rw [FinalRound.Code.FinalRound.«total_eq»]
  have h := sum_call x y b k c st h0 h1 h2
  simp [FinalRound.Code.FinalRound.«total», rubym, selfVal, evalSelf, hs, liftE]
  exact h

end SpinelSem.Specs.FinalRound
