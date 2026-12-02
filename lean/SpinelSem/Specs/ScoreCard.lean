import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ScoreCard
import SpinelSem.EnumerableLemmas
import SpinelSem.EnumMoreLemmas
import SpinelSem.BuiltinEnumLemmas
import SpinelSem.ObjectLemmas

/-!
# tests/programs/score_card.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ScoreCard.Code.<メソッド名>`）と、
それが評価器と一致すること（`ScoreCard.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ScoreCard.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ScoreCard

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/score_card.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ScoreCard.program =
      { stdout := "247\n92\ntrue\n[85, 92]\n[7, 8, 9]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### BalasRuby 段階44: include Enumerable

docs/decisions/2026-12-02-enumerable.md。`ScoreCard` は `each` だけを書き、`include Enumerable` で `sum`・`max`・`count` などを
意味論が写した Enumerable のメソッド（CRuby の enum.c と同じ手順）から使う。

- `each_yields`: `each` は3つの点 `@first`・`@second`・`@third` を順に1回ずつブロックに渡す（高階の仕様 `EachYields`）
- `sum_call`: `card.sum` は3つの点の和（Spinel モードでは途中の和が int64 に収まること）
- `count_call`: `card.count` は 3
- `max_call`: `card.max` は3つの点の最大値

`sum`・`count`・`max` は、`each_yields` を一般の補題 `enum_sum_call`・`enum_count_call`・`enum_max_call`（`EnumerableLemmas.lean`）に
渡して示す。`each` を別の書き方（while や配列の each）に変えても、`each_yields` を示し直せば同じ仕様が出る。
-/

/-- `ScoreCard` を定義した後のメソッド表。 -/
abbrev methods : Methods := ScoreCard.«ScoreCard».methodsIn []

/-- **`each` の仕様**（高階）: 3つの点を順に1回ずつブロックに渡す。 -/
theorem each_yields (fs : List (String × Value)) (k : Nat) (c : Ctx) :
    EachYields methods k "ScoreCard" (.obj "ScoreCard" fs)
      [Env.lookup fs "@first", Env.lookup fs "@second", Env.lookup fs "@third"] c := by
  intro y st J hJ h0 hy
  have hcb : ({ c with blk := some y } : Ctx).blk = some y := rfl
  let S0 : St := { st with env := (blockMarker, .bool true) :: [selfKey].zip [Value.obj "ScoreCard" fs] }
  have hcur : ∀ s : St, s.env = S0.env → curFields s.env = some fs := fun s h => by
    rw [h]; simp [S0, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hmk : ∀ s : St, s.env = S0.env → List.lookup blockMarker s.env = some (.bool true) := fun s h => by
    rw [h]; simp [S0, List.lookup]
  obtain ⟨v1, s1, h1, he1, hh1, hJ1⟩ := hy 0 (by simp) S0 (hJ 0 st _ h0) rfl
  obtain ⟨v2, s2, h2, he2, hh2, hJ2⟩ := hy 1 (by simp) s1 hJ1 (by rw [hh1])
  obtain ⟨v3, s3, h3, he3, hh3, hJ3⟩ := hy 2 (by simp) s2 hJ2 (by rw [hh2, hh1])
  have hb : denote (table methods k) ScoreCard.ScoreCard.«each».body { c with blk := some y } S0 =
      (.ok (.obj "ScoreCard" fs), s3) := by
    rw [ScoreCard.Code.ScoreCard.«each_eq»]
    simp only [ScoreCard.Code.ScoreCard.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
      yieldM_run hcb (hmk S0 rfl)]
    simp only [List.getElem_cons_zero] at h1
    rw [h1]; simp only [bindO_ok]
    rw [ivar_run_of (st := s1) "@second" (hcur s1 he1)]; simp only [bindO_ok]
    rw [yieldM_run hcb (hmk s1 he1)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    rw [h2]; simp only [bindO_ok]
    rw [ivar_run_of (st := s2) "@third" (hcur s2 (he2.trans he1))]; simp only [bindO_ok]
    rw [yieldM_run hcb (hmk s2 (he2.trans he1))]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
    rw [h3]; simp only [bindO_ok]
    simp [selfVal, evalSelf, he3, he2, he1, S0, List.lookup, liftE, selfKey, ctorKey, blockMarker]
  refine ⟨_, { s3 with env := st.env }, table_block_call rfl rfl (by with_unfolding_all rfl) rfl hb, rfl,
    by simp [hh3, hh2, hh1, S0], hJ _ _ _ hJ3⟩


/-- 点が整数 x・y・z のスコアカード。 -/
abbrev card (x y z : Int) : Value := .obj "ScoreCard" [("@first", .int x), ("@second", .int y), ("@third", .int z)]

theorem each_yields_int (x y z : Int) (k : Nat) (c : Ctx) :
    EachYields methods k "ScoreCard" (card x y z) ([x, y, z].map .int) c := by
  have h := each_yields [("@first", .int x), ("@second", .int y), ("@third", .int z)] k c
  have e1 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@first" = .int x := rfl
  have e2 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@second" = .int y := rfl
  have e3 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@third" = .int z := rfl
  rw [e1, e2, e3] at h
  exact h

/-- **`card.sum` の仕様**: 3つの点の和（状態は変えない）。 -/
theorem sum_call (x y z : Int) (k : Nat) (c : Ctx) (st : St)
    (h0 : Fits c.mode x) (h1 : Fits c.mode (x + y)) (h2 : Fits c.mode (x + y + z)) :
    table methods (k + 2) (methodKey "ScoreCard" "sum") [card x y z] c st = (.ok (.int (x + y + z)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have h := enum_sum_call (st := st) (by with_unfolding_all rfl) (each_yields_int x y z k c) (fun i hi => by
    match i, hi with
    | 0, _ => simpa using hc0
    | 1, _ => simpa using h0
    | 2, _ => simpa using h1
    | 3, _ => simpa [Int.add_assoc] using h2)
  simpa [Int.add_assoc] using h

/-- **`card.count` の仕様**: 3（状態は変えない）。 -/
theorem count_call (x y z : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "ScoreCard" "count") [card x y z] c st = (.ok (.int 3), st) := by
  have h := enum_count_call (st := st) (by with_unfolding_all rfl) (each_yields_int x y z k c) (fun i hi =>
    fits_of_le (by simp at hi; simp [int64Min]) (by simp at hi; simp [int64Max]; omega))
  simpa using h

/-- **`card.max` の仕様**: 3つの点の最大値（状態は変えない）。 -/
theorem max_call (x y z : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "ScoreCard" "max") [card x y z] c st = (.ok (.int (max (max x y) z)), st) := by
  rw [enum_max_call (by with_unfolding_all rfl) (each_yields_int x y z k c)]
  simp [List.max?, optIntV]

/-!
### BalasRuby 段階45: 途中で止まる each と find

docs/decisions/2026-12-02-enum-more.md。`each_stops` は、`each` がブロックの失敗（`break` など）をそのまま伝えることも含めた
高階の仕様 `EachStops`。`find_call` は、それを一般の補題 `enum_find_call`（`EnumMoreLemmas.lean`）に渡して、`card.find { ... }` が
ブロックの値が真になった最初の点（なければ nil）を返すことを示す。
-/

/-- **`each` の仕様**（高階、途中で止まる形）: 3つの点を順にブロックに渡し、ブロックが失敗したらそこで同じ失敗で終わる。 -/
theorem each_stops (fs : List (String × Value)) (k : Nat) (c : Ctx) :
    EachStops methods k "ScoreCard" (.obj "ScoreCard" fs)
      [Env.lookup fs "@first", Env.lookup fs "@second", Env.lookup fs "@third"] c := by
  intro y st J Q hJ h0 hy
  have hcb : ({ c with blk := some y } : Ctx).blk = some y := rfl
  let S0 : St := { st with env := (blockMarker, .bool true) :: [selfKey].zip [Value.obj "ScoreCard" fs] }
  have hcur : ∀ s : St, s.env = S0.env → curFields s.env = some fs := fun s h => by
    rw [h]; simp [S0, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hmk : ∀ s : St, s.env = S0.env → List.lookup blockMarker s.env = some (.bool true) := fun s h => by
    rw [h]; simp [S0, List.lookup]
  rcases hy 0 (by simp) S0 (hJ 0 st _ h0) rfl with ⟨v1, s1, h1, he1, hh1, hJ1⟩ | ⟨e, s1, h1, hne, hQ⟩
  · rcases hy 1 (by simp) s1 hJ1 (by rw [hh1]) with ⟨v2, s2, h2, he2, hh2, hJ2⟩ | ⟨e, s2, h2, hne, hQ⟩
    · rcases hy 2 (by simp) s2 hJ2 (by rw [hh2, hh1]) with ⟨v3, s3, h3, he3, hh3, hJ3⟩ | ⟨e, s3, h3, hne, hQ⟩
      · have hb : denote (table methods k) ScoreCard.ScoreCard.«each».body { c with blk := some y } S0 =
            (.ok (.obj "ScoreCard" fs), s3) := by
          rw [ScoreCard.Code.ScoreCard.«each_eq»]
          simp only [ScoreCard.Code.ScoreCard.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
            yieldM_run hcb (hmk S0 rfl)]
          simp only [List.getElem_cons_zero] at h1
          rw [h1]; simp only [bindO_ok]
          rw [ivar_run_of (st := s1) "@second" (hcur s1 he1)]; simp only [bindO_ok]
          rw [yieldM_run hcb (hmk s1 he1)]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
          rw [h2]; simp only [bindO_ok]
          rw [ivar_run_of (st := s2) "@third" (hcur s2 (he2.trans he1))]; simp only [bindO_ok]
          rw [yieldM_run hcb (hmk s2 (he2.trans he1))]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
          rw [h3]; simp only [bindO_ok]
          simp [selfVal, evalSelf, he3, he2, he1, S0, List.lookup, liftE, selfKey, ctorKey, blockMarker]
        exact ⟨_, { s3 with env := st.env }, table_block_call rfl rfl (by with_unfolding_all rfl) rfl hb,
          .inl ⟨_, rfl, rfl, by simp [hh3, hh2, hh1, S0], hJ _ _ _ hJ3⟩⟩
      · have hb : denote (table methods k) ScoreCard.ScoreCard.«each».body { c with blk := some y } S0 = (.error e, s3) := by
          rw [ScoreCard.Code.ScoreCard.«each_eq»]
          simp only [ScoreCard.Code.ScoreCard.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
            yieldM_run hcb (hmk S0 rfl)]
          simp only [List.getElem_cons_zero] at h1
          rw [h1]; simp only [bindO_ok]
          rw [ivar_run_of (st := s1) "@second" (hcur s1 he1)]; simp only [bindO_ok]
          rw [yieldM_run hcb (hmk s1 he1)]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
          rw [h2]; simp only [bindO_ok]
          rw [ivar_run_of (st := s2) "@third" (hcur s2 (he2.trans he1))]; simp only [bindO_ok]
          rw [yieldM_run hcb (hmk s2 (he2.trans he1))]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
          rw [h3]; rfl
        exact ⟨_, _, table_block_call_error rfl rfl (by with_unfolding_all rfl) rfl hb hne, .inr ⟨e, rfl, hQ⟩⟩
    · have hb : denote (table methods k) ScoreCard.ScoreCard.«each».body { c with blk := some y } S0 = (.error e, s2) := by
        rw [ScoreCard.Code.ScoreCard.«each_eq»]
        simp only [ScoreCard.Code.ScoreCard.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
          yieldM_run hcb (hmk S0 rfl)]
        simp only [List.getElem_cons_zero] at h1
        rw [h1]; simp only [bindO_ok]
        rw [ivar_run_of (st := s1) "@second" (hcur s1 he1)]; simp only [bindO_ok]
        rw [yieldM_run hcb (hmk s1 he1)]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
        rw [h2]; rfl
      exact ⟨_, _, table_block_call_error rfl rfl (by with_unfolding_all rfl) rfl hb hne, .inr ⟨e, rfl, hQ⟩⟩
  · have hb : denote (table methods k) ScoreCard.ScoreCard.«each».body { c with blk := some y } S0 = (.error e, s1) := by
      rw [ScoreCard.Code.ScoreCard.«each_eq»]
      simp only [ScoreCard.Code.ScoreCard.«each», RubyM.bind_run, ivar_run_of (st := S0) "@first" (hcur S0 rfl), bindO_ok,
        yieldM_run hcb (hmk S0 rfl)]
      simp only [List.getElem_cons_zero] at h1
      rw [h1]; rfl
    exact ⟨_, _, table_block_call_error rfl rfl (by with_unfolding_all rfl) rfl hb hne, .inr ⟨e, rfl, hQ⟩⟩

/-- **`card.find { ... }` の仕様**: ブロック（状態を変えずに点 `n` について `q n` を返す）の値が真になった最初の点
（なければ nil）を返し、状態を変えない。真になった点より後ろの点では、ブロックも `each` の続きも動かない。 -/
theorem find_call (x y z : Int) (k : Nat) (c : Ctx) (st : St) (ub : Blk) (q : Value → Value) (hc : c.blk = some ub)
    (hq : ∀ v s, ub [v] s = (.ok (q v), s)) :
    table methods (k + 2) (blockName (methodKey "ScoreCard" "find")) [card x y z] c st =
      (.ok (([Value.int x, .int y, .int z].find? (fun v => (q v).truthy)).getD .nil), st) := by
  have h := each_stops [("@first", .int x), ("@second", .int y), ("@third", .int z)] k c
  have e1 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@first" = .int x := rfl
  have e2 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@second" = .int y := rfl
  have e3 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@third" = .int z := rfl
  rw [e1, e2, e3] at h
  exact enum_find_call (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) hc h
    (fun v _ s => hq v s)

/-- 段階46: **`card.any? { ... }` の仕様**: ブロック（状態を変えずに点 `n` について `q n` を返す）の値が真になる点があるかを返し、
状態を変えない。 -/
theorem any_call (x y z : Int) (k : Nat) (c : Ctx) (st : St) (ub : Blk) (q : Value → Value) (hc : c.blk = some ub)
    (hq : ∀ v s, ub [v] s = (.ok (q v), s)) :
    table methods (k + 2) (blockName (methodKey "ScoreCard" "any?")) [card x y z] c st =
      (.ok (.bool ([Value.int x, .int y, .int z].any (fun v => (q v).truthy))), st) := by
  have h := each_stops [("@first", .int x), ("@second", .int y), ("@third", .int z)] k c
  have e1 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@first" = .int x := rfl
  have e2 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@second" = .int y := rfl
  have e3 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@third" = .int z := rfl
  rw [e1, e2, e3] at h
  exact enum_any_call (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) hc h
    (fun v _ s => hq v s)

/-- 段階46: **`card.first` の仕様**: 1つ目の点を返し、状態を変えない（`each` は1つ目の点を渡したところで止まる）。 -/
theorem first_call (x y z : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "ScoreCard" "first") [card x y z] c st = (.ok (.int x), st) := by
  have h := each_stops [("@first", .int x), ("@second", .int y), ("@third", .int z)] k c
  have e1 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@first" = .int x := rfl
  have e2 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@second" = .int y := rfl
  have e3 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@third" = .int z := rfl
  rw [e1, e2, e3] at h
  exact enum_first_call (by with_unfolding_all rfl) h

/-- 段階46: **`card.include?(n)` の仕様**（n は Integer）: n と等しい点があるかを返し、状態を変えない。 -/
theorem include_call (x y z n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "ScoreCard" "include?") [card x y z, .int n] c st =
      (.ok (.bool ([x, y, z].any (fun m => decide (m = n)))), st) := by
  have h := each_stops [("@first", .int x), ("@second", .int y), ("@third", .int z)] k c
  have e1 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@first" = .int x := rfl
  have e2 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@second" = .int y := rfl
  have e3 : Env.lookup [("@first", .int x), ("@second", .int y), ("@third", .int z)] "@third" = .int z := rfl
  rw [e1, e2, e3] at h
  let eq : Value → Bool := fun v => match v with
    | .int m => decide (m = n)
    | _ => false
  have hr := enum_include_call (st := st) (obj := .int n) (eq := eq) (by with_unfolding_all rfl) h (by
    intro v hv c' s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      (rw [binopM_int _ _ _ _ (fun d y h => Value.noConfusion h), binop_int]; simp [liftE, evalBinOp, intBinOp, eq]))
  rw [hr]
  simp [eq]

end SpinelSem.Specs.ScoreCard
