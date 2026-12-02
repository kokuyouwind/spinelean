import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrFindAny
import SpinelSem.ArrFindLemmas

/-!
# tests/programs/arr_find_any.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrFindAny.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrFindAny.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrFindAny.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrFindAny

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/arr_find_any.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrFindAny.program =
      { stdout := "8\nnil\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-!
### 段階54: 組み込みの Array の `find`・`any?`

`first_over` と `any_over` は、配列にブロック `{ |x| x > t }` をつけて `find`・`any?` を呼ぶ。Array の `find`・`any?` は Enumerable の
本体（`builtinEnumTable`）が組み込みの `each` を回して動く。その一般の仕様 `arr_find_call`・`arr_any_call`（ArrFindLemmas.lean）に、
ブロックが状態を変えずに `x > t` を返すことを渡して、どんな Integer の配列でも結果が決まることを示す。
-/

/-- arr_find_any.rb のメソッド表。 -/
def afMs : Methods := [ArrFindAny.«first_over», ArrFindAny.«any_over»]

theorem afMs_find : NoDef afMs "Array#find&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem afMs_any : NoDef afMs "Array#any?&" := ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- ブロック `{ |x| x > t }` の値（Integer なら比べた結果）。 -/
def gtv (t : Int) : Value → Value
  | .int n => .bool (decide (n > t))
  | _ => .nil

/-- ブロック `{ |x| x > t }` を `yield` で呼んだもの（`find`・`any?` の中から呼ぶ）は、Integer の要素について状態を変えずに `x > t` を返す。 -/
theorem gt_block (call : Callee) (E : Env) (F : List Env) (t n : Int) (s : St) (c : Ctx)
    (hE : List.lookup "t" E = some (.int t)) (hx : List.lookup "x" E = none) (hs : s.frames = E :: F) :
    yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c) [.int n] s = (.ok (gtv t (.int n)), s) := by
  rw [yieldBlkO_cons hs]
  have ht : Env.lookup (E.set "x" (.int n)) "t" = .int t := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hE]
  simp [bindParams, yieldArgs_one, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, ht, binop, binopO, evalBinOp_gt, liftE, retToO, handleO,
    excO, gtv, restore_set_of_none hx]
  rw [← hs]

theorem find_gtv (ns : List Int) (t : Int) :
    ((ns.map Value.int).find? (fun x => (gtv t x).truthy)).getD .nil =
      (match ns.find? (fun n => decide (n > t)) with | some n => .int n | none => .nil) := by
  have hf : (fun x => (gtv t x).truthy) ∘ Value.int = fun n => decide (n > t) := by
    funext n; simp [gtv, Value.truthy]; cases decide (t < n) <;> rfl
  rw [List.find?_map, hf]
  cases ns.find? (fun n => decide (n > t)) <;> rfl

theorem any_gtv (ns : List Int) (t : Int) :
    (ns.map Value.int).any (fun x => (gtv t x).truthy) = ns.any (fun n => decide (n > t)) := by
  have hf : (fun x => (gtv t x).truthy) ∘ Value.int = fun n => decide (n > t) := by
    funext n; simp [gtv, Value.truthy]; cases decide (t < n) <;> rfl
  rw [List.any_map, hf]

/-- **`first_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.find { |x| x > t }` は `t` より大きい最初の要素
（なければ nil）を返し、状態を変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem first_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    table afMs (k + 3) "first_over" [.ref "Array" b, .int t] c st =
      (.ok (match ns.find? (fun n => decide (n > t)) with | some n => .int n | none => .nil), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hfind := arr_find_call (ms := afMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) afMs_find rfl ha (by simpa using hfuel)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table afMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table afMs (k + 2)) ArrFindAny.«first_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (match ns.find? (fun n => decide (n > t)) with | some n => .int n | none => .nil), S) := by
    rw [ArrFindAny.Code.«first_over_eq»]
    simp only [ArrFindAny.Code.«first_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "find" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table afMs (k + 2) (blockName (methodKey "Array" "find")) [.ref "Array" b] c' s)
      (st := S) hfind rfl, find_gtv]
  have := table_call (m := ArrFindAny.«first_over») (f := "first_over") (k := k + 2) rfl rfl hb
  rw [this]

/-- **`any_over` の仕様**: どんな Integer の配列 `xs` と `t` でも、`xs.any? { |x| x > t }` は `t` より大きい要素があるかを返し、
状態を変えない。 -/
theorem any_over_call (k b : Nat) (ns : List Int) (t : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ns.map .int)) (hfuel : ns.length < c.fuel) :
    table afMs (k + 3) "any_over" [.ref "Array" b, .int t] c st =
      (.ok (.bool (ns.any (fun n => decide (n > t)))), st) := by
  let S : St := { st with env := [("xs", .ref "Array" b), ("t", .int t)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do binop .gt (← var "x") (← var "t")) c)) }
  have hany := arr_any_call (ms := afMs) (k := k) (b := b) (xs := ns.map .int) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := gtv t) afMs_any rfl ha (by simpa using hfuel)
    (fun x hx s hs _ => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact gt_block (table afMs (k + 1)) S.env S.frames t n s c rfl rfl hs)
  have hb : denote (table afMs (k + 2)) ArrFindAny.«any_over».body c
      { st with env := ["xs", "t"].zip [Value.ref "Array" b, Value.int t] } =
      (.ok (.bool (ns.any (fun n => decide (n > t)))), S) := by
    rw [ArrFindAny.Code.«any_over_eq»]
    simp only [ArrFindAny.Code.«any_over», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Array" "any?" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, List.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table afMs (k + 2) (blockName (methodKey "Array" "any?")) [.ref "Array" b] c' s)
      (st := S) hany rfl, any_gtv]
  have := table_call (m := ArrFindAny.«any_over») (f := "any_over") (k := k + 2) rfl rfl hb
  rw [this]

end SpinelSem.Specs.ArrFindAny
