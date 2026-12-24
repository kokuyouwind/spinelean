import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MoveCounter
import SpinelSem.ChunkPLemmas

/-!
# tests/programs/move_counter.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MoveCounter.Code.<メソッド名>`）と、
それが評価器と一致すること（`MoveCounter.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MoveCounter.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MoveCounter

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/move_counter.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MoveCounter.program =
      { stdout := "13\n7\n15\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 名前が実行時に決まる `send`

`counter.send(way, k)` は、読む前の書き換え（`harness/source_rewrite_send.rb`、docs/decisions/2026-12-24-runtime-send.md）で、`way` の値を
ファイルに書いてある名前と比べ、`counter.up(k)` か `counter.down(k)` を呼ぶ形になる。

- `move_send`: `way` が `:up`・`"up"` なら `n + k`、`:down`・`"down"` なら `n - k` を返す
- `move_back`: 上げてから同じだけ下げると、元の数に戻る

前提: Spinel モードでは、計算の結果が int64 に収まる。
-/

/-- メソッド表。 -/
abbrev methods : Methods := MoveCounter.«move» :: MoveCounter.«Counter».methodsIn []

/-- 動かす向き。 -/
inductive Way where
  | up
  | down

/-- 呼ばれるメソッドの名前。 -/
def Way.name : Way → String
  | .up => "up"
  | .down => "down"

/-- 動かした後の数。 -/
def Way.apply : Way → Int → Int → Int
  | .up, n, k => n + k
  | .down, n, k => n - k

/-- 名前を表す値。`:up`（`asSym`）か `"up"`。 -/
def Way.val (w : Way) (asSym : Bool) : Value := if asSym then .sym w.name else .str w.name

/-- `@n` が `n` の Counter。 -/
abbrev counter (n : Int) : Value := .obj "Counter" [("@n", .int n)]

theorem up_call (n k : Int) (d : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n + k)) :
    table methods (d + 1) (methodKey "Counter" "up") [counter n, .int k] c st = (.ok (.int (n + k)), st) := by
  refine table_call_pure { st with env := [(selfKey, counter n), ("k", .int k)] }
    (m := ClassMember.toMethod "Counter" (.defn MoveCounter.Counter.«up»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods d) MoveCounter.Counter.«up».body c { st with env := [(selfKey, counter n), ("k", .int k)] } = _
  rw [MoveCounter.Code.Counter.«up_eq»]
  simp [MoveCounter.Code.Counter.«up», counter, rubym, ivar, ivarO, curRef, curFields, evalIvar, ctorKey, Env.lookup, List.lookup, selfKey, evalBinOp_add h]

theorem down_call (n k : Int) (d : Nat) (c : Ctx) (st : St) (h : Fits c.mode (n - k)) :
    table methods (d + 1) (methodKey "Counter" "down") [counter n, .int k] c st = (.ok (.int (n - k)), st) := by
  refine table_call_pure { st with env := [(selfKey, counter n), ("k", .int k)] }
    (m := ClassMember.toMethod "Counter" (.defn MoveCounter.Counter.«down»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods d) MoveCounter.Counter.«down».body c { st with env := [(selfKey, counter n), ("k", .int k)] } = _
  rw [MoveCounter.Code.Counter.«down_eq»]
  simp [MoveCounter.Code.Counter.«down», counter, rubym, ivar, ivarO, curRef, curFields, evalIvar, ctorKey, Env.lookup, List.lookup, selfKey, evalBinOp_sub h]

/-- **`move(counter, way, k)` は、`way` の名前のメソッドを呼んだ値を返す**。名前は Symbol でも String でもよい。状態は変えない。 -/
theorem move_send (w : Way) (asSym : Bool) (n k : Int) (d : Nat) (c : Ctx) (st : St) (h : Fits c.mode (w.apply n k)) :
    table methods (d + 2) "move" [counter n, w.val asSym, .int k] c st = (.ok (.int (w.apply n k)), st) := by
  have hb : ∃ e, denote (table methods (d + 1)) MoveCounter.«move».body c
      { st with env := ["counter", "way", "k"].zip [counter n, w.val asSym, .int k] } = (.ok (.int (w.apply n k)), { st with env := e }) := by
    rw [MoveCounter.Code.«move_eq»]
    have hu := fun h' e => up_call n k d c { st with env := e } h'
    have hd := fun h' e => down_call n k d c { st with env := e } h'
    have hs : ∀ s, isAVH st.heap (.sym s) "Symbol" = true := fun _ => rfl
    have ht : ∀ s, isAVH st.heap (.str s) "Symbol" = false := fun _ => rfl
    have ht' : ∀ s, isAVH st.heap (.str s) "String" = true := fun _ => rfl
    cases w <;> cases asSym <;> simp only [Way.apply] at h <;>
      simp [hs, ht, ht', MoveCounter.Code.«move», rubym, Way.val, Way.name, Way.apply, isAM, List.lookup, Env.lookup, Env.set,
        dispatch_sym_to_s, dispatch_obj, hu, hd, h]
  obtain ⟨e, he⟩ := hb
  exact (table_call (m := MoveCounter.«move») (st2 := { st with env := e }) rfl rfl he).trans rfl

/-- **上げてから同じだけ下げると、元の数に戻る。** -/
theorem move_back (n k : Int) : Way.down.apply (Way.up.apply n k) k = n := by
  simp only [Way.apply]; omega

end SpinelSem.Specs.MoveCounter
