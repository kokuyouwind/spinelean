import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DataVec
import SpinelSem.DataLemmas
import SpinelSem.BuiltinLemmas

/-!
# tests/programs/data_vec.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DataVec.Code.<メソッド名>`）と、
それが評価器と一致すること（`DataVec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DataVec.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DataVec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/data_vec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DataVec.program =
      { stdout := "7\n#<data Vec2 x=6, y=-2>\n8\n{x: 3, y: 2}\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階42: Data と module の include

docs/decisions/2026-12-02-data-module.md。`Vec2 = Data.define(:x, :y) do include Taxicab ... end` のオブジェクトはヒープに置き、
メンバーの値をフィールド `@x`・`@y` に持つ。`include Taxicab` は、モジュールのメソッド `Taxicab#norm1` を `Vec2#norm1` の名前で
Vec2 のメソッド表に写す（`ClassDef.inclMethods`）。

- `norm1_found`: Vec2 のメソッド表で `Vec2#norm1` を引くと、モジュールに書いた `norm1` の本体そのもの
- `norm1_call`: `v.norm1` は、v のメンバー (x, y) から |x| + |y|（状態は変えない）
- `new_call`: `Vec2.new(x, y)` は、ヒープの末尾にフィールド `@x = x`・`@y = y` のオブジェクトを置いてその参照を返す
- `add_call`: `v.add(w)` は、メンバーごとの和 (x1 + x2, y1 + y2) の新しい Vec2 をヒープの末尾に置いて返す（v と w は変えない）

前提: Spinel モードでは |x|・|y| とその和が int64 に収まる。
-/

/-- `Taxicab` と `Vec2` を定義した後のメソッド表（`Data.define` が作るメソッドと、include で写したメソッドを含む）。 -/
abbrev methods : Methods :=
  DataVec.«Vec2».methodsIn (DataVec.«Taxicab».methodsIn []) ++ DataVec.«Taxicab».methodsIn []

/-- include で写したメソッドは、モジュールに書いた本体そのもの（名前だけ `Vec2#norm1`）。 -/
theorem norm1_found :
    methods.find? (methodKey "Vec2" "norm1") =
      some { ClassMember.toMethod "Taxicab" (.defn DataVec.Taxicab.norm1) with name := methodKey "Vec2" "norm1" } := by
  with_unfolding_all rfl

theorem reader_x {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec2" "x") [.ref "Vec2" a] c st = (.ok (Env.lookup fs "@x"), st) :=
  struct_reader_call (x := "x") (by with_unfolding_all rfl) hg

theorem reader_y {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec2" "y") [.ref "Vec2" a] c st = (.ok (Env.lookup fs "@y"), st) :=
  struct_reader_call (x := "y") (by with_unfolding_all rfl) hg

/-- **`v.norm1` の仕様**（module に書いて include したメソッド）: |x| + |y| を返す（状態は変えない）。 -/
theorem norm1_call (a : Nat) (fs : List (String × Value)) (x y : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@x" = .int x) (hy : Env.lookup fs "@y" = .int y)
    (h1 : Fits c.mode (x.natAbs : Int)) (h2 : Fits c.mode (y.natAbs : Int))
    (h3 : Fits c.mode ((x.natAbs : Int) + (y.natAbs : Int))) :
    table methods (k + 2) (methodKey "Vec2" "norm1") [.ref "Vec2" a] c st =
      (.ok (.int ((x.natAbs : Int) + (y.natAbs : Int))), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Vec2" a)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hSe : S.env = [(selfKey, .ref "Vec2" a)] := by rw [hS]
  have ra := reader_x (k := k) (c := c) (st := S) (hSh ▸ ha)
  have sa := reader_y (k := k) (c := c) (st := S) (hSh ▸ ha)
  refine table_call_pure S norm1_found rfl ?_ (by rw [hS]) hSh rfl
  have hS0 : ({ st with env := (List.zip ({ ClassMember.toMethod "Taxicab" (.defn DataVec.Taxicab.norm1) with
      name := methodKey "Vec2" "norm1" } : MethodDef).params [.ref "Vec2" a]) } : St) = S := by rw [hS]; rfl
  rw [hS0]
  show denote (table methods (k + 1)) DataVec.Taxicab.norm1.body c S = _
  rw [DataVec.Code.Taxicab.norm1_eq]
  have hself : selfVal c S = (.ok (.ref "Vec2" a), S) := by simp [selfVal, evalSelf, hSe, liftE, selfKey]
  simp only [DataVec.Code.Taxicab.norm1, RubyM.bind_run, hself, bindO_ok,
    dispatch_ref (cls := "Vec2") (f := "x") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Vec2") (f := "y") _ _ (by simp) (by simp) (by simp),
    ra, sa, hx, hy]
  rw [dispatch_int (f := "abs")]
  simp only [evalSend_abs h1, liftE_ok, bindO_ok, hself]
  rw [dispatch_ref (cls := "Vec2") (f := "y") _ _ (by simp) (by simp) (by simp), sa, hy]
  simp only [bindO_ok]
  rw [dispatch_int (f := "abs")]
  simp only [evalSend_abs h2, liftE_ok, bindO_ok, binop_int, evalBinOp_add h3]

/-- **`Vec2.new(x, y)` の仕様**: ヒープの末尾にフィールド `@x = x`・`@y = y` のオブジェクトを置き、その参照を返す。 -/
theorem new_call (vx vy : Value) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) "Vec2" [vx, vy] c st =
      (.ok (.ref "Vec2" st.heap.length), { st with heap := st.heap ++ [.fields [("@y", vy), ("@x", vx)]] }) := by
  rw [record_new_call (xs := ["x", "y"]) (by with_unfolding_all rfl) rfl rfl rfl (by decide)]
  rfl

/-- **`v.add(w)` の仕様**: メンバーごとの和の新しい Vec2 を返す（ヒープの末尾に置く。v と w のフィールドは変えない）。 -/
theorem add_call (a b : Nat) (fs gs : List (String × Value)) (x1 y1 x2 y2 : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hb : fieldsGet st.heap b = some gs)
    (hx1 : Env.lookup fs "@x" = .int x1) (hy1 : Env.lookup fs "@y" = .int y1)
    (hx2 : Env.lookup gs "@x" = .int x2) (hy2 : Env.lookup gs "@y" = .int y2)
    (h1 : Fits c.mode (x1 + x2)) (h2 : Fits c.mode (y1 + y2)) :
    table methods (k + 2) (methodKey "Vec2" "add") [.ref "Vec2" a, .ref "Vec2" b] c st =
      (.ok (.ref "Vec2" st.heap.length),
        { st with heap := st.heap ++ [.fields [("@y", .int (y1 + y2)), ("@x", .int (x1 + x2))]] }) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Vec2" a), ("o", .ref "Vec2" b)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hSe : S.env = [(selfKey, .ref "Vec2" a), ("o", .ref "Vec2" b)] := by rw [hS]
  have ra := reader_x (k := k) (c := c) (st := S) (hSh ▸ ha)
  have rb := reader_x (k := k) (c := c) (st := S) (hSh ▸ hb)
  have sa := reader_y (k := k) (c := c) (st := S) (hSh ▸ ha)
  have sb := reader_y (k := k) (c := c) (st := S) (hSh ▸ hb)
  have hfind : methods.find? (methodKey "Vec2" "add") = some (ClassMember.toMethod "Vec2" (.defn DataVec.Vec2.add)) := by
    with_unfolding_all rfl
  rw [table_call (st2 := { S with heap := S.heap ++ [.fields [("@y", .int (y1 + y2)), ("@x", .int (x1 + x2))]] })
    hfind rfl ?_ rfl]
  · rw [hS]
  · have hS0 : ({ st with env := (List.zip (ClassMember.toMethod "Vec2" (.defn DataVec.Vec2.add)).params
        [.ref "Vec2" a, .ref "Vec2" b]) } : St) = S := by rw [hS]; rfl
    rw [hS0]
    show denote (table methods (k + 1)) DataVec.Vec2.add.body c S = _
    rw [DataVec.Code.Vec2.add_eq]
    have hself : selfVal c S = (.ok (.ref "Vec2" a), S) := by simp [selfVal, evalSelf, hSe, liftE, selfKey]
    have ho : var "o" c S = (.ok (.ref "Vec2" b), S) := by rw [var_run, hSe]; rfl
    simp only [DataVec.Code.Vec2.add, RubyM.bind_run, hself, ho, bindO_ok,
      dispatch_ref (cls := "Vec2") (f := "x") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Vec2") (f := "y") _ _ (by simp) (by simp) (by simp),
      ra, rb, sa, sb, hx1, hy1, hx2, hy2, binop_int, evalBinOp_add h1, evalBinOp_add h2, liftE_ok]
    rw [new_call, hSh]

end SpinelSem.Specs.DataVec
