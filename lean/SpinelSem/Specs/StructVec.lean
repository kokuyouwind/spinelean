import SpinelSem.SpecSupport
import SpinelSem.FromRuby.StructVec
import SpinelSem.StructLemmas

/-!
# tests/programs/struct_vec.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`StructVec.Code.<メソッド名>`）と、
それが評価器と一致すること（`StructVec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/StructVec.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.StructVec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/struct_vec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel StructVec.program =
      { stdout := "11\n#<struct Vec x=3, y=6>\ntrue\n45\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階41: Struct の値（Struct.new のブロックに書いたメソッド）

docs/decisions/2026-12-02-struct-retry.md。`Vec = Struct.new(:x, :y) do ... end` のオブジェクトはヒープに置き、
メンバーの値をフィールド `@x`・`@y` に持つ。

- `dot_call`: `v.dot(w)` は、v のメンバー (x1, y1) と w のメンバー (x2, y2) から x1 * x2 + y1 * y2（状態は変えない）
- `scale_call`: `v.scale!(k)` は v 自身を返し、v のメンバーを (x * k, y * k) に書き換える（ほかは変えない）

前提: Spinel モードでは途中の積と和が int64 に収まる。
-/

/-- `Vec` を定義した後のメソッド表（`Struct.new` が作るメソッドを含む）。 -/
abbrev methods : Methods := StructVec.«Vec».methodsIn []

theorem reader_x {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec" "x") [.ref "Vec" a] c st = (.ok (Env.lookup fs "@x"), st) :=
  struct_reader_call (x := "x") rfl hg

theorem reader_y {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec" "y") [.ref "Vec" a] c st = (.ok (Env.lookup fs "@y"), st) :=
  struct_reader_call (x := "y") rfl hg

/-- **`v.dot(w)` の仕様**: 内積 x1 * x2 + y1 * y2 を返す（状態は変えない）。 -/
theorem dot_call (a b : Nat) (fs gs : List (String × Value)) (x1 y1 x2 y2 : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hb : fieldsGet st.heap b = some gs)
    (hx1 : Env.lookup fs "@x" = .int x1) (hy1 : Env.lookup fs "@y" = .int y1)
    (hx2 : Env.lookup gs "@x" = .int x2) (hy2 : Env.lookup gs "@y" = .int y2)
    (h1 : Fits c.mode (x1 * x2)) (h2 : Fits c.mode (y1 * y2)) (h3 : Fits c.mode (x1 * x2 + y1 * y2)) :
    table methods (k + 2) (methodKey "Vec" "dot") [.ref "Vec" a, .ref "Vec" b] c st =
      (.ok (.int (x1 * x2 + y1 * y2)), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Vec" a), ("o", .ref "Vec" b)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hSe : S.env = [(selfKey, .ref "Vec" a), ("o", .ref "Vec" b)] := by rw [hS]
  have ra := reader_x (k := k) (c := c) (st := S) (hSh ▸ ha)
  have rb := reader_x (k := k) (c := c) (st := S) (hSh ▸ hb)
  have sa := reader_y (k := k) (c := c) (st := S) (hSh ▸ ha)
  have sb := reader_y (k := k) (c := c) (st := S) (hSh ▸ hb)
  refine table_call_pure S rfl rfl ?_ (by rw [hS]) hSh rfl
  have hS0 : ({ st with env := (List.zip (ClassMember.toMethod StructVec.Vec.name (.defn StructVec.Vec.dot)).params
      [.ref "Vec" a, .ref "Vec" b]) } : St) = S := by rw [hS]; rfl
  rw [hS0]
  show denote (table methods (k + 1)) StructVec.Vec.dot.body c S = _
  rw [StructVec.Code.Vec.dot_eq]
  have hself : selfVal c S = (.ok (.ref "Vec" a), S) := by simp [selfVal, evalSelf, hSe, liftE, selfKey]
  have ho : var "o" c S = (.ok (.ref "Vec" b), S) := by rw [var_run, hSe]; rfl
  simp only [StructVec.Code.Vec.dot, RubyM.bind_run, hself, ho, bindO_ok,
    dispatch_ref (cls := "Vec") (f := "x") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Vec") (f := "y") _ _ (by simp) (by simp) (by simp),
    ra, rb, sa, sb, hx1, hy1, hx2, hy2, binop_int, evalBinOp_mul h1, evalBinOp_mul h2, evalBinOp_add h3, liftE_ok]

theorem writer_x {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec" "x=") [.ref "Vec" a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.set fs "@x" v))) :=
  struct_writer_call (x := "x") rfl hg

theorem writer_y {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hg : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Vec" "y=") [.ref "Vec" a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.set fs "@y" v))) :=
  struct_writer_call (x := "y") rfl hg

/-- **`v.scale!(m)` の仕様**: v 自身を返し、v のメンバーを (x * m, y * m) に書き換える（ほかの番地・出力・ローカル変数は変えない）。 -/
theorem scale_call (a : Nat) (fs : List (String × Value)) (x y m : Int) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) (hx : Env.lookup fs "@x" = .int x) (hy : Env.lookup fs "@y" = .int y)
    (h1 : Fits c.mode (x * m)) (h2 : Fits c.mode (y * m)) :
    table methods (k + 2) (methodKey "Vec" "scale!") [.ref "Vec" a, .int m] c st =
      (.ok (.ref "Vec" a), st.setHeap a (.fields (Env.set (Env.set fs "@x" (.int (x * m))) "@y" (.int (y * m))))) := by
  have hlt : a < st.heap.length := fieldsGet_lt ha
  obtain ⟨fs1, hfs1⟩ : ∃ f, f = Env.set fs "@x" (.int (x * m)) := ⟨_, rfl⟩
  obtain ⟨fs2, hfs2⟩ : ∃ f, f = Env.set fs1 "@y" (.int (y * m)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Vec" a), ("k", .int m)] } := ⟨_, rfl⟩
  have hSe : S.env = [(selfKey, .ref "Vec" a), ("k", .int m)] := by rw [hS]
  have hSh : S.heap = st.heap := by rw [hS]
  have hS1h : (S.setHeap a (.fields fs1)).heap = st.heap.set a (.fields fs1) := by simp [St.setHeap, hSh]
  have hS1e : (S.setHeap a (.fields fs1)).env = S.env := rfl
  have hg1 : fieldsGet (S.setHeap a (.fields fs1)).heap a = some fs1 := by
    rw [hS1h]; exact fieldsGet_set_self hlt _
  have hy1 : Env.lookup fs1 "@y" = .int y := by
    rw [hfs1, Env.lookup_set_of_ne _ _ (by decide)]; exact hy
  have hself : ∀ T : St, T.env = S.env → selfVal c T = (.ok (.ref "Vec" a), T) := by
    intro T hT; simp [selfVal, evalSelf, hT, hSe, liftE, selfKey]
  have hk : ∀ T : St, T.env = S.env → var "k" c T = (.ok (.int m), T) := by
    intro T hT; rw [var_run, hT, hSe]; rfl
  have rx := reader_x (k := k) (c := c) (st := S) (hSh ▸ ha)
  have wx := writer_x (k := k) (c := c) (st := S) (v := .int (x * m)) (hSh ▸ ha)
  have ry := reader_y (k := k) (c := c) (st := S.setHeap a (.fields fs1)) hg1
  have wy := writer_y (k := k) (c := c) (st := S.setHeap a (.fields fs1)) (v := .int (y * m)) hg1
  rw [← hfs1] at wx
  rw [← hfs2] at wy
  have hS0 : ({ st with env := (List.zip (ClassMember.toMethod StructVec.Vec.name (.defn StructVec.Vec.«scale!»)).params
      [.ref "Vec" a, .int m]) } : St) = S := by rw [hS]; rfl
  rw [table_call (v := .ref "Vec" a) (st2 := (S.setHeap a (.fields fs1)).setHeap a (.fields fs2)) rfl rfl ?_ rfl]
  · rw [hS, hfs2, hfs1]; cases st; simp [St.setHeap]
  · rw [hS0]
    show denote (table methods (k + 1)) StructVec.Vec.«scale!».body c S = _
    rw [StructVec.Code.Vec.«scale!_eq»]
    simp only [StructVec.Code.Vec.«scale!», RubyM.bind_run, hself S rfl, hk S rfl, bindO_ok,
      dispatch_ref (cls := "Vec") (f := "x") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Vec") (f := "y") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Vec") (f := "x=") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Vec") (f := "y=") _ _ (by simp) (by simp) (by simp),
      rx, hx, binop_int, evalBinOp_mul h1, liftE_ok, wx, hself _ hS1e, ry, hy1, hk _ hS1e, evalBinOp_mul h2, wy]
    exact hself _ rfl

end SpinelSem.Specs.StructVec
