import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RectNamespace

/-!
# tests/programs/rect_namespace.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RectNamespace.Code.<メソッド名>`）と、
それが評価器と一致すること（`RectNamespace.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RectNamespace.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RectNamespace

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rect_namespace.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RectNamespace.program =
      { stdout := "600\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/
/-!
### モジュールの中のクラス

`Geometry::Rect` は、読む前の書き換え（`harness/source_rewrite_namespaces.rb`、docs/decisions/2026-12-23-module-rewrite.md）で
トップレベルのクラス `Geometry__sr_Rect` になり、後の `class Geometry::Rect` で足した `area` も同じクラスに入る。

- `area_call`: `r.area` は幅と高さの積
- `scale_call`: `Geometry.scale(r, n)` は、幅と高さがどちらも n 倍の Rect
- `scale_area`: n 倍に広げると、面積は n * n 倍になる

前提: Spinel モードでは、計算する積が int64 に収まる。
-/

/-- クラスとモジュールを定義した後のメソッド表。 -/
abbrev methods : Methods :=
  RectNamespace.«Geometry__sr_Rect».methodsIn (RectNamespace.«Geometry».methodsIn []) ++ RectNamespace.«Geometry».methodsIn []

/-- `Geometry::Rect.new(w, h)` の値。 -/
def rect (w h : Int) : Value := .obj "Geometry__sr_Rect" [("@h", .int h), ("@w", .int w)]

/-- `Geometry::Rect.new(w, h)` は、`@w` が w、`@h` が h の値を返す（状態は変えない）。 -/
theorem rect_new (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) "Geometry__sr_Rect" [.int w, .int h] c st = (.ok (rect w h), st) := by
  refine newObj_of_body' (m := RectNamespace.Geometry__sr_Rect.«initialize») rfl rfl rfl ?_
  rw [RectNamespace.Code.Geometry__sr_Rect.«initialize_eq»]
  simp [RectNamespace.Code.Geometry__sr_Rect.«initialize», RectNamespace.Geometry__sr_Rect.«initialize», rubym, ctorKey, ivarSet,
    ivarSetO, curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- `r.w` は幅（状態は変えない）。 -/
theorem rect_w (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table methods (k + 1)) (rect w h) "w" [] c st = (.ok (.int w), st) := by
  have := dispatch_reader (ms := methods) (k := k) (cls := "Geometry__sr_Rect") (x := "w")
    (fs := [("@h", .int h), ("@w", .int w)]) (c := c) (st := st) (eq_false (by decide)) rfl
  simpa [rect, Env.lookup, List.lookup] using this

/-- `r.h` は高さ（状態は変えない）。 -/
theorem rect_h (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    dispatch (table methods (k + 1)) (rect w h) "h" [] c st = (.ok (.int h), st) := by
  have := dispatch_reader (ms := methods) (k := k) (cls := "Geometry__sr_Rect") (x := "h")
    (fs := [("@h", .int h), ("@w", .int w)]) (c := c) (st := st) (eq_false (by decide)) rfl
  simpa [rect, Env.lookup, List.lookup] using this

/-- **`r.area` は幅と高さの積**（状態は変えない）。 -/
theorem area_call (w h : Int) (k : Nat) (c : Ctx) (st : St) (hf : Fits c.mode (w * h)) :
    table methods (k + 1) (methodKey "Geometry__sr_Rect" "area") [rect w h] c st = (.ok (.int (w * h)), st) := by
  refine table_call_pure { st with env := [(selfKey, rect w h)] }
    (m := ClassMember.toMethod "Geometry__sr_Rect" (.defn RectNamespace.Geometry__sr_Rect.«area»)) rfl rfl ?_ rfl
  show denote (table methods k) RectNamespace.Geometry__sr_Rect.«area».body c { st with env := [(selfKey, rect w h)] } = _
  rw [RectNamespace.Code.Geometry__sr_Rect.«area_eq»]
  have hc : curFields ({ st with env := [(selfKey, rect w h)] } : St).env = some [("@h", .int h), ("@w", .int w)] := by
    simp [curFields, rect, List.lookup, ctorKey, selfKey]
  simp only [RectNamespace.Code.Geometry__sr_Rect.«area», RubyM.bind_run, ivar_run_of _ hc, bindO_ok]
  simp [Env.lookup, List.lookup, binop_int, evalBinOp_mul hf, liftE]

/-- **`Geometry.scale(r, n)` は、幅と高さがどちらも n 倍の Rect**（状態は変えない）。 -/
theorem scale_call (w h n : Int) (k : Nat) (c : Ctx) (st : St) (hw : Fits c.mode (w * n)) (hh : Fits c.mode (h * n)) :
    table methods (k + 2) "Geometry.scale" [rect w h, .int n] c st = (.ok (rect (w * n) (h * n)), st) := by
  refine table_call_pure { st with env := [("r", rect w h), ("k", .int n)] }
    (m := { RectNamespace.Geometry.«self.scale» with name := "Geometry.scale" }) rfl rfl ?_ rfl
  show denote (table methods (k + 1)) RectNamespace.Geometry.«self.scale».body c
    { st with env := [("r", rect w h), ("k", .int n)] } = _
  rw [RectNamespace.Code.Geometry.«self.scale_eq»]
  simp only [RectNamespace.Code.Geometry.«self.scale», RubyM.bind_run, var_run, bindO_ok,
    show Env.lookup [("r", rect w h), ("k", .int n)] "r" = rect w h from rfl,
    show Env.lookup [("r", rect w h), ("k", .int n)] "k" = .int n from rfl,
    rect_w, rect_h, binop_int, evalBinOp_mul hw, evalBinOp_mul hh, liftE, rect_new]

/-- **n 倍に広げると、面積は n * n 倍になる**: `Geometry.scale(r, n)` の結果の `area` は、元の幅と高さの積の n * n 倍。 -/
theorem scale_area (w h n : Int) (k : Nat) (c : Ctx) (st : St) (hw : Fits c.mode (w * n)) (hh : Fits c.mode (h * n))
    (ha : Fits c.mode (w * n * (h * n))) :
    ∃ r, table methods (k + 2) "Geometry.scale" [rect w h, .int n] c st = (.ok r, st) ∧
      table methods (k + 1) (methodKey "Geometry__sr_Rect" "area") [r] c st = (.ok (.int (w * h * (n * n))), st) := by
  refine ⟨_, scale_call w h n k c st hw hh, ?_⟩
  rw [area_call _ _ k c st ha, show w * n * (h * n) = w * h * (n * n) by ac_rfl]

end SpinelSem.Specs.RectNamespace

