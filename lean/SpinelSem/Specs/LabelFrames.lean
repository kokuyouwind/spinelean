import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LabelFrames

/-!
# tests/programs/label_frames.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LabelFrames.Code.<メソッド名>`）と、
それが評価器と一致すること（`LabelFrames.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LabelFrames.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LabelFrames

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/label_frames.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LabelFrames.program =
      { stdout := ":b\n:cat\n:y\ntrue\n[\"red\", \"green blue \"]\n\".ab\\xFF\"\n\".ab\\xFF\"\n\"ab\"\n\".\\xFF\"\ncomparison of Integer with :b failed\ncan't modify frozen String: \"ab\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 記号を範囲に収める

`shelf` は `name.clamp(:b, :y)`、`shelved?` は `name.between?(:b, :y)`。どの Symbol を渡しても、次が成り立つことを示す。

- `shelved_sym`: `shelved?` は、名前の順（文字の番号の辞書順）で `:b` から `:y` までにあるかを返す
- `shelf_sym`: `shelf` は、`:b` より前なら `:b`、`:y` より後なら `:y`、そうでなければ同じ Symbol を返す
- `shelf_shelved`: `shelf` の結果に `shelved?` を聞けば、いつも true

どれも、どの状態から呼んでも成り立ち、状態を変えない。両モードで同じ。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [LabelFrames.«stamp», LabelFrames.«fields», LabelFrames.«shelved?», LabelFrames.«shelf», LabelFrames.«__sr_split_limit»,
    LabelFrames.«__sr_dup_of», LabelFrames.«__sr_clamp_text», LabelFrames.«__sr_clamp»]

/-- `:b` から `:y` までに収めた名前。 -/
def shelfOf (s : String) : String :=
  if charsCmp s.toList ['b'] < 0 then "b" else if 0 < charsCmp s.toList ['y'] then "y" else s

/-- 比べた結果が 0 なら、同じ文字の並び。 -/
theorem eq_of_charsCmp : ∀ {u v : List Char}, charsCmp u v = 0 → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [charsCmp] at h
  | _ :: _, [], h => by simp [charsCmp] at h
  | a :: u, b :: v, h => by
    simp only [charsCmp] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rw [eq_of_charsCmp h, Char.toNat_inj.mp (by omega : a.toNat = b.toNat)]

/-- Symbol の `between?(:b, :y)`。 -/
theorem dispatch_between (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.sym s) "between?" [.sym "b", .sym "y"] c st =
      (.ok (.bool (decide (0 ≤ charsCmp s.toList ['b'] ∧ charsCmp s.toList ['y'] ≤ 0))), st) := by
  have hu : "between?" ∈ strUtf8Names := by decide
  simp [dispatch, dispatchO, primSendO, runtimeName, evalSend, liftE, evalSendMore, reSymNames, symQueryNames, symSendMore, strSendMore, hu]
  exact Bool.decide_and _ _

/-- Symbol の `clamp(:b, :y)`。 -/
theorem dispatch_clamp (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.sym s) "clamp" [.sym "b", .sym "y"] c st = (.ok (.sym (shelfOf s)), st) := by
  have hu : "clamp" ∈ strUtf8Names := by decide
  have hby : charsCmp ['b'] ['y'] = -1 := by decide
  have hy : charsCmp s.toList ['b'] = 0 → ¬ 0 < charsCmp s.toList ['y'] := by
    intro h; rw [eq_of_charsCmp h]; decide
  unfold shelfOf
  simp [dispatch, dispatchO, primSendO, runtimeName, evalSend, liftE, evalSendMore, reSymNames, symQueryNames, symSendMore, strSendMore, strClampMixE, hu, hby, Except.bind, bind, pure, Except.pure]
  by_cases h0 : charsCmp s.toList ['b'] = 0
  · simp [h0, hy h0]
  · by_cases h1 : charsCmp s.toList ['b'] < 0
    · simp [h0, h1]
    · by_cases h2 : 0 < charsCmp s.toList ['y'] <;> simp [h0, h1, h2]

/-- 書き換えで入った `__sr_clamp` は、Symbol なら組み込みの `clamp` を呼ぶ。 -/
theorem clamp_run (k : Nat) (c : Ctx) (st : St) (s : String) :
    table methods (k + 1) "__sr_clamp" [.sym s, .sym "b", .sym "y"] c st = (.ok (.sym (shelfOf s)), st) := by
  have hs : ∀ (h : Heap) (x : String), isAVH h (.sym x) "String" = false := fun _ _ => rfl
  rw [table_call_ret (m := LabelFrames.«__sr_clamp») (v := .sym (shelfOf s)) (st2 := { st with env := [("x", .sym s), ("a", .sym "b"), ("b", .sym "y")] }) rfl rfl]
  rw [LabelFrames.Code.«__sr_clamp_eq»]
  simp [LabelFrames.Code.«__sr_clamp», LabelFrames.«__sr_clamp», rubym, hs, andM, orM, isAM, returnM, Env.lookup_cons, dispatch_clamp]
  rfl

/-- **`shelf(s)` は、`s` を `:b` から `:y` までに収めた Symbol を返し、状態を変えない。** -/
theorem shelf_sym (k : Nat) (c : Ctx) (st : St) (s : String) :
    table methods (k + 2) "shelf" [.sym s] c st = (.ok (.sym (shelfOf s)), st) := by
  refine table_call_pure (m := LabelFrames.«shelf») { st with env := [("name", .sym s)] } rfl rfl ?_ rfl
  rw [LabelFrames.Code.«shelf_eq»]
  simp [LabelFrames.Code.«shelf», LabelFrames.«shelf», rubym, symLit, clamp_run, Env.lookup_cons]

/-- **`shelved?(s)` は、`s` が名前の順で `:b` から `:y` までにあるかを返し、状態を変えない。** -/
theorem shelved_sym (k : Nat) (c : Ctx) (st : St) (s : String) :
    table methods (k + 1) "shelved?" [.sym s] c st =
      (.ok (.bool (decide (0 ≤ charsCmp s.toList ['b'] ∧ charsCmp s.toList ['y'] ≤ 0))), st) := by
  refine table_call_pure (m := LabelFrames.«shelved?») { st with env := [("name", .sym s)] } rfl rfl ?_ rfl
  rw [LabelFrames.Code.«shelved?_eq»]
  simp only [LabelFrames.Code.«shelved?», LabelFrames.«shelved?», rubym, symLit]
  simp [rubym, dispatch_between]

/-- **`shelf(s)` の結果に `shelved?` を聞けば、いつも true。** -/
theorem shelf_shelved (k : Nat) (c : Ctx) (st : St) (s : String) :
    table methods (k + 1) "shelved?" [.sym (shelfOf s)] c st = (.ok (.bool true), st) := by
  rw [shelved_sym]
  congr 3
  unfold shelfOf
  split
  · decide
  · split
    · decide
    · exact decide_eq_true ⟨by omega, by omega⟩

end SpinelSem.Specs.LabelFrames
