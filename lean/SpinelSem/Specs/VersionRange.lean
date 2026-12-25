import SpinelSem.SpecSupport
import SpinelSem.FromRuby.VersionRange
import SpinelSem.ObjectLemmas
import SpinelSem.SortBlockLemmas
import SpinelSem.KernelRfl
import SpinelSem.ExcLemmas

/-!
# tests/programs/version_range.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`VersionRange.Code.<メソッド名>`）と、
それが評価器と一致すること（`VersionRange.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/VersionRange.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.VersionRange

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/version_range.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel VersionRange.program =
      { stdout := "true\ntrue\nfalse\n[v2, v3, v4, v5]\n[2, 3, 4]\nv2..\nv5\nv5\n[\"ax\", \"ay\", \"az\"]\ntrue\nfalse\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 端がオブジェクトの Range

`low..high` は、読む前の書き換え（`harness/source_rewrite_range_values.rb`、docs/decisions/2026-12-25-range-values.md）で、Range のメソッドを
Ruby で書いたクラス `Range__sr_v` のオブジェクトになる。

- `version_cmp`: `Version#<=>` は、番号の大小を返す
- `supported_call`: `supported?(version, low, high)` は、番号が `low` 以上 `high` 以下のときだけ true。`low` が `high` より大きくても
  例外にならず、いつも false

前提: `Version` がこのファイルで Range の代わりのクラスを継承していないヒープ（`hc`。プログラムの始めのヒープなら成り立つ。`supported_start`）。
整数の大きさにも、モードにもよらない。
-/

/-- 番号が `n` のバージョン。 -/
abbrev version (n : Int) : Value := .obj "Version" [("@number", .int n)]

/-- `a..b` のオブジェクト。 -/
abbrev versions (a b : Int) : Value := .obj "Range__sr_v" [("@x", .bool false), ("@b", version b), ("@a", version a)]

/-- `supported?` を呼ぶときのメソッド表。 -/
abbrev methods : Methods :=
  VersionRange.«supported?» :: (VersionRange.«Version».methodsIn [] ++ VersionRange.«__sr_range» :: VersionRange.«Range__sr_v».methodsIn [])

/-- ローカル変数の名前は、`self` の名前と重ならない。 -/
theorem ne_self {x : String} (h : x ∈ ["other", "a", "b", "c", "v", "x", "m", "n"]) : (x = selfKey) = False := by
  simp at h; rcases h with h | h | h | h | h | h | h | h <;> simp [h, selfKey]

/-- バージョンは、組み込みのクラスの値ではない。 -/
theorem version_not (h : Heap) (n : Int) {cls : String} (hc : cls ∈ ["NilClass", "Integer", "Float", "String", "Range", "Numeric"]) :
    isAVH h (version n) cls = false := by
  simp at hc; rcases hc with e | e | e | e | e | e <;> subst e <;> rfl

theorem version_not' (n : Int) {cls : String} (hc : cls ∈ ["NilClass", "Integer", "Float", "String", "Range"]) :
    isAV (version n) cls = false := by
  simp at hc; rcases hc with e | e | e | e | e <;> subst e <;> rfl

/-- 整数は nil ではない。 -/
theorem int_not_nil (h : Heap) (n : Int) : isAVH h (.int n) "NilClass" = false := rfl

theorem number_call (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Version" "number") [version n] c st = (.ok (.int n), st) :=
  table_call_pure { st with env := [(selfKey, version n)] } (m := ClassMember.toMethod "Version" (.reader "number")) (by kernel_rfl) rfl rfl rfl

/-- **`Version#<=>` の仕様**: 番号の大小（-1・0・1）を返す。 -/
theorem version_cmp (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 2) (methodKey "Version" "<=>") [version a, version b] c st = (.ok (.int (intCmp a b)), st) := by
  let S : St := { st with env := [(selfKey, version a), ("other", version b)] }
  refine table_call_pure S (m := ClassMember.toMethod "Version" (.defn VersionRange.Version.«<=>»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) VersionRange.Version.«<=>».body c S = _
  rw [VersionRange.Code.Version.«<=>_eq»]
  have ha := number_call a k c S
  have hb := number_call b k c S
  simp [VersionRange.Code.Version.«<=>», rubym, S, selfVal, evalSelf, dispatch_obj] at ha hb ⊢
  simp [ha, hb, rubym, dispatch_obj, dispatch_int_cmp, ne_self]

/-- `__sr_compare` は、端の `<=>` を呼ぶ。 -/
theorem compare_call (self : Value) (a b : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 3) (methodKey "Range__sr_v" "__sr_compare") [self, version a, version b] c st = (.ok (.int (intCmp a b)), st) := by
  let S : St := { st with env := [(selfKey, self), ("a", version a), ("b", version b)] }
  refine table_call_pure S (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«__sr_compare»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 2)) VersionRange.Range__sr_v.«__sr_compare».body c S = _
  rw [VersionRange.Code.Range__sr_v.«__sr_compare_eq»]
  have h := version_cmp a b k c S
  simp [VersionRange.Code.Range__sr_v.«__sr_compare», rubym, S, andM, isAM_run, version_not, dispatch_obj, ne_self] at h ⊢
  simp [h, rubym]

theorem less_call (lo hi a b : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 4) (methodKey "Range__sr_v" "__sr_less") [versions lo hi, version a, version b] c st = (.ok (.int (intCmp a b)), st) := by
  let S : St := { st with env := [(selfKey, versions lo hi), ("a", version a), ("b", version b)] }
  refine table_call_pure { S with env := S.env.set "c" (.int (intCmp a b)) } (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«__sr_less»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 3)) VersionRange.Range__sr_v.«__sr_less».body c S = _
  rw [VersionRange.Code.Range__sr_v.«__sr_less_eq»]
  have h := compare_call (versions lo hi) a b k c S
  simp [VersionRange.Code.Range__sr_v.«__sr_less», rubym, S, selfVal, evalSelf, dispatch_obj, ne_self] at h ⊢
  simp [h, rubym, int_not_nil]

/-- 引数が1つのメソッドの中で読む、Range のオブジェクトのインスタンス変数。 -/
theorem range_ivar (lo hi : Int) (x : String) (v : Value) (c : Ctx) (st : St) :
    ivar x c { st with env := [(selfKey, versions lo hi), ("v", v)] } =
      (.ok (Env.lookup [("@x", .bool false), ("@b", version hi), ("@a", version lo)] x), { st with env := [(selfKey, versions lo hi), ("v", v)] }) :=
  ivarO_of_curFields (curFields_self "Range__sr_v" _ (by simp [List.lookup, ctorKey])) x

theorem intCmp_le (a b : Int) : (intCmp a b ≤ 0) = (a ≤ b) := by
  unfold intCmp; split
  · simp; omega
  · split <;> simp <;> omega

/-- `__sr_inside`（端の内側か）の本体の結果。 -/
theorem inside_body (lo hi v : Int) (k : Nat) (c : Ctx) (st : St) :
    denote (table methods (k + 4)) VersionRange.Range__sr_v.«__sr_inside».body c { st with env := [(selfKey, versions lo hi), ("v", version v)] } =
      if lo ≤ v then (.ok (.bool (v ≤ hi)), { st with env := [(selfKey, versions lo hi), ("v", version v)] })
      else (.error (.ret (.bool false)), { st with env := [(selfKey, versions lo hi), ("v", version v)] }) := by
  let S : St := { st with env := [(selfKey, versions lo hi), ("v", version v)] }
  rw [VersionRange.Code.Range__sr_v.«__sr_inside_eq»]
  have hl := less_call lo hi lo v k c S
  have hh := less_call lo hi v hi k c S
  have ha : ivar "@a" c S = (.ok (version lo), S) := range_ivar lo hi "@a" (version v) c st
  have hb : ivar "@b" c S = (.ok (version hi), S) := range_ivar lo hi "@b" (version v) c st
  have hx : ivar "@x" c S = (.ok (.bool false), S) := range_ivar lo hi "@x" (version v) c st
  simp [VersionRange.Code.Range__sr_v.«__sr_inside», rubym, S, selfVal, evalSelf, orM, isAM_run] at hl hh ha hb hx ⊢
  simp [hl, hh, ha, hb, hx, rubym, version_not, dispatch_obj, ne_self, binopM_int, evalBinOp_le, liftE, intCmp_le]
  by_cases h : lo ≤ v <;> simp [h, returnM, RubyM.throw, bindO]

/-- `__sr_inside` は、番号が端の間にあるかを返す。 -/
theorem inside_call (lo hi v : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 5) (methodKey "Range__sr_v" "__sr_inside") [versions lo hi, version v] c st = (.ok (.bool (lo ≤ v && v ≤ hi)), st) := by
  have hb := inside_body lo hi v k c st
  by_cases h : lo ≤ v <;> simp only [h, ite_true, ite_false] at hb
  · simpa [h] using table_call_pure _ (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«__sr_inside»)) (vs := [versions lo hi, version v]) (by kernel_rfl) rfl hb rfl
  · simpa [h] using table_call_ret (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«__sr_inside»)) (vs := [versions lo hi, version v]) (by kernel_rfl) rfl hb

/-- **`cover?` の仕様**（端がバージョンの Range）: 番号が端の間にあるかを返す。 -/
theorem cover_call (lo hi v : Int) (k : Nat) (c : Ctx) (st : St) (hc : isAVH st.heap (version v) "Range__sr_v" = false) :
    table methods (k + 6) (methodKey "Range__sr_v" "cover?") [versions lo hi, version v] c st = (.ok (.bool (lo ≤ v && v ≤ hi)), st) := by
  let S : St := { st with env := [(selfKey, versions lo hi), ("v", version v)] }
  refine table_call_pure S (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«cover?»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 5)) VersionRange.Range__sr_v.«cover?».body c S = _
  rw [VersionRange.Code.Range__sr_v.«cover?_eq»]
  have h := inside_call lo hi v k c S
  simp [VersionRange.Code.Range__sr_v.«cover?», rubym, S, selfVal, evalSelf, orM, isAM_run, version_not, dispatch_obj, ne_self, hc] at h ⊢
  simp [h, rubym]

/-- `Range__sr_v.new(low, high, false)` -/
theorem new_range (lo hi : Int) (k : Nat) (c : Ctx) (st : St) :
    newObj (table methods (k + 1)) "Range__sr_v" [version lo, version hi, .bool false] c st = (.ok (versions lo hi), st) := by
  refine newObj_of_body' (ms := methods) (cls := "Range__sr_v") (m := VersionRange.Range__sr_v.«initialize») (by kernel_rfl) rfl rfl ?_
  rw [VersionRange.Code.Range__sr_v.«initialize_eq»]
  simp [VersionRange.Code.Range__sr_v.«initialize», VersionRange.Range__sr_v.«initialize», rubym, ctorKey, ivarSet, ivarSetO, curRef, setIvar, Env.set, Env.put, List.lookup]
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- 作った Range の検査は、比べられる端なら何も変えない。 -/
theorem made_call (lo hi : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 4) (methodKey "Range__sr_v" "__sr_made") [versions lo hi] c st = (.ok (versions lo hi), st) := by
  let S : St := { st with env := [(selfKey, versions lo hi)] }
  refine table_call_pure S (m := ClassMember.toMethod "Range__sr_v" (.defn VersionRange.Range__sr_v.«__sr_made»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 3)) VersionRange.Range__sr_v.«__sr_made».body c S = _
  rw [VersionRange.Code.Range__sr_v.«__sr_made_eq»]
  have h := compare_call (versions lo hi) lo hi k c S
  have hf : curFields S.env = some [("@x", .bool false), ("@b", version hi), ("@a", version lo)] :=
    curFields_self "Range__sr_v" _ (by simp [List.lookup])
  have ha : ivar "@a" c S = (.ok (version lo), S) := ivarO_of_curFields hf "@a"
  have hb : ivar "@b" c S = (.ok (version hi), S) := ivarO_of_curFields hf "@b"
  simp [VersionRange.Code.Range__sr_v.«__sr_made», rubym, S, selfVal, evalSelf, andM, isAM_run] at h ha hb ⊢
  simp [h, ha, hb, rubym, version_not, int_not_nil, dispatch_obj, liftE]

/-- `low..high` は、両端を持つ Range のオブジェクトになる。`low` が `high` より大きくてもよい。 -/
theorem range_call (lo hi : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 5) "__sr_range" [version lo, version hi, .bool false] c st = (.ok (versions lo hi), st) := by
  let S : St := { st with env := [("a", version lo), ("b", version hi), ("x", .bool false)] }
  let T : St := { S with env := (S.env.set "m" (.bool false)).set "n" (.bool false) }
  refine table_call_pure T (m := VersionRange.«__sr_range») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 4)) VersionRange.«__sr_range».body c S = _
  rw [VersionRange.Code.«__sr_range_eq»]
  have h := made_call lo hi k c T
  have hn := new_range lo hi (k + 3) c T
  simp [VersionRange.Code.«__sr_range», rubym, S, T, orM, andM, isAM_run, version_not, version_not', Env.set] at h hn ⊢
  simp [h, hn, rubym, dispatch_obj]

/-- **supported? の仕様**: 番号が `low` 以上 `high` 以下のときだけ true を返し、何も変えない。 -/
theorem supported_call (v lo hi : Int) (k : Nat) (c : Ctx) (st : St) (hc : isAVH st.heap (version v) "Range__sr_v" = false) :
    table methods (k + 7) "supported?" [version v, version lo, version hi] c st = (.ok (.bool (lo ≤ v && v ≤ hi)), st) := by
  let S : St := { st with env := [("version", version v), ("low", version lo), ("high", version hi)] }
  refine table_call_pure S (m := VersionRange.«supported?») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 6)) VersionRange.«supported?».body c S = _
  rw [VersionRange.Code.«supported?_eq»]
  have hr := range_call lo hi (k + 1) c S
  have hv := cover_call lo hi v k c S hc
  simp [VersionRange.Code.«supported?», rubym, S] at hr hv ⊢
  simp [hr, hv, rubym, dispatch_obj]

/-- プログラムの始めのヒープでの `supported_call`。 -/
theorem supported_start (v lo hi : Int) (k : Nat) (c : Ctx) :
    table methods (k + 7) "supported?" [version v, version lo, version hi] c { env := [], out := [] } =
      (.ok (.bool (lo ≤ v && v ≤ hi)), { env := [], out := [] }) := supported_call v lo hi k c _ rfl

end SpinelSem.Specs.VersionRange
