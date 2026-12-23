import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SplatClamp
import SpinelSem.HeapLemmas
import SpinelSem.KernelConvLemmas

/-!
# tests/programs/splat_clamp.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SplatClamp.Code.<メソッド名>`）と、
それが評価器と一致すること（`SplatClamp.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SplatClamp.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SplatClamp

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/splat_clamp.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SplatClamp.program =
      { stdout := "10\n0\n7\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 配列を `*` で引数に並べる呼び出し

`clamp(x, *limits)` は、読む前の書き換え（`harness/source_rewrite_splat.rb`、docs/decisions/2026-12-23-splat-arguments.md）で、
`limits` の要素の数で場合分けした `clamp(x, t[0], t[1])` などになる。`limits` が2つの整数の配列なら、`clamp_in(x, limits)` が
`clamp(x, lo, hi)` と同じ値を返し、状態を変えないことを示す。x・lo・hi はどの整数でもよい。
-/

/-- トップレベルの文の時点のメソッド表。 -/
abbrev methods : Methods := [SplatClamp.«clamp_in», SplatClamp.«clamp»]

/-- `clamp(x, lo, hi)` は、x を lo 以上 hi 以下に収めた値（lo が hi より大きいときは、x < lo なら lo、そうでなければ hi か x）。 -/
def clampSpec (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x

theorem clamp_run (x lo hi : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "clamp" [.int x, .int lo, .int hi] c st = (.ok (.int (clampSpec x lo hi)), st) := by
  refine table_call_pure { st with env := [("x", .int x), ("lo", .int lo), ("hi", .int hi)] } (m := SplatClamp.«clamp») rfl rfl ?_ rfl
  show denote (table methods k) SplatClamp.«clamp».body c { st with env := [("x", .int x), ("lo", .int lo), ("hi", .int hi)] } = _
  rw [SplatClamp.Code.«clamp_eq»]
  by_cases h1 : x < lo <;> by_cases h2 : x > hi <;> simp [rubym, SplatClamp.Code.«clamp», clampSpec, h1, h2]

/-- **`limits` が `[lo, hi]` なら、`clamp_in(x, limits)` は x を lo 以上 hi 以下に収めた値を返す**（状態は変えない）。 -/
theorem clamp_in_run (x lo hi : Int) (a : Nat) (k : Nat) (c : Ctx) (st : St)
    (h : arrGet st.heap a = some [.int lo, .int hi]) :
    table methods (k + 2) "clamp_in" [.int x, .ref "Array" a] c st = (.ok (.int (clampSpec x lo hi)), st) := by
  refine table_call_pure { st with env := [("__sr_1", .ref "Array" a), ("x", .int x), ("limits", .ref "Array" a)] }
    (m := SplatClamp.«clamp_in») rfl rfl ?_ rfl
  show denote (table methods (k + 1)) SplatClamp.«clamp_in».body c { st with env := [("x", .int x), ("limits", .ref "Array" a)] } = _
  rw [SplatClamp.Code.«clamp_in_eq»]
  have hconv : ∀ st' : St, dispatch (table methods (k + 1)) .nil "%conv" [.str "Array", .ref "Array" a] c st' = (.ok (.ref "Array" a), st') :=
    fun st' => dispatchO_array_ary _ _ a st'
  have hsize : ∀ st' : St, st'.heap = st.heap → dispatch (table methods (k + 1)) (.ref "Array" a) "size" [] c st' = (.ok (.int 2), st') :=
    fun st' hs => by rw [dispatch_array]; exact arr_size_run hs h
  have h0 : ∀ st' : St, st'.heap = st.heap → dispatch (table methods (k + 1)) (.ref "Array" a) "[]" [.int 0] c st' = (.ok (.int lo), st') :=
    fun st' hs => by rw [dispatch_array]; exact arr_index_run hs h 0
  have h1 : ∀ st' : St, st'.heap = st.heap → dispatch (table methods (k + 1)) (.ref "Array" a) "[]" [.int 1] c st' = (.ok (.int hi), st') :=
    fun st' hs => by rw [dispatch_array]; exact arr_index_run hs h 1
  simp [rubym, SplatClamp.Code.«clamp_in», hconv, hsize, h0, h1, clamp_run, Env.set]

end SpinelSem.Specs.SplatClamp
