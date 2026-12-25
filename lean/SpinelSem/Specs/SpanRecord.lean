import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SpanRecord
import SpinelSem.HeapLemmas

/-!
# tests/programs/span_record.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SpanRecord.Code.<メソッド名>`）と、
それが評価器と一致すること（`SpanRecord.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SpanRecord.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SpanRecord

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/span_record.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SpanRecord.program =
      { stdout := "7\n15\n12\nspan: [3, 15]\n#<struct Span low=3, high=15>\ntrue\n{low: 3, high: 15}\n18\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Struct を継承したクラスの new で作る Struct

docs/decisions/2026-12-25-struct-classes.md。`Record < Struct` の `Record.new(:low, :high) do … end` は、読む前の書き換えで、
`Record` の子のふつうのクラス `Span` になる。メンバーの値は、インスタンス変数 `@low`・`@high` にある。

- `width_call`: `s.width` は `high - low` で、何も変えない
- `stretch_call`: `s.stretch(n)` は `high` に n を足して s そのものを返す。`low` もほかのオブジェクトも変えない
- `width_stretch`: `s.stretch(n)` の後の `s.width` は、前の幅に n を足したもの
-/

/-- ファイルのクラスを全部定義した後のメソッド表。 -/
abbrev methods : Methods :=
  let ms := SpanRecord.«Struct__sr_base».methodsIn []
  let ms := SpanRecord.«Record».methodsIn (SpanRecord.«__sr_struct_texts» :: SpanRecord.«__sr_struct_text» :: ms) ++ SpanRecord.«__sr_struct_texts» :: SpanRecord.«__sr_struct_text» :: ms
  SpanRecord.«Span».methodsIn ms ++ ms

/-- 番地 `a` に、メンバーが `l` と `h` の `Span` がある。 -/
def IsSpan (hp : Heap) (a : Nat) (l h : Int) : Prop :=
  ∃ fs, fieldsGet hp a = some fs ∧ Env.lookup fs "@low" = .int l ∧ Env.lookup fs "@high" = .int h

/-- メンバーを読むメソッド `s.low`・`s.high`。 -/
theorem read_call (x : String) (hx : x = "low" ∨ x = "high") (a : Nat) (fs : List (String × Value)) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Span" x) [.ref "Span" a] c st = (.ok (Env.lookup fs ("@" ++ x)), st) := by
  refine table_call_pure (m := ClassMember.toMethod "Span" (.reader x)) { st with env := [(selfKey, .ref "Span" a)] }
    (by rcases hx with rfl | rfl <;> with_unfolding_all rfl) rfl ?_ rfl rfl
  show ivarO { st with env := [(selfKey, .ref "Span" a)] } ("@" ++ x) = _
  exact ivarO_ref (st := { st with env := [(selfKey, .ref "Span" a)] }) rfl ha _

/-- `s.f(…)` は、クラスのメソッドの呼び出し。 -/
theorem call_run (a : Nat) (f : String) (vs : List Value) (call : Callee) (c : Ctx) (st : St)
    (hf : f = "low" ∨ f = "high" ∨ f = "high=") :
    dispatch call (.ref "Span" a) f vs c st = call (methodKey "Span" f) (.ref "Span" a :: vs) c st := by
  rcases hf with rfl | rfl | rfl <;> rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]

/-- **width の仕様**: `s.width` は `high - low` で、状態を変えない（Spinel モードでは差が 64 ビットに収まるとき）。 -/
theorem width_call (a : Nat) (l h : Int) (k : Nat) (c : Ctx) (st : St) (hs : IsSpan st.heap a l h) (hm : Fits c.mode (h - l)) :
    table methods (k + 2) (methodKey "Span" "width") [.ref "Span" a] c st = (.ok (.int (h - l)), st) := by
  obtain ⟨fs, ha, hl, hh⟩ := hs
  let S : St := { st with env := [(selfKey, .ref "Span" a)] }
  refine table_call_pure (m := ClassMember.toMethod "Span" (.defn SpanRecord.Span.«width»)) S (by with_unfolding_all rfl) rfl ?_ rfl rfl
  show denote (table methods (k + 1)) SpanRecord.Span.«width».body c S = _
  rw [SpanRecord.Code.Span.«width_eq»]
  have hv : selfVal c S = (.ok (.ref "Span" a), S) := by simp [S, selfVal, evalSelf, liftE, List.lookup, selfKey]
  have h1 := read_call "high" (.inr rfl) a fs k c S ha
  have h2 := read_call "low" (.inl rfl) a fs k c S ha
  rw [show "@" ++ "high" = "@high" from rfl, hh] at h1
  rw [show "@" ++ "low" = "@low" from rfl, hl] at h2
  simp [SpanRecord.Code.Span.«width», RubyM.bind_run, hv, h1, h2, call_run, binop_int, evalBinOp_sub hm, liftE_ok]

/-- メンバーに書くメソッド `s.high = v`。 -/
theorem write_call (a : Nat) (fs : List (String × Value)) (v : Value) (k : Nat) (c : Ctx) (st : St)
    (ha : fieldsGet st.heap a = some fs) :
    table methods (k + 1) (methodKey "Span" "high=") [.ref "Span" a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.ivarUpd fs "@high" v))) := by
  let S : St := { st with env := [(selfKey, .ref "Span" a), (writerArg, v)] }
  refine (table_call (m := ClassMember.toMethod "Span" (.writer "high")) (st2 := S.setHeap a (.fields (Env.ivarUpd fs "@high" v)))
    (by with_unfolding_all rfl) rfl ?_).trans rfl
  show denote (table methods k) (.ivarSet "@high" (.var writerArg)) c S = _
  have hv : Env.lookup S.env writerArg = v := rfl
  simp only [denote, RubyM.bind_run, var_run, hv, bindO_ok]
  exact ivarSetO_ref (st := S) rfl ha "@high" v

/-- **stretch の仕様**: `s.stretch(n)` は `high` に n を足して、s そのものを返す。変わるのは s だけで、`low` は元のまま
（Spinel モードでは和が 64 ビットに収まるとき）。 -/
theorem stretch_call (a : Nat) (l h n : Int) (k : Nat) (c : Ctx) (st : St) (hs : IsSpan st.heap a l h) (hm : Fits c.mode (h + n)) :
    ∃ o, table methods (k + 2) (methodKey "Span" "stretch") [.ref "Span" a, .int n] c st = (.ok (.ref "Span" a), st.setHeap a o) ∧
      IsSpan (st.setHeap a o).heap a l (h + n) := by
  obtain ⟨fs, ha, hl, hh⟩ := hs
  let S : St := { st with env := [(selfKey, .ref "Span" a), ("n", .int n)] }
  let o : HeapObj := .fields (Env.ivarUpd fs "@high" (.int (h + n)))
  refine ⟨o, ?_, _, fieldsGet_set_self (fieldsGet_lt ha) _, ?_, ?_⟩
  · refine (table_call (m := ClassMember.toMethod "Span" (.defn SpanRecord.Span.«stretch»)) (st2 := S.setHeap a o)
      (by with_unfolding_all rfl) rfl ?_).trans rfl
    show denote (table methods (k + 1)) SpanRecord.Span.«stretch».body c S = _
    rw [SpanRecord.Code.Span.«stretch_eq»]
    have hv : ∀ T : St, T.env = S.env → selfVal c T = (.ok (.ref "Span" a), T) := by
      intro T hT; simp [hT, S, selfVal, evalSelf, liftE, selfKey]
    have h1 := read_call "high" (.inr rfl) a fs k c S ha
    rw [show "@" ++ "high" = "@high" from rfl, hh] at h1
    have hn : Env.lookup S.env "n" = .int n := rfl
    simp [SpanRecord.Code.Span.«stretch», RubyM.bind_run, hv, h1, hn, var_run, call_run, binop_int, evalBinOp_add hm, liftE_ok, write_call a fs (.int (h + n)) k c S ha, o]
    exact hv (S.setHeap a _) rfl
  · simp [Env.lookup_put, hl]
  · simp [Env.lookup_put]

/-- `s.stretch(n)` の後の `s.width` は、前の幅に n を足したもの。 -/
theorem width_stretch (a : Nat) (l h n : Int) (k : Nat) (c : Ctx) (st : St) (hs : IsSpan st.heap a l h) (hm : Fits c.mode (h + n))
    (hw : Fits c.mode (h + n - l)) :
    ∃ st', table methods (k + 2) (methodKey "Span" "stretch") [.ref "Span" a, .int n] c st = (.ok (.ref "Span" a), st') ∧
      table methods (k + 2) (methodKey "Span" "width") [.ref "Span" a] c st' = (.ok (.int (h - l + n)), st') := by
  obtain ⟨o, h1, h2⟩ := stretch_call a l h n k c st hs hm
  refine ⟨_, h1, ?_⟩
  rw [width_call a l (h + n) k c _ h2 hw, show h + n - l = h - l + n by omega]

end SpinelSem.Specs.SpanRecord
