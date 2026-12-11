import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSettings
import SpinelSem.HashMoreLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/hash_settings.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSettings.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSettings.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSettings.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSettings

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_settings.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSettings.program =
      { stdout := "{width: 80, height: 40, color: 1}\n[80, 40]\n:color\n{80 => :width, 40 => :height, 1 => :color}\n{color: 1, width: 80}\n{width: 80, height: 40}\n{width: 80, height: 40, color: 1, depth: 3}\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **size_of の仕様**: 番地 `a` の Hash（組 `es`、既定値 `d`）について、`size_of(conf)` は `[conf[:width], conf[:height]]`
（ないキーは既定値）の新しい配列をヒープの末尾に置いて返す（どちらのモードでも）。 -/
theorem size_of_call (ms : Methods) (hf : ms.find? "size_of" = some HashSettings.«size_of») (a : Nat)
    (es : List (Value × Value)) (d : Value) (n : Nat) (k : Nat) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (es, d, n)) :
    table ms (k + 1) "size_of" [.ref "Hash" a] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr [(hashLookup es (.sym "width")).getD d, (hashLookup es (.sym "height")).getD d]] }) := by
  have hv := hashSendO_values_at (st := { st with env := [("conf", .ref "Hash" a)] }) ha [.sym "width", .sym "height"]
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [hashKeyOk, isFloatV])
  have hb : denote (table ms k) HashSettings.«size_of».body c { st with env := HashSettings.«size_of».params.zip [.ref "Hash" a] } =
      (.ok (.ref "Array" st.heap.length), { st with env := [("conf", .ref "Hash" a)], heap := st.heap ++ [.arr [(hashLookup es (.sym "width")).getD d, (hashLookup es (.sym "height")).getD d]] }) := by
    rw [HashSettings.Code.«size_of_eq»]
    simp only [HashSettings.Code.«size_of», HashSettings.«size_of», List.zip, List.zipWith, RubyM.bind_run, var_run,
      Env.lookup, List.lookup, bindO_ok, beq_self_eq_true, symLit_run]
    rw [dispatch_hash, hv]
    simp [allocO]
  rw [table_call hf rfl hb]

/-- **with_defaults の結果を探す**: `with_defaults(user)` が返す Hash の組（`hashMergeAll` の結果）をキー `j` で探すと、
`user` にあればその値、なければ既定の設定 `{ width: 80, height: 24, color: 1 }` の値（`user` の組 `fs` はキーに重なりがない）。 -/
theorem with_defaults_lookup (fs : List (Value × Value)) (hd : NormNodup fs) (j : Value) :
    hashLookup (hashMergeAll [(.sym "width", .int 80), (.sym "height", .int 24), (.sym "color", .int 1)] [fs]) j =
      (hashLookup fs j).or (hashLookup [(.sym "width", .int 80), (.sym "height", .int 24), (.sym "color", .int 1)] j) :=
  hashLookup_merge _ fs hd j

end SpinelSem.Specs.HashSettings
