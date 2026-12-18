import SpinelSem.HeapLemmas
import SpinelSem.ExcLemmas
import SpinelSem.LogicLemmas
import SpinelSem.SymConstLemmas

/-!
# パターンマッチの読み替えを開く補題

docs/decisions/2026-12-18-pattern-matching.md。`harness/ast.rb` が `case/in` を読み替えた式（`is_a?`・`deconstruct`・`length`・
`[]`・`===`・`&&`）を、仕様の証明で `simp` が開けるようにする。

- `arr_deconstruct_run`・`arr_length_run`: 配列の `deconstruct` は自分、`length` は要素の数
- `isAVH_arr_array`・`isAVH_arr_matchData`・`isAVH_int_array`・`isAVH_int_matchData`: 配列のパターンが `deconstruct` を持つか
  調べる `is_a?(Array)`・`is_a?(MatchData)` の値
- `dispatch_sym_eqq`: Symbol の値のパターン `:s === v` は `v == :s`
- `table_call_pure_of`: 本体が出力とヒープを変えずに値を返すなら、呼び出しも状態を変えずにその値を返す（本体の終わりの
  ローカル変数は書かなくてよい。パターンの隠れた変数が多いので、終わりの状態は証明の中で決める）
-/

namespace SpinelSem

instance instEnumBuiltinArrayDeconstruct : EnumBuiltin "Array" "deconstruct" false := ⟨by decide, by decide⟩

theorem arr_deconstruct_run {mode : IntMode} {st : St} {a : Nat} {ys : List Value} (h : arrGet st.heap a = some ys) :
    arraySendO mode a "deconstruct" [] st = (.ok (.ref "Array" a), st) := by
  have e : arraySendO mode a "deconstruct" [] st = arraySendRest mode a ys "deconstruct" [] st := by
    simp only [arraySendO, h]; rfl
  rw [e]; rfl

theorem arr_length_run {mode : IntMode} {st : St} {a : Nat} {ys : List Value} (h : arrGet st.heap a = some ys) :
    arraySendO mode a "length" [] st = (.ok (.int ys.length), st) := by
  simp [arraySendO, h]

theorem isAVH_arr_array (H : Heap) (a : Nat) : isAVH H (.ref "Array" a) "Array" = true := by
  unfold isAVH; rfl

theorem isAVH_arr_matchData (H : Heap) (a : Nat) : isAVH H (.ref "Array" a) "MatchData" = false := by
  unfold isAVH classAncestorsH
  cases H.length <;> rfl

theorem isAVH_int_array (H : Heap) (n : Int) : isAVH H (.int n) "Array" = false := by
  unfold isAVH; rfl

theorem isAVH_int_matchData (H : Heap) (n : Int) : isAVH H (.int n) "MatchData" = false := by
  unfold isAVH classAncestorsH
  cases H.length <;> rfl

theorem dispatch_sym_eqq (call : Callee) (s : String) (v : Value) (c : Ctx) (st : St) :
    dispatch call (.sym s) "===" [v] c st = (.ok (.bool (v == .sym s)), st) := by
  simp [dispatch, dispatchO, primSendO, evalSend, liftE, evalSendMore, reSymNames, symQueryNames, symSendMore]

theorem table_call_pure_of {ms : Methods} {k : Nat} {f : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st : St} {v : Value} (hf : ms.find? f = some m) (hl : m.params.length = vs.length)
    (hb : ∃ st2, denote (table ms k) m.body c { st with env := m.params.zip vs } = (.ok v, st2) ∧ st2.out = st.out ∧
      st2.heap = st.heap)
    (hp : m.body.hasProcRet = false := by no_proc_ret) (hr : m.rest = none := by no_rest) :
    table ms (k + 1) f vs c st = (.ok v, st) := by
  obtain ⟨st2, h, ho, hh⟩ := hb
  exact table_call_pure st2 hf hl h ho hh hp hr

end SpinelSem
