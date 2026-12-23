import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# Struct を使う仕様の証明の補題

docs/decisions/2026-12-02-struct-retry.md。`C = Struct.new(:x, ...)` のオブジェクトはヒープに置き、メンバー `x` の値を
インスタンス変数 `@x` のフィールドに持つ（`structMethods`）。メンバーの読み出し `C#x` と書き込み `C#x=` はふつうのクラスの
`attr_reader`・`attr_writer` と同じメソッドなので、呼び出しの結果はフィールドの読み書きになる。

- `struct_reader_call`: 番地 `a` のオブジェクトで `C#x` を呼ぶと、フィールド `@x` の値（状態は変えない）
- `struct_writer_call`: 番地 `a` のオブジェクトで `C#x=` を呼ぶと、値 `v` を返し、フィールド `@x` を `v` にする
-/

namespace SpinelSem

variable {c : Ctx} {st : St}

/-- メンバー `x` の読み出し: 番地 `a` のオブジェクト（フィールド `fs`）で `C#x` を呼ぶと、`@x` の値。 -/
theorem struct_reader_call {ms : Methods} {k : Nat} {cls x : String} {a : Nat} {fs : List (String × Value)}
    (hf : ms.find? (methodKey cls x) = some (ClassMember.toMethod cls (.reader x)))
    (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey cls x) [.ref cls a] c st = (.ok (Env.lookup fs ("@" ++ x)), st) := by
  have hr : curRef ({ st with env := [(selfKey, Value.ref cls a)] } : St).env = some a := by
    simp [curRef, List.lookup, ctorKey, selfKey]
  refine table_call_pure { st with env := [(selfKey, Value.ref cls a)] } hf rfl ?_ rfl rfl rfl
  simp only [ClassMember.toMethod, denote, ivar]
  exact ivarO_ref hr (by simpa using hg) _

/-- メンバー `x` の書き込み: 番地 `a` のオブジェクト（フィールド `fs`）で `C#x=` を呼ぶと、値 `v` を返し、
フィールド `@x` を `v` にする（ローカル変数と出力は変えない）。 -/
theorem struct_writer_call {ms : Methods} {k : Nat} {cls x : String} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hf : ms.find? (methodKey cls (x ++ "=")) = some (ClassMember.toMethod cls (.writer x)))
    (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey cls (x ++ "=")) [.ref cls a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.ivarUpd fs ("@" ++ x) v))) := by
  have hr : curRef ({ st with env := [(selfKey, Value.ref cls a), (writerArg, v)] } : St).env = some a := by
    simp [curRef, List.lookup, ctorKey, selfKey, writerArg]
  rw [table_call (st2 := { st with env := [(selfKey, Value.ref cls a), (writerArg, v)] }.setHeap a
      (.fields (Env.ivarUpd fs ("@" ++ x) v))) hf rfl ?_ rfl]
  · rfl
  · simp only [ClassMember.toMethod, denote, ivarSet, RubyM.bind_run, var_run]
    simp only [List.zip, List.zipWith, Env.lookup, List.lookup]
    exact ivarSetO_ref hr (by simpa using hg) _ _

end SpinelSem
