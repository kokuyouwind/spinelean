import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashKeyMemo
import SpinelSem.HashKeyLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/hash_key_memo.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashKeyMemo.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashKeyMemo.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashKeyMemo.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashKeyMemo

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_key_memo.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashKeyMemo.program =
      { stdout := "a\nb\nc\n{{x: 1, y: 2} => \"c\", {x: 2, y: 1} => \"b\"}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 座標 `(x, y)` の Hash の、キーとしての形。 -/
def coord (p : Int × Int) : List Value := flatForm [(.sym "x", .int p.1), (.sym "y", .int p.2)]

theorem coord_eq (x y : Int) : coord (x, y) = [hashFormTag 2, .sym "x", .int x, .sym "y", .int y] := by
  have h : strBefore "yy" "yx" = false := by decide +kernel
  simp [coord, flatForm, hashFormOf, formInsert, formBefore, formAtom, h]

/-- `{x: x, y: y}` と `{y: y, x: x}` は、キーとして同じ（組の順によらない）。 -/
theorem coord_swap (x y : Int) : flatForm [(.sym "y", .int y), (.sym "x", .int x)] = coord (x, y) := by
  have h : strBefore "yx" "yy" = true := by decide +kernel
  rw [coord_eq]
  simp [flatForm, hashFormOf, formInsert, formBefore, formAtom, h]

theorem coord_isHash (p : Int × Int) : isHashForm (coord p) = true := rfl

/-- 座標が違えば、キーとして違う。 -/
theorem coord_inj (p q : Int × Int) (h : coord p = coord q) : p = q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simpa [coord_eq] using h

theorem lit_run (k l : String) (hkl : k ≠ l) (i j : Int) (c : Ctx) (st : St) :
    hashLit [.nil, .sym k, .int i, .sym l, .int j] c st = (.ok (.ref "Hash" st.heap.length),
      { st with heap := st.heap ++ [.hash [(.sym k, .int i), (.sym l, .int j)] .nil 0] }) := by
  simp [hashLit, hashLitO, hashPairs, hashLitKeysOk, allocO, hashInsert, hashKeyLike, hashKeyOk, isNaNKey, hkl.symm]

/-- **`remember(memo, x, y, v)`**: `memo` が座標から値への表 `m`（座標の Hash をキーにした Hash）なら、`v` を返し、`memo` は
座標 `(x, y)` の値を `v` にした表になる（あれば置き換え、なければ末尾に足す）。`{x: x, y: y}` で入れた値が、別に作った、
組の順も違う `{y: y, x: x}` で引ける。出力とローカル変数は変わらない。 -/
theorem remember_call (ms : Methods) (hf : ms.find? "remember" = some HashKeyMemo.«remember») (a : Nat)
    (m : List ((Int × Int) × Value)) (x y : Int) (v : Value) (k : Nat) (c : Ctx) (st : St) (hm : KeyMemo st.heap a coord m) :
    ∃ h', table ms (k + 2) "remember" [.ref "Hash" a, .int x, .int y, v] c st = (.ok v, { st with heap := h' }) ∧
      KeyMemo h' a coord (memoSet m (x, y) v) := by
  let env : Env := [("memo", .ref "Hash" a), ("x", .int x), ("y", .int y), ("v", v)]
  have hal : a < st.heap.length := by
    obtain ⟨es, ha, _⟩ := hm.table
    exact (List.getElem?_eq_some_iff.mp ha).1
  have hflat : ∀ i j : Int, ∀ k l : String, FlatPairs [(.sym k, .int i), (.sym l, .int j)] := by
    intro i j k l p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨rfl, rfl⟩
  -- `{x: x, y: y}` を作って `store`
  let h1 := st.heap ++ [.hash [(.sym "x", .int x), (.sym "y", .int y)] .nil 0]
  have hm1 : KeyMemo h1 a coord m := hm.append _ (fun _ => rfl)
  obtain ⟨h2, hstore, hm2⟩ := hashSendO_store_hash (st := { st with env := env, heap := h1 }) (c := st.heap.length)
    coord_isHash coord_inj hm1 (x, y) v (List.getElem?_concat_length ..) (hflat x y "x" "y") rfl
    (by simp [h1, akeySnaps_append, hm.fresh]) (by omega)
  -- `{y: y, x: x}` を作って `[]`
  let h3 := h2 ++ [.hash [(.sym "y", .int y), (.sym "x", .int x)] .nil 0]
  have hm3 : KeyMemo h3 a coord (memoSet m (x, y) v) := hm2.append _ (fun _ => rfl)
  have hform : keyForm h3 (h3.length + 1) (.ref "Hash" h2.length) = some (coord (x, y)) := by
    have : h3.length + 1 = h2.length + 2 := by simp [h3]
    rw [this, keyForm_flatHash (List.getElem?_concat_length ..) (hflat y x "y" "x"), coord_swap]
  have hget := hashSendO_get_hash (st := { st with env := env, heap := h3 }) (c := h2.length) coord_isHash coord_inj hm3 (x, y) hform
  rw [lookup_memoSet] at hget
  refine ⟨h3, ?_, hm3⟩
  have h := table_call (k := k + 1) (c := c) (st := st) (m := HashKeyMemo.«remember») (vs := [.ref "Hash" a, .int x, .int y, v])
    (st2 := { st with env := env, heap := h3 }) (v := v) hf rfl (by
      rw [HashKeyMemo.Code.«remember_eq»]
      simp only [HashKeyMemo.Code.«remember», HashKeyMemo.«remember», RubyM.bind_run, var_run, symLit_run, bindO_ok,
        List.zip_cons_cons, List.zip_nil_left, Env.lookup_cons, ite_true, String.reduceEq, ite_false,
        lit_run "x" "y" (by decide), dispatch_hash]
      refine (congrArg (fun r => bindO r _) hstore).trans ?_
      simp only [env, bindO_ok, Env.lookup_cons, ite_true, String.reduceEq, ite_false, lit_run "y" "x" (by decide), dispatch_hash]
      exact hget)
  rw [h]

/-- 空の Hash は、空の表。 -/
theorem memo_empty (h : Heap) (hh : ∀ b, h.length ≤ b → akeySnaps h b = []) :
    KeyMemo (h ++ [.hash [] .nil 0]) h.length coord [] := by
  refine ⟨⟨[], List.getElem?_concat_length .., .nil, by simp⟩, .nil, ?_⟩
  intro b hb
  simp only [List.length_append] at hb
  simp [akeySnaps_append, hh b (by omega)]

end SpinelSem.Specs.HashKeyMemo
