import SpinelSem.HeapLemmas
import SpinelSem.ObjectLemmas

/-!
# 段階5: yield とブロックを渡すメソッドの仕様の証明の補題

- ブロックつきでユーザー定義のクラスのメソッドを呼ぶと、呼び出し元のローカル変数を `frames` に積んで、
  メソッドを `blockName` の名前で呼ぶ（`sendBlock_obj`・`callBlockO_ok`）
- `blockName` の名前の呼び出しは、ローカル変数に `blockMarker` を足して本体を実行する（`table_block_call`）
- `yield` は、文脈のブロックを呼ぶ（`yieldM_run`）。`yield` で呼ばれるブロックは、`frames` の先頭（呼び出し元の変数）の上で動く（`yieldBlkO_cons`）

docs/decisions/2026-11-30-yield.md
-/

namespace SpinelSem

theorem Env.set_set (env : Env) (x : String) (a b : Value) : (env.set x a).set x b = env.set x b := by
  simp [Env.set, List.filter_filter]

/-- ブロックつきの呼び出しで、レシーバがユーザー定義のクラスの値オブジェクトなら、呼び出し元の変数を積んでメソッドを呼ぶ。 -/
theorem sendBlock_obj (call : Callee) (cls : String) (fs : List (String × Value)) {f : String} (hf : f ≠ "initialize")
    (vs : List Value) (blk : Block) (c : Ctx) (st : St) :
    sendBlock call (.obj cls fs) f vs blk c st =
      callBlockO (call (blockName (methodKey cls f)) (.obj cls fs :: vs)
        { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st := by
  simp [sendBlock, blockDispatchO, hf]

/-- 積んだ変数を戻す: メソッドが成功し、`frames` の先頭が `E` なら、呼び出しの後のローカル変数は `E`。 -/
theorem callBlockO_ok {inv : St → Outcome Value} {st s : St} {v : Value} {E : Env} {F : List Env}
    (h : inv { st with frames := st.env :: st.frames } = (.ok v, s)) (hs : s.frames = E :: F) :
    callBlockO inv st = (.ok v, { s with env := E, frames := F }) := by
  simp [callBlockO, popFrameO, h, hs]

/-- ブロックを渡してメソッド `g` を呼ぶ: 本体を、引数と `blockMarker` を入れたローカル変数で実行し、
成功したらローカル変数だけを元に戻す。 -/
theorem table_block_call {ms : Methods} {k : Nat} {g : String} {m : MethodDef} {vs : List Value} {c : Ctx}
    {st st2 : St} {v : Value} (hn : ms.find? (blockName g) = none) (ht : blockTarget? ms (blockName g) = some g)
    (hf : ms.find? g = some m) (hl : m.params.length = vs.length)
    (hb : denote (table ms k) m.body c { st with env := (blockMarker, .bool true) :: m.params.zip vs } = (.ok v, st2))
    (hp : m.body.hasProcRet = false := by no_proc_ret) :
    table ms (k + 1) (blockName g) vs c st = (.ok v, { st2 with env := st.env }) := by
  rw [table_succ]
  simp [invokeO, invokeDefO, invokeBlockO, hn, ht, hf, hl, hb, hp]

/-- `yield(vs)`: ブロックを渡されたメソッドの中（`blockMarker` がある）なら、文脈のブロック `y` を呼ぶ。 -/
theorem yieldM_run {c : Ctx} {y : Blk} (hc : c.blk = some y) {st : St} {u : Value}
    (hm : List.lookup blockMarker st.env = some u) (vs : List Value) : yieldM vs c st = y vs st := by
  simp [yieldM, yieldO, hm, hc]

/-- `yield` で呼ばれるブロックは、`frames` の先頭 `E`（呼び出し元の変数）に引数を束縛して本体を実行し、
ブロックの中だけの変数を戻して `frames` に書き戻す（本体の `return v` は `retOut` にして、ブロックを渡した呼び出しまで伝える。段階14）。 -/
theorem yieldBlkO_cons {ps ls : List String} {run : St → Outcome Value} {ws : List Value} {st : St} {E : Env}
    {F : List Env} (h : st.frames = E :: F) :
    yieldBlkO ps ls run ws st =
      excO (fun s => { s with env := st.env, frames := restoreVars E ls s.env :: F })
        (handleO (retToO (.retOut F.length) (run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F }))
          (fun v s => (.ok v, { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }))
          (fun v s => (.error (.brkOut F.length v), { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }))) := by
  simp [yieldBlkO, h]

/-! ## ローカル変数の表（`List.lookup` の形。`yield` の印 `blockMarker` を見るため） -/

theorem lookup_filter_ne (env : Env) {x y : String} (h : y ≠ x) :
    List.lookup y (env.filter (·.1 != x)) = List.lookup y env := by
  induction env with
  | nil => rfl
  | cons p env ih =>
    obtain ⟨z, w⟩ := p
    by_cases hz : z = x
    · subst hz
      have hyz : (y == z) = false := by simp [h]
      simp [List.filter, List.lookup, hyz, ih]
    · have hz' : (z != x) = true := by simp [hz]
      simp only [List.filter, hz', List.lookup]
      split <;> simp_all

theorem lookup_filter_self (env : Env) (x : String) : List.lookup x (env.filter (·.1 != x)) = none := by
  induction env with
  | nil => rfl
  | cons p env ih =>
    obtain ⟨z, w⟩ := p
    by_cases hz : z = x
    · subst hz; simp [List.filter, ih]
    · have hz' : (z != x) = true := by simp [hz]
      have hxz : (x == z) = false := by simp [Ne.symm hz]
      simp only [List.filter, hz', List.lookup, hxz, ih]

theorem lookup_set_self (env : Env) (x : String) (v : Value) : List.lookup x (env.set x v) = some v := by
  simp [Env.set]

theorem lookup_set_ne (env : Env) {x y : String} (v : Value) (h : y ≠ x) :
    List.lookup y (env.set x v) = List.lookup y env := by
  have hy : (y == x) = false := by simp [h]
  simp only [Env.set, List.lookup, hy, lookup_filter_ne env h]

theorem Env.lookup_of_lookup {env : Env} {x : String} {v : Value} (h : List.lookup x env = some v) : env.lookup x = v := by
  simp [Env.lookup, h]

/-- 配列の範囲内の添字の要素。 -/
theorem arrIndex_of_lt (ys : List Value) {i : Nat} (hi : i < ys.length) : arrIndex ys i = ys[i] := by
  have hn : normIndex ys.length (i : Int) = i := by simp [normIndex]; omega
  have hi' : (0 : Int) ≤ i ∧ (i : Int) < ys.length := ⟨by omega, by omega⟩
  simp only [arrIndex, hn, hi', and_self, ite_true, Int.toNat_natCast]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

end SpinelSem
