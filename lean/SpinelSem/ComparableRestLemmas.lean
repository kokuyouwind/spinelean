import SpinelSem.IntMoreLemmas
import SpinelSem.UserCmpSortLemmas

/-!
# Comparable の残り（`clamp(Range)`・ユーザーの `<=>` を使う `sort!`・`min(n)`・`max(n)`・`sort_by`）の補題

docs/decisions/2026-12-14-comparable-rest.md。

- `evalSend_int_clamp_range`: `n.clamp(lo..hi)`（lo ≤ hi）は `n.clamp(lo, hi)` と同じ値（端の間に収めた値）
- `evalSend_int_clamp_excl`: 終わりのある `lo...hi` を渡すと ArgumentError
- `dispatch_array_obj_sort_bang`・`dispatch_array_obj_minmax_n`・`dispatch_array_obj_sort_by`: 要素（`sort_by` はキー）が
  どれもユーザーのクラスのオブジェクトなら、`Array#%obj_sort!`・`Array#%obj_min_n` などを呼ぶ
-/

namespace SpinelSem

variable {m : IntMode}

/-- `n.clamp(lo..hi)`（Integer の Range、lo ≤ hi）: 端の間に収めた値。 -/
theorem evalSend_int_clamp_range (n lo hi : Int) (h : lo ≤ hi) :
    evalSend m (.int n) "clamp" [.range lo hi false] = .ok (.int (max lo (min n hi))) := by
  have h2 : numClampE m (.int n) (.int lo) (.int hi) = .ok (.int (max lo (min n hi))) := evalSend_int_clamp n lo hi h
  show (do let (lo, hi) ← clampRangeE "Integer" (.range lo hi false); numClampE m (.int n) lo hi) = _
  simpa [clampRangeE, bind, Except.bind] using h2

/-- `n.clamp(lo...hi)`: 終わりのある `...` の Range は ArgumentError。 -/
theorem evalSend_int_clamp_excl (n lo hi : Int) :
    evalSend m (.int n) "clamp" [.range lo hi true] =
      .error (.exc "ArgumentError" "cannot clamp with an exclusive range") := by
  show (do let (lo, hi) ← clampRangeE "Integer" (.range lo hi true); numClampE m (.int n) lo hi) = _
  simp [clampRangeE, bind, Except.bind]

/-- 引数のある呼び出しは `objCmpRoute` の道（引数なしの `min`・`max`・`sort`・`sort!`）を通らない。 -/
theorem objCmpRoute_cons (v : Value) (vs : List Value) (xs : Option (List Value)) : objCmpRoute (v :: vs) xs = false := by
  cases xs <;> simp [objCmpRoute]

section Dispatch
variable {c : Ctx} {st : St}

/-- 要素がどれもユーザーのクラスのオブジェクトの配列の `sort!` は `Array#%obj_sort!` を呼ぶ。 -/
theorem dispatch_array_obj_sort_bang (call : Callee) (a : Nat) (hr : objCmpRoute [] (arrGet st.heap a) = true) :
    dispatch call (.ref "Array" a) "sort!" [] c st = call (methodKey "Array" "%obj_sort!") [.ref "Array" a] c st := by
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objRouteName, hr]

/-- 要素がどれもユーザーのクラスのオブジェクトの配列の `min(n)`・`max(n)` は `Array#%obj_min_n`・`Array#%obj_max_n` を呼ぶ。 -/
theorem dispatch_array_obj_minmax_n (call : Callee) (a : Nat) {f : String} (hf : f = "min" ∨ f = "max") {n : Int}
    (hn : n ≤ 2305843009213693951) (hr : objCmpRoute [] (arrGet st.heap a) = true) :
    dispatch call (.ref "Array" a) f [.int n] c st =
      call (methodKey "Array" ("%obj_" ++ f ++ "_n")) [.ref "Array" a, .int n] c st := by
  rcases hf with rfl | rfl <;> simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objRouteName, objCmpRoute_cons, hn, hr]

/-- `sort_by` が呼ぶ `%sort_by` は、キーが2つ以上でどれもユーザーのクラスのオブジェクトなら `Array#%obj_sort_by` を呼ぶ。 -/
theorem dispatch_array_obj_sort_by (call : Callee) (a k : Nat) {ks : List Value} (hk : arrGet st.heap k = some ks)
    (hl : 2 ≤ ks.length) (hr : objCmpRoute [] (some ks) = true) :
    dispatch call (.ref "Array" a) "%sort_by" [.ref "Array" k] c st =
      call (methodKey "Array" "%obj_sort_by") [.ref "Array" a, .ref "Array" k] c st := by
  simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objRouteName, objCmpRoute_cons, hk, hl, hr]

end Dispatch

end SpinelSem
