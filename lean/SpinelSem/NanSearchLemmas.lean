import SpinelSem.RubyMLemmas

/-! # 要素から NaN を探す前の確かめ（`nanSearchE`。docs/decisions/2026-12-25-argument-errors.md）

`index(x)`・`include?(x)` などの本体は、要素を比べる前に、`x` が NaN で、要素にも NaN がありうるかを見て、あれば意味論の対象外にする。
NaN を探さない呼び出しでは、何もしない。 -/

namespace SpinelSem

theorem dispatch_nanSearch {call : Callee} {c : Ctx} {st : St} {r x : Value} :
    dispatch call .nil "%conv" [.str "%nan_search", r, x] c st =
      if nanSearchHit st.heap r x then (.error (.outOfModel "a search for NaN among NaN objects"), st) else (.ok .nil, st) := by
  simp [dispatch, dispatchO, convO, convKind, convToARecv, nilConvO, hashConvNames]

/-- 確かめは、当たりうれば意味論の対象外、そうでなければ何も変えずに nil。 -/
theorem denote_nanSearch {call : Callee} {c : Ctx} {st : St} {r x : Value}
    (hr : List.lookup selfKey st.env = some r) (hx : List.lookup cmpA st.env = some x) :
    denote call nanSearchE c st =
      if nanSearchHit st.heap r x then (.error (.outOfModel "a search for NaN among NaN objects"), st) else (.ok .nil, st) := by
  have ha : denoteArgs call [.str "%nan_search", .self, .var cmpA] c st = (.ok [.str "%nan_search", r, x], st) := by
    have hs : evalStr "%nan_search" = .ok (.str "%nan_search") := by rfl
    simp only [denoteArgs, denote, strLit, selfVal, var, Bind.bind, Pure.pure, RubyM.bind, RubyM.pure, bindO, liftE, hs, evalSelf, hr,
      Env.lookup, hx, Option.getD]
  rw [← dispatch_nanSearch (call := call) (c := c)]
  simp [nanSearchE, rubym, denote, ha]

/-- 配列に NaN がなければ、NaN を探しても当たらない。 -/
theorem nanSearchHit_array {h : Heap} {a : Nat} {xs : List Value} {x : Value} (ha : arrGet h a = some xs)
    (hn : isNaNKey x = true → ∀ e ∈ xs, isNaNKey e = false) : nanSearchHit h (.ref "Array" a) x = false := by
  cases hx : isNaNKey x with
  | false => simp [nanSearchHit, hx]
  | true =>
    simp only [nanSearchHit, hx, arrGetF, ha, Bool.true_and, List.any_eq_false, Bool.not_eq_true]
    exact hn hx

/-- NaN でないものを探すとき、Range と Hash を探すときは、当たらない。 -/
theorem nanSearchHit_of_not_nan {h : Heap} {r x : Value} (hn : isNaNKey x = false) : nanSearchHit h r x = false := by
  simp [nanSearchHit, hn]

theorem nanSearchHit_range {h : Heap} {lo up : Int} {x : Bool} {v : Value} : nanSearchHit h (.range lo up x) v = false := by
  simp [nanSearchHit]

theorem nanSearchHit_hash {h : Heap} {a : Nat} {v : Value} : nanSearchHit h (.ref "Hash" a) v = false := by
  simp [nanSearchHit]

@[simp] theorem nanSearchE_hasProcRet : nanSearchE.hasProcRet = false := rfl
@[simp] theorem nanSearchE_assocEach : nanSearchE.assocEach = nanSearchE := rfl

end SpinelSem
