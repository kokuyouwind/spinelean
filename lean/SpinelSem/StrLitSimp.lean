import Lean.Elab.Tactic.Simproc
import Lean.Meta.StringLitProof
import SpinelSem.SimpAttr
import SpinelSem.EvalEqns

/-!
# 文字列リテラルどうしの等しさを決める simp の手続き

`"length" = "split"` のような文字列リテラルどうしの等式を `False`（同じなら `True`）に書き換える。
`dispatchO` の String の場合が「`split`・`chars` か」で分かれたので、`dispatch_str` などの補題の前提
`(f = "split") = False` を `simp only [rubym]` が自分で示せるようにするために使う。
Lean の組み込みの `String.reduceEq` と同じことをするが、組み込みのものは `rubym` の集合に入れられないので自分で書く。
等しくないことの証明の項は、最初に違う文字を比べる形（`mkStringLitNeProof`。`decide` より軽い）で、カーネルが確かめる。
コンパイラは使わないので、信頼する基盤は増えない。
-/

open Lean Meta Simp

namespace SpinelSem

simproc [rubym] reduceStrLitEq ((_ : String) = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  let .lit (.strVal x) := a.consumeMData | return .continue
  let .lit (.strVal y) := b.consumeMData | return .continue
  if x = y then
    return .done { expr := mkConst ``True, proof? := some (mkApp2 (mkConst ``eq_self [Level.one]) (mkConst ``String) a) }
  else
    let p ← mkEq a b
    let hne ← mkStringLitNeProof x y
    return .done { expr := mkConst ``False, proof? := some (mkApp2 (mkConst ``eq_false) p hne) }

/-- `isBuiltinMethod "Integer" "gcd"` のように、引数が文字列リテラルの `isBuiltinMethod` を `true` か `false` に書き換える。
`dispatch_int` などの前提（呼び出しが組み込みのメソッドか、開いたクラスに足したメソッドか）を `simp` が自分で示せるようにする。
証明の項は `decide` の形（カーネルが計算する）。 -/
simproc [simp, rubym] reduceIsBuiltinMethod (isBuiltinMethod _ _) := fun e => do
  let_expr isBuiltinMethod a b := e | return .continue
  let .lit (.strVal x) := a.consumeMData | return .continue
  let .lit (.strVal y) := b.consumeMData | return .continue
  let r := isBuiltinMethod x y
  let p ← mkEq e (toExpr r)
  let h ← mkDecideProof p
  return .done { expr := toExpr r, proof? := some h }

/-- `enumFallback "Array" "size" false` のように、引数がリテラルの `enumFallback` を `true` か `false` に書き換える。
`dispatch_array`・`sendBlock_array` などの前提（呼び出しが組み込みのメソッドか、Enumerable の本体か）を `simp` が自分で示せるようにする。
証明の項は `decide` の形（カーネルが計算する）。 -/
simproc [simp, rubym] reduceEnumFallback (enumFallback _ _ _) := fun e => do
  let_expr enumFallback a b c := e | return .continue
  let .lit (.strVal x) := a.consumeMData | return .continue
  let .lit (.strVal y) := b.consumeMData | return .continue
  let some bb := (c.consumeMData.isConstOf ``true, c.consumeMData.isConstOf ``false) |>
    (fun (t, f) => if t then some true else if f then some false else none) | return .continue
  let r := enumFallback x y bb
  let p ← mkEq e (toExpr r)
  let h ← mkDecideProof p
  return .done { expr := toExpr r, proof? := some h }

-- 配列を作る String のメソッドの名前の表（docs/decisions/2026-12-12-string-edits.md）を開いて、`dispatch_str` の前提
-- （`strArrNames.contains "length" = false`）や `dispatchO` の分かれ目を、名前がリテラルのときに `simp` が決められるようにする。
attribute [simp, rubym] strArrNames

/-- `strArrNames.contains "length"` のように、引数が文字列リテラルのものを `true` か `false` に書き換える。
`simp only [dispatch_str, reduceStrArrNames, ...]` で `dispatch_str` の前提を示すのに使う（`simp` と `rubym` は上の表を開く）。
証明の項は `decide` の形（カーネルが計算する）。 -/
simproc reduceStrArrNames (List.contains strArrNames _) := fun e => do
  let_expr List.contains _ _ _ b := e | return .continue
  let .lit (.strVal y) := b.consumeMData | return .continue
  let r := strArrNames.contains y
  let p ← mkEq e (toExpr r)
  let h ← mkDecideProof p
  return .done { expr := toExpr r, proof? := some h }

/-- 名前が `sub`・`gsub` でなければ、Hash で置き換える呼び出しではない。 -/
theorem reHashArgs_of_name (f : String) (vs : List Value) (h : (f == "sub" || f == "gsub") = false) :
    reHashArgs f vs = false := by
  simp [reHashArgs, h]

/-- `reHashArgs "length" vs` のように、名前が文字列リテラルで `sub`・`gsub` でないものを `false` に書き換える
（`dispatch_str` の前提 `reHashArgs f vs = false` を `simp only [dispatch_str, ...]` が示せるようにする。
docs/decisions/2026-12-13-regexp-more.md）。証明の項は `decide` の形（カーネルが計算する）。 -/
simproc [simp, rubym] reduceReHashArgs (reHashArgs _ _) := fun e => do
  let_expr reHashArgs a vs := e | return .continue
  let .lit (.strVal x) := a.consumeMData | return .continue
  if x == "sub" || x == "gsub" then return .continue
  let thm := mkApp2 (mkConst ``reHashArgs_of_name) a vs
  let .forallE _ hty _ _ ← whnfR (← inferType thm) | return .continue
  let h ← mkDecideProof hty
  return .done { expr := toExpr false, proof? := some (mkApp thm h) }

/-- 引数に書き換えできる String がなければ、`strArgRefs` は偽。 -/
theorem strArgRefs_of_any (f : String) (vs : List Value) (h : vs.any Value.isStrRef = false) : strArgRefs f vs = false := by
  simp only [strArgRefs, h, Bool.false_and]

/-- 内部の名前（`%stop_iteration` など）と、String の組み込みでない名前では、`strArgRefs` は偽。 -/
theorem strArgRefs_of_name (f : String) (vs : List Value)
    (h : (f = "split" || f = "<=>" || f = "%fresh" || (isBuiltinMethod "String" f && !f.toList.contains '%')) = false) :
    strArgRefs f vs = false := by
  simp only [strArgRefs, h, Bool.and_false]

/-- `strArgRefs "[]" [.int i]` のように、引数の並びの長さと、それぞれの値の種類が決まっているものと、名前だけで決まるものを
`false` に書き換える（`dispatch_str` の前提 `strArgRefs f vs = false` を `simp only [dispatch_str, ...]` が示せるようにする。
docs/decisions/2026-12-24-rational-operands.md）。証明の項は `rfl`。 -/
simproc [simp, rubym] reduceStrArgRefs (strArgRefs _ _) := fun e => do
  let_expr strArgRefs a vs := e | return .continue
  if let .lit (.strVal x) := a.consumeMData then
    unless x = "split" || x = "<=>" || x = "%fresh" || (isBuiltinMethod "String" x && !x.contains '%') do
      let .forallE _ hty _ _ ← whnfR (← inferType (mkApp2 (mkConst ``strArgRefs_of_name) a vs)) | return .continue
      return .done { expr := toExpr false, proof? := some (mkApp3 (mkConst ``strArgRefs_of_name) a vs (← mkDecideProof hty)) }
  let some xs := vs.consumeMData.listLit? | return .continue
  -- 値の種類が決まっている（構成子の形の）引数だけ
  unless ← xs.2.allM (fun x => return (← whnfR x).getAppFn.isConst && !(← whnfR x).getAppFn.isConstOf ``Value.ref) do return .continue
  let any ← mkAppM ``List.any #[vs, mkConst ``Value.isStrRef]
  unless ← withDefault (isDefEq any (mkConst ``false)) do return .continue
  let h ← mkEqRefl (mkConst ``false)
  return .done { expr := toExpr false, proof? := some (mkApp3 (mkConst ``strArgRefs_of_any) a vs h) }

end SpinelSem
