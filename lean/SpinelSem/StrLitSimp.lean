import Lean
import SpinelSem.SimpAttr

/-!
# 文字列リテラルどうしの等しさを決める simp の手続き（BalasRuby 段階34）

`"length" = "split"` のような文字列リテラルどうしの等式を `False`（同じなら `True`）に書き換える。
段階34 で `dispatchO` の String の場合が「`split`・`chars` か」で分かれたので、`dispatch_str` などの補題の前提
`(f = "split") = False` を `simp only [rubym]` が自分で示せるようにするために使う。
Lean の組み込みの `String.reduceEq` と同じことをするが、組み込みのものは `rubym` の集合に入れられないので自分で書く。
証明の項は `decide` の形（カーネルが文字列の等しさを計算する。コンパイラは使わない）なので、信頼する基盤は増えない。
-/

open Lean Meta Simp

namespace SpinelSem

simproc [rubym] reduceStrLitEq ((_ : String) = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  let .lit (.strVal x) := a.consumeMData | return .continue
  let .lit (.strVal y) := b.consumeMData | return .continue
  if x = y then
    return .done { expr := mkConst ``True, proof? := some (mkApp2 (mkConst ``eq_self [levelOne]) (mkConst ``String) a) }
  else
    let p ← mkEq a b
    let hne ← mkDecideProof (mkNot p)
    return .done { expr := mkConst ``False, proof? := some (mkApp2 (mkConst ``eq_false) p hne) }

end SpinelSem
